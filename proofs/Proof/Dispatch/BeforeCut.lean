import Proof.Dispatch.CutState

/-! Facts available to a call before proving its body. A packet that
has stayed intact may be shortened in a later call, so the order applies
to the parent, not to every child key. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {S : StateFamily} {image : SimulationImage S} {course : Course}
  {source : Nat → Option CutSource} {s : MachineState S} {n : NodeDescriptor}
  {e : Event} {children : List Event} {p : Nat}

structure BeforeCut (image : SimulationImage S) (e : Event) (children : List Event) (p : Nat) : Prop where
  original : image.cut p ≠ some .imported
  earlier : ∀ i key ds, image.cut p = some (.arrival i key ds) → e.key < key
  arrival : e.kind = .remoteArrival → e.payload = p → image.headerAt e.target p = false
  sent : ∀ b ∈ children, b.payload = p → b.kind ≠ .retransmissionTimeout →
    EventCopyValid image b ∧ image.headerAt b.key.originNode b.payload = false

theorem BeforeCut.of_log {H M X : Type} {header : X → Nat → Prop} {marks : Mark} {x : X}
    {done rest log : List (Visit H M X)} {v : Visit H M X}
    (map : CutMap image course (cutSource header marks x log))
    (split : log = done ++ v :: rest)
    (intact : ∀ z ∈ x :: done.map Visit.shown, ¬header z p) (plain : ¬header v.shown p) :
    BeforeCut image (project marks v.parent) (v.children.val.map (project marks)) p := by
  cases chosen : image.cut p with
  | none =>
    refine ⟨by simp [chosen], by simp [chosen], fun _ _ => ?_, fun b _ same _ => ?_⟩
    · simp [SimulationImage.headerAt, chosen]
    · simp [EventCopyValid, same, chosen, SimulationImage.headerAt]
  | some c =>
    obtain ⟨src, seen⟩ : ∃ src, cutSource header marks x log p = some src := by
      rcases map.cases_cut chosen with ⟨_, found, _⟩ | ⟨_, _, _, _, found, _⟩ <;> exact ⟨_, found⟩
    obtain ⟨a, parents, sent, rfl, current, children⟩ := cutSource_future split intact plain seen
    have enabled : image.trimming ≠ none := by intro no; simp [SimulationImage.cut, no] at chosen
    have check := (map.picked enabled p).symm.trans chosen
    rw [seen, Option.bind_some, CutMap.select] at check
    split at check
    · rename_i site
      obtain rfl := Option.some.inj check
      obtain ⟨lt, port⟩ := site.before _ current
      refine ⟨by simp [chosen], ?_, fun remote same => site.whole chosen (fun _ => port remote same), ?_⟩
      · intro i key ds eq
        obtain ⟨rfl, rfl, rfl⟩ := PacketCut.arrival.inj (Option.some.inj (chosen.symm.trans eq))
        exact lt
      · intro b mem same real
        obtain ⟨raw, child, rfl⟩ := List.mem_map.mp mem
        exact CutMap.before site chosen (site.children _ (children raw child)) same real
    · contradiction

theorem BeforeCut.host (first : BeforeCut image e children p) (map : CutMap image course source)
    (ids : UniqueNodeIds image) (member : n ∈ image.nodes) (role : n.kind = .host) :
    image.headerAt n.id p = false := by
  have notSwitch : ¬ HasRole image n.id .switch := by
    rintro ⟨m, declared, nameEq, sw⟩
    have eq : m = n := List.inj_on_of_nodup_map ids declared member nameEq
    rw [eq, role] at sw; cases sw
  cases cut : image.cut p with
  | none => simp [SimulationImage.headerAt, cut]
  | some c =>
    rcases map.cases_cut cut with ⟨rfl, _, _⟩ | ⟨a, _, _, rfl, _, site⟩
    · exact absurd cut first.original
    · exact site.whole cut fun sw => absurd sw notSwitch

theorem BeforeCut.service (first : BeforeCut image e children p) (plain : image.headerAt n.id p = false) :
    ServiceOrder image n e p := by
  unfold ServiceOrder
  cases chosen : image.cut p with
  | none => trivial
  | some c =>
    cases c with
    | imported => exact absurd chosen first.original
    | arrival i key ds => simpa only [plain, Bool.false_eq_true, ite_false] using first.earlier i key ds chosen

theorem BeforeCut.enqueued (first : BeforeCut image e children p)
    {before : RoleState S n.kind} {r : TransitionResult S n.kind}
    (plain : image.headerAt n.id p = false)
    (whole : e.payload = p → e.kind = .remoteArrival → (image.wirePacket e).kind = .data) :
    NewCopyValid image n e before r p := by
  unfold NewCopyValid
  cases chosen : image.cut p with
  | none => trivial
  | some c =>
    simp only [plain, Bool.false_eq_true, ite_false]
    refine ⟨whole, ?_⟩
    cases c with
    | imported => exact absurd chosen first.original
    | arrival i key ds => exact first.earlier i key ds chosen

theorem BeforeCut.no_cut (first : BeforeCut image e children e.payload)
    {before : RoleState S n.kind} {r : TransitionResult S n.kind} : ¬CutsHere image n e before r := by
  intro h
  obtain ⟨ds, chosen⟩ := cut_here_key h
  exact EventKey.lt_irrefl _ (first.earlier _ _ ds chosen)

end DispatchProof
