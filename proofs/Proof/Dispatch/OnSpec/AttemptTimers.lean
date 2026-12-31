import Proof.Dispatch.OnSpec.AttemptClean

/-! # Exact ownership for all the timers on a mixed host -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}


open FelProof SwitchArm Assembly
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m : MachineState Rows} {x : Rust} {n : NodeDescriptor} {net : image.SimulationImage}
  {model : SimulationImage Rows} {node : event.NodeId} {id slot : Nat}
  {input : RoleState Rows .host} {f' : event.FlowId}

variable {sel : Option roce_selective.HostSelectiveRoceState} {timer : ArmedTimer}
  {a b : Nat × ArmedTimer}

def Item (model : SimulationImage Rows) (net : image.SimulationImage) (id : Nat)
    (a : Nat × ArmedTimer) : Prop :=
  ∃ f : event.FlowId, a.1 = f.val ∧ ∃ p : event.PayloadId,
    (a.2.token = .tcp p.val ∧ Rightful model net f p) ∨
    (a.2.token = .roce p.val ∧ Pin model id f p)

theorem Item.owner (B : Basis run) (first : Item run.image run.net id a) (second : Item run.image run.net id b)
    (same : a.2.token.payload = b.2.token.payload) : a.1 = b.1 := by
  obtain ⟨f, af, p, left⟩ := first
  obtain ⟨g, bg, q, right⟩ := second
  have peq : p = q := by
    apply UScalar.eq_of_val_eq
    rcases left with ⟨l, _⟩ | ⟨l, _⟩ <;> rcases right with ⟨r, _⟩ | ⟨r, _⟩ <;> rw [l, r] at same <;> exact same
  subst q
  rw [af, bg]
  have disjoint : ∀ {f g}, Rightful run.image run.net f p → Pin run.image id g p → False := by
    rintro f' g' (⟨miss, _⟩ | ⟨_, real⟩) token
    · exact (B.absent miss).1 token.initial
    · cases real.2.symm.trans token.kind
  rcases left with ⟨_, l⟩ | ⟨_, l⟩ <;> rcases right with ⟨_, r⟩ | ⟨_, r⟩
  · exact congrArg UScalar.val (Rightful.single B.checked l r)
  · exact (disjoint l r).elim
  · exact (disjoint r l).elim
  · exact l.named.symm.trans r.named

theorem Item.owned (B : Basis run) (clean : Clean run.net input) (item : Item run.image run.net id a) :
    timerTokenOwned run.image ⟨id, .host, slot⟩ input a.1 a.2.token = true := by
  obtain ⟨f, af, p, entry⟩ := item
  rw [af]
  rcases entry with ⟨eq, tcp⟩ | ⟨eq, pin⟩
  · rw [eq, timerTokenOwned, decide_eq_true_eq]
    intro present
    rcases tcp with ⟨missing, _⟩ | ⟨_, data⟩
    · rw [B.segments] at present
      obtain ⟨wire, sent⟩ := clean missing
      rcases present with first | now | listed | active
      · exact absurd first (B.absent missing).1
      · exact absurd now wire
      · exact absurd listed sent
      · obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp active
        exact absurd missing (B.attempts found)
    · exact data
  · rw [eq, timerTokenOwned, decide_eq_true_eq]
    exact ⟨pin.pinned, pin.named, pin.kind⟩

private theorem fixed_pin {due : U64} {on : Bool} (armed : HostArm.pinned p due on = some timer) :
    timer.token = .roce p.val := by
  unfold HostArm.pinned at armed
  split at armed <;> cases armed
  rfl

theorem Named.item (N : Named model net id gs) (mem : a ∈ armedIn sel gs) : Item model net id a := by
  obtain ⟨g, member, is⟩ := List.mem_filterMap.mp mem
  obtain ⟨timer, armed, rfl⟩ := Option.map_eq_some_iff.mp is
  refine ⟨g.flow, rfl, ?_⟩
  have pin : ∀ p, tokenIn (fixedOf g) = some p → timer.token = .roce p.val →
      ∃ p : event.PayloadId, (timer.token = .tcp p.val ∧ Rightful model net g.flow p) ∨
        (timer.token = .roce p.val ∧ Pin model id g.flow p) :=
    fun p token eq => ⟨p, .inr ⟨eq, N.pins member token⟩⟩
  unfold armedOf at armed
  cases kind : g.kind with
  | Constant => rw [kind] at armed; cases armed
  | Tcp t =>
    rw [kind] at armed
    obtain ⟨e, live, rfl⟩ := Option.map_eq_some_iff.mp armed
    exact ⟨e.attempt, .inl ⟨rfl, N.owns ⟨g, member, rfl, t, kind, N.active member kind live, .inr ⟨e, live, rfl⟩⟩⟩⟩
  | Falcon h =>
    rw [kind] at armed
    obtain ⟨due, _, rfl⟩ := Option.map_eq_some_iff.mp armed
    exact pin h.pacing_timer_payload (by simp [tokenIn, fixedOf, kind]) rfl
  | Roce r | Swift r | Hpcc r =>
    rw [kind] at armed
    exact pin r.pacing_timer_payload (by simp [tokenIn, fixedOf, kind]) (fixed_pin armed)

theorem armed_single (single : (gs.map (·.flow)).Nodup) : ((armedIn sel gs).map Prod.fst).Nodup := by
  induction gs with
  | nil => exact List.nodup_nil
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at single
    change ((List.filterMap _ (_ :: _)).map _).Nodup
    rw [List.filterMap_cons]
    cases eq : armedOf sel g with
    | none => exact ih single.2
    | some timer =>
      refine List.nodup_cons.mpr ⟨?_, ih single.2⟩
      intro mem
      obtain ⟨e, inside, equal⟩ := List.mem_map.mp mem
      obtain ⟨h, mh, is⟩ := List.mem_filterMap.mp inside
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp is
      exact single.1 (List.mem_map.mpr ⟨h, mh, UScalar.eq_of_val_eq equal⟩)

theorem Named.valid (N : Named run.image run.net id input.privateState.rest.state.generators.val)
    (B : Basis run) (clean : Clean run.net input) :
    senderTimersValid run.image ⟨id, .host, slot⟩ input = true := by
  unfold senderTimersValid
  rw [B.armed]
  dsimp only [armedTimers, armedAt]
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, List.all_eq_true]
  have single := armed_single (sel := input.privateState.rest.state.roce_selective) N.single
  refine ⟨⟨decide_eq_true single, decide_eq_true ?_⟩, fun _ mem => Item.owned B clean (N.item mem)⟩
  unfold List.Nodup at single ⊢
  rw [List.pairwise_map] at single ⊢
  exact single.imp_of_mem fun ha hb ne same => ne (Item.owner B (N.item ha) (N.item hb) same)

end DispatchProof.OnSpec.Attempts
