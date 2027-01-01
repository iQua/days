import Proof.Local.Back
import Proof.Local.HostHpcc

/-! # A worker installs the records of a batch

The relation of the two sides during a round is: `k` is the serial state without the records on their way, and the state of a worker is
the part of `k` that belongs to its LP. A record that arrives keeps this relation. When no record is on its way to an LP any more, its
state is the part of the serial state itself. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (sprays)

variable {W W' : Way} {g k k' l l' : State} {n : Node} {A : Owned} {o : State × State}

/-- Without spraying no packet waits for a path choice. -/
theorem no_choice {net : image.SimulationImage} (plain : net.spray = none) (d : Packet) : sprays net d = false := by
  unfold sprays; rw [plain]; exact Bool.and_false _

/-- The two sides install the same record in the same place. -/
theorem lands_agree {packet : Packet} {rec : hpcc.HpccPacketInt} (T : Twin n A o g l) (plain : g.image.spray = none) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.install_hpcc_int_at g n packet rec) (scalar.TransitionState.install_hpcc_int_at l n packet rec) := by
  have link : Agree Eq (g.packet_egress_link packet n.id) (l.packet_egress_link packet n.id) := by
    have path := settled_path_agree (a := packet) (b := packet) T ⟨rfl, rfl, rfl⟩
      (fun needs => by rw [no_choice (show l.image.spray = none by rw [T.net, plain])] at needs; cases needs)
    unfold scalar.TransitionState.packet_egress_link
    walk
  unfold scalar.TransitionState.install_hpcc_int_at
  cases kind : n.kind
  · walk <;> exact .inl ((purse_queue ‹_› _).1 ▸ ‹_›)
  · walk <;> exact .put rfl (by assumption) (int_queue (by assumption) _)

/-- An LP keeps its part if only the records of other LPs change. -/
theorem Part.aside (P : Part n k l) (X : Ahead W g k) (Y : Ahead W' g k') (host : n.kind = .Host → W'.host (home n).val = W.host (home n).val)
    (port : n.kind = .Switch → W'.port (home n).val = W.port (home n).val) : Part n k' l := by
  have rest : k' = { k with hosts := k'.hosts, switch_states := k'.switch_states } := by rw [Y.rest, X.rest]
  have hosts : seats l.hosts 0 = none ∨ seats k'.hosts (home n).val = seats k.hosts (home n).val := by
    cases kind : n.kind with
    | Host =>
      right
      unfold seats
      rw [Y.hosts.rows, X.hosts.rows, List.getElem?_mapIdx, List.getElem?_mapIdx, host kind, Y.hosts.indices, X.hosts.indices]
    | Switch =>
      left
      have := P.role
      rw [Role, kind] at this
      exact this
  have switches : vec l.switch_states 0 = none ∨ vec k'.switch_states (home n).val = vec k.switch_states (home n).val := by
    cases kind : n.kind with
    | Switch =>
      right
      unfold vec
      cases here : g.switch_states.val[(home n).val]? with
      | none =>
        have out := List.getElem?_eq_none_iff.mp here
        rw [List.getElem?_eq_none (by rw [Y.switches.size]; exact out), List.getElem?_eq_none (by rw [X.switches.size]; exact out)]
      | some s =>
        obtain ⟨q, x, Q⟩ := X.switches.at' here
        obtain ⟨u, y, U⟩ := Y.switches.at' here
        rw [x, y]
        have : u = q := alloc.vec.Vec.ext _ _ (by rw [U.rows, Q.rows, port kind])
        rw [this]
    | Host =>
      left
      have := P.role
      rw [Role, kind] at this
      exact this.1
  have scales : swifts k'.hosts (home n).val = swifts k.hosts (home n).val := by
    have : HostArm.swiftTables k'.hosts = HostArm.swiftTables k.hosts := (congrArg Prod.snd Y.hosts.tabled).trans (congrArg Prod.snd X.hosts.tabled).symm
    unfold swifts; rw [this]
  rw [rest]
  exact { P with
    hosts := fun a h => hosts.elim (fun gone => by simp [gone] at h) fun e => e.trans (P.hosts a h)
    switches := fun a h => switches.elim (fun gone => by simp [gone] at h) fun e => e.trans (P.switches a h)
    scales := fun h => scales.trans (P.scales h) }

/-- **A record arrives.** The worker installs it, and its state is still the part of the serial state without the records on their way. -/
theorem Part.lands {packet : Packet} {rec : hpcc.HpccPacketInt} (P : Part n k l) (X : Ahead W g k) (due : Lands g.image W n packet rec W') (plain : g.image.spray = none)
    (seated : n.kind = .Host → seats l.hosts 0 ≠ none) (placed : n.kind = .Switch → vec l.switch_states 0 ≠ none) (run : scalar.TransitionState.install_hpcc_int_at l n packet rec = ok (.Ok (), l')) :
    ∃ k', Ahead W' g k' ∧ Part n k' l' := by
  have whole : g.local_node = none := by have := P.whole; rwa [X.rest] at this
  obtain ⟨k', serial, Y⟩ := install_back X whole plain due (fun h => by
    obtain ⟨a, here⟩ := Option.ne_none_iff_exists'.mp (seated h)
    rw [P.hosts a here]; nofun) fun h gone => by
    obtain ⟨a, here⟩ := Option.ne_none_iff_exists'.mp (placed h)
    have there := P.switches a here
    unfold vec at there
    rw [List.getElem?_eq_none (by rw [X.switches.size]; exact List.getElem?_eq_none_iff.mp gone)] at there
    cases there
  exact ⟨k', Y.1, (lands_agree (P.twin nothing fun _ h => h.elim) (by rw [X.rest]; exact plain) _ _ serial run () () rfl rfl).part⟩

/-- With no record on its way, both states are the serial one. -/
theorem thin_none {t : Telemetry} : thin (fun _ => none) t = t := alloc.vec.Vec.ext _ _ (by rw [thin_val]; simp)
theorem link_none {l : Option image.HostPfcState} : thinLink (fun _ => none) l = l := by
  rcases l with _ | ⟨_, _, _ | _ | _ | _⟩ <;> simp only [thinLink, thinPfc, thinExtra, thinHpcc, thin_none]
theorem control_none {c : Option image.SwitchLinkControl} : thinControl (fun _ => none) c = c := by
  have same : thinInt (fun _ => none) = id := funext fun s => by simp only [thinInt, thin_none, id]
  rcases c with _ | _ | _ | _ | _ | _ | _ <;> first | (simp only [thinControl, thinInt, thin_none]; done) | simp only [thinControl, same, Option.map_id, id]

/-- No record on its way to any LP. -/
def Way.still (W : Way) : Way := ⟨fun _ _ => none, fun i => ⟨fun _ _ => none, (W.port i).links⟩⟩

theorem Ahead.still (X : Ahead W g k) : Ahead W.still g g := by
  refine ⟨⟨?_, fun i s h => ⟨(X.hosts.full i s h).sorted, nofun⟩, rfl, rfl⟩, ⟨rfl, fun i s s' h h' => ?_⟩, rfl⟩
  · apply List.ext_getElem?
    intro m
    rw [List.getElem?_mapIdx]
    cases (HostArm.states g.hosts)[m]? with
    | none => rfl
    | some s => simp only [Option.map_some, Way.still, link_none]
  · cases h.symm.trans h'
    obtain ⟨q, _, Q⟩ := X.switches.at' h
    refine ⟨s.queues, rfl, ?_, Q.links, fun c u here => ⟨(Q.full c u here).sorted, nofun⟩⟩
    apply List.ext_getElem?
    intro m
    rw [List.getElem?_mapIdx]
    cases s.queues.val[m]? with
    | none => rfl
    | some s => simp only [Option.map_some, Way.still, control_none]

/-- When no record is on its way to `n`, its state is the part of the serial state itself. -/
theorem Part.landed (P : Part n k l) (X : Ahead W g k) (host : n.kind = .Host → ∀ p, W.host (home n).val p = none)
    (port : n.kind = .Switch → ∀ c p, W.port (home n).val c p = none) : Part n g l :=
  P.aside X X.still (fun h => (funext (host h)).symm) fun h => by
    have : (W.port (home n).val).due = fun _ _ => none := funext fun c => funext (port h c)
    exact congrArg (PortSet.mk · _) this.symm

end LocalProof
