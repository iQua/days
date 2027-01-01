import Proof.Round.Knows
import Proof.Round.Undue
import Proof.Local.RowsSwift
import Proof.Local.AdaptiveArrival

/-! # Each handler does the same at the worker

`Shipped.agree`: on a step of the shipped serial run, the call of the worker does what the serial call does, for each of the nine handlers. So the premises
of step 3 (`Proof/Local`) hold there. This file is about runs without HPCC and Swift; [Swifts.lean](Swifts.lean) and [Hpccs.lean](Hpccs.lean) are about the
others. The facts about the serial run are in [Knows.lean](Knows.lean) and [Ports.lean](Ports.lean). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.HostArm (states)
open DispatchProof.Completion (same)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows}
  {n : Node} {g k l l' x y z : State}

/-! ## The dispatcher -/

section
variable {S D : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}
open DispatchProof.Sizes (Holds)

theorem launch_out {port p target} : Holds (scalar.switch.TransitionState.launch false x n parent port p target none) fun v => v.2.2 = none := by
  unfold scalar.switch.TransitionState.launch; dsimp only; unwind <;> rfl

theorem credit_out {port} : Holds (scalar.switch.TransitionState.switch_credit_tx_ready false S x n parent port children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  dsimp only
  unwind <;> first | rfl | exact launch_out _ ‹_›

attribute [local irreducible] scalar.switch.TransitionState.switch_credit_tx_ready scalar.switch.TransitionState.launch in
theorem switch_out : Holds (scalar.switch.TransitionState.switch_tx_ready_with false S D x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  dsimp only
  repeat' first
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pair ?_
    | exact Holds.fail
    | refine Holds.pure ?_
    | refine DispatchProof.Sizes.Holds.either (fun _ => ?_) fun _ => ?_
    | split
  all_goals first | rfl | exact credit_out _ ‹_› | exact launch_out _ ‹_›

theorem send_out {target d} : Holds (scalar.host.TransitionState.send_host_int false x n target d none) fun v => v.2.2 = none := by
  unfold scalar.host.TransitionState.send_host_int
  unwind; rfl

theorem host_out : Holds (scalar.host.TransitionState.host_tx_ready false S D x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.host.TransitionState.host_tx_ready
  dsimp only
  unwind <;> first | rfl | exact send_out _ ‹_›

end

/-! ## Two calls that agree -/

/-- **What the theorems about the handlers give for a run without HPCC.** `k` is the serial state without the SACK blocks on their way, and the serial call from `k`
    ends in `y`. The premises are those of `Agree`. -/
def AgreeOff (m : Mark) (S F T : Bool) (left : Nat → Prop) (pin : Node → Nat → Prop) (Stands : Node → Step → Prop) : Prop :=
  ∀ {n : Node} {s : Step} {k y l l' : State} {cs : List Raw}, Rowed s.before k → Rowed s.called y → Part n k l → Formed F n l → Stands n s → n.id = s.parent.target →
    (s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0) →
    (∀ q, sent (packets l q) = serves k n q) → (s.parent.kind = .TxReady → CaughtUp (k, l)) →
    (∀ q, pin n q → packets l q ≠ none) → Calls false S F T n s.parent s.before s.called s.children → Calls false S F T n s.parent k y s.children →
    Calls false S (flag false l) T n s.parent l l' cs → cs = s.children ∧ ∃ z, Passed T n cs z y ∧ Handled F left n (project m s.parent) k l z l'

/-- A call that moves no SACK blocks. -/
theorem handled {F PORTS : Bool} {A : Owned} {left : Nat → Prop} {a : Event} {c c' : alloc.vec.Vec event.Event} (both : c = c' ∧ Twin n A (k, l) y l')
    (plain : ∀ e ∈ c.val, e.target ≠ n.id → ∀ x, packets y e.payload.val = some x → HostArm.SackTable.carries x.descriptor.kind = false)
    (busy : ∀ q, ¬A.busy q) (has : ∀ q, A q ↔ Brings left a ∧ q = a.payload) (first : ∀ q, A.first q → A q ∧ a.kind ≠ .remoteArrival)
    (ends : ∀ q, A.ends q → a.kind = .txComplete ∧ q = a.payload) (stamped : ∀ q, ¬A.stamped q) : c'.val = c.val ∧ ∃ z, Passed PORTS n c'.val z y ∧ Handled F left n a k l z l' := by
  obtain ⟨rfl, T⟩ := both
  exact ⟨rfl, y, .quiet rfl plain, A, T, busy, has, first, ends, fun q no => absurd no (stamped q)⟩

theorem _root_.LocalProof.Rowed.table (R : Rowed x y) : packets y = packets x := by rw [R.rest]
theorem _root_.LocalProof.Rowed.saves (R : Rowed x y) (p : Nat) : saved y.packets p = saved x.packets p := by rw [R.rest]

/-- With the port flag off, no queue of this switch has a reply table.
    Even the enabled handover relation cannot move a row there. -/
theorem Passed.for_switch {PORTS : Bool} {cs : List Raw} (whole : z.local_node = none)
    (missing : PORTS = false → Lacks n z) (pass : Passed true n cs z y) : Passed PORTS n cs z y := by
  cases PORTS with
  | true => exact pass
  | false =>
    rcases pass with ⟨eq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, take, _⟩
    · exact .inl ⟨eq, .inr (missing rfl)⟩
    · exact absurd take ((missing rfl).refuses whole)

section
variable (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E T member owner

/-- **Only a start of a transmission sends a packet with SACK blocks.** -/
theorem Shipped.quietly (R' : Rowed s.called y) (other : s.parent.kind ≠ .TxReady) :
    ∀ e ∈ s.children, e.target ≠ n.id → ∀ x, packets y e.payload.val = some x → HostArm.SackTable.carries x.descriptor.kind = false := fun c mem away x here => by
  by_contra carried'
  have carried' : HostArm.SackTable.carries x.descriptor.kind = true := by simpa using carried'
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have away : (project r.c.marks c).target ≠ f.node.id := fun eq => away ((UScalar.eq_of_val_eq (eq.trans T.called.returned.target)).trans owner.symm)
  obtain ⟨channel, declared, all, _⟩ := T.effects.channels _ inside away
  obtain ⟨_, _, _, _, is⟩ := E.directed channel declared
  have remote : (project r.c.marks c).kind = .remoteArrival := all.2.2.1.symm.trans is
  have lane : (r.image.packetIdentity c.payload.val).kind.deliveryLane = some .service := by
    rw [E.lane_of T.after (x := x) (R'.table ▸ here)]
    cases h : x.descriptor.kind <;> rw [h] at carried' <;> first | rfl | cases carried'
  have none' := (E.started T).quiet other
  have : (project r.c.marks c).payload ∈ carried r.image .remoteArrival f.result.children := List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, decide_eq_true ⟨remote, lane⟩⟩, rfl⟩
  rw [none'] at this; cases this

/-- **A host hands over reply rows only with the port flag on.** -/
theorem Shipped.handing (R' : Rowed s.called y) (ready : s.parent.kind = .TxReady) {c : alloc.vec.Vec event.Event} (kids : s.children = c.val) (whole : z.local_node = none)
    (W : HostHanding r.TRIM n s.parent (alloc.vec.Vec.new _) c z y) : Passed r.TRIM n c.val z y := by
  cases on : r.TRIM with
  | false =>
    rw [on] at W
    exact .inl ⟨W, .inl fun _ _ _ _ _ => rfl⟩
  | true =>
  rw [on] at W
  change Handing n s.parent _ c z y at W
  have table := (W.handed whole).rowed.table
  refine (W.passed rfl whole owner.symm fun e mem kind' bears => E.away T member owner ready (kids ▸ mem) kind' ?_).imp_left (And.imp_right .inl)
  obtain ⟨x, here, is⟩ := bears
  exact ⟨x, R'.table ▸ table ▸ here, is⟩

/-- **A start at a switch hands over what `Switched` says.** If it moves nothing, then the switch has no table for SACK blocks. -/
theorem Shipped.switched (R : Rowed s.before k) (R' : Rowed s.called y) (ready : s.parent.kind = .TxReady) (switch : n.kind = .Switch) {c : alloc.vec.Vec event.Event} (kids : s.children = c.val)
    (whole : z.local_node = none) (W : Switched false r.TRIM n s.parent k (alloc.vec.Vec.new _) c z y) : Passed r.TRIM n c.val z y := by
  have back := (W.handed whole).rowed
  have missing (off : r.TRIM = false) : Lacks n s.called := E.lacks (g := s.after) T.after switch off
  apply Passed.for_switch whole fun off => ((missing off).back R').moved back
  rcases W.passed rfl whole owner.symm fun e mem kind' bears => E.away T member owner ready (kids ▸ mem) kind' (by
      obtain ⟨x, here, is⟩ := bears
      exact ⟨x, R'.table ▸ back.table ▸ here, is⟩) with ⟨eq, plain | off | credited⟩ | moved
  · exact .inl ⟨eq, .inl plain⟩
  · exact .inl ⟨eq, .inr (((missing off).back R').moved back)⟩
  · have here : Lacks n s.before := (lacks_credited E T.sync R switch credited).moved R
    have now : Lacks n s.called := lacks_along (g' := s.after) T.sync T.after here
    exact .inl ⟨eq, .inr ((now.back R').moved back)⟩
  · exact .inr moved

end

/-- The packet that arrives has the size that a switch may save. -/
theorem Shipped.fitting (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (R : Rowed s.before k) (P : Part n k l) {q : Nat} {y : StoreSpec.Entry image.PacketDescriptor} (here : packets l q = some y)
    (idle : y.resident.transmitters = 0) : Small k.image y.descriptor := by
  obtain ⟨x, there, C⟩ := (P.held q).copy y here
  rw [← (C.exact idle).1, R.alike.image]
  exact E.small T.sync (R.table ▸ there)

theorem host_kind {h : model.TransitionHandler} {k : NodeKind} {e : EventKind} (branch : handler h = (k, e)) (is : k = (descriptor n).kind) :
    ((handler h).1 = .host → n.kind = .Host) ∧ ((handler h).1 = .switch → n.kind = .Switch) := by
  subst is; rw [branch]
  cases i : n.kind <;> simp [descriptor, i, role]

/-- What a start at a switch does in the dispatcher. -/
theorem switch_ran {S D : Bool} {x y : State} {a : Raw} {children c : alloc.vec.Vec event.Event} {o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (run : scalar.TransitionState.dispatch_selected false S D x n .SwitchTxReady a children none = ok (.Ok (), y, c, o)) :
    ∃ r, scalar.switch.TransitionState.switch_tx_ready_with false S D x n a children none = ok (.Ok r, y, c, o) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨r, _, _, _⟩, one, run⟩ := Completion.bound run
  cases r with
  | Err => simp at run
  | Ok b =>
    dsimp only [uncurry] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run; exact ⟨b, one⟩

/-- Without HPCC no call gives back a telemetry record for a packet that it sends. -/
theorem selected_out {S D : Bool} {h : model.TransitionHandler} {x y : State} {a : Raw} {c : alloc.vec.Vec event.Event} {o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (run : scalar.TransitionState.dispatch_selected false S D x n h a (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, o)) : o = none := by
  cases h <;> first | (simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run; exact host_out _ run) | skip
  case SwitchRemoteArrival =>
    rw [Routing.selected] at run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Completion.bound run
    cases same run; rfl
  case SwitchTxReady =>
    obtain ⟨_, one⟩ := switch_ran run
    exact switch_out _ one
  all_goals (simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run; obtain ⟨⟨_, _, _⟩, _, run⟩ := Completion.bound run; cases same run; rfl)

section
variable {pin : Node → Nat → Prop}

/-- A worker includes each packet in service in its load. The row
    relation leaves packet counts and the bytes saved by trimming intact. -/
theorem Backed.service (T : Taken r SWIFT s before b f) (R : Rowed s.before k) (P : Part n k l)
    (switch : n.kind = .Switch) (count : ∀ q, sent (packets l q) = serves k n q) : LocalProof.Adaptive.Service k l where
  busy sw here q port id active := by
    rw [count]
    simp only [serves, switch, P.switches sw here, Option.elim_some, ← busy_count]
    exact Nat.ne_of_gt (List.count_pos_iff.mpr (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨q, port, active⟩)))
  cut p e here short := by
    rw [R.table] at here
    rw [R.saves] at short
    have one := T.sync.valid.2.2.2.2.2.2.2.2.1.2.single p e here short
    exact ⟨one.1, one.2.1⟩

/-- The validator supplies the physical switch and the fabric used by
    the adaptive operation. They are unchanged when messages are in flight. -/
theorem Shipped.fabric (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (R : Rowed s.before k)
    (member : n ∈ s.before.image.nodes.val) (switch : n.kind = .Switch)
    (plan : spray.SprayImage) (at' : k.image.spray = some plan) (mode : plan.config.mode = .Adaptive) :
    AdaptiveArm.Point k.image plan n ∧ Completion.Joined k.image plan.fabric := by
  have net := (still_of T.sync).image
  rw [R.alike.image, net] at at' ⊢
  rw [net] at member
  have prepared := E.shared.switchArrival.prepared
  exact ⟨prepared.point (prepared.adaptive plan at' mode).1 member switch, (E.woven plan at').joined⟩

/-- **Five handlers do the same at the worker in each run without HPCC**: those of a switch, the end of a transmission, and the first packet of a source. No one of them looks at Swift. -/
theorem Shipped.usual (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target) (R : Rowed s.before k) (R' : Rowed s.called y)
    (P : Part n k l) (steering : Steering n s k l)
    (count : ∀ q, sent (packets l q) = serves k n q) (clear : s.parent.kind = .TxReady → CaughtUp (k, l))
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0)
    {h : model.TransitionHandler} (branch : handler h = (EventProof.role n.kind, EventProof.kind s.parent.kind)) {c c' : alloc.vec.Vec event.Event} (kids : s.children = c.val)
    (run : scalar.TransitionState.dispatch_selected false r.SPRAY r.TRIM k n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, none))
    (run' : scalar.TransitionState.dispatch_selected false r.SPRAY r.TRIM l n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), l', c', none))
    (which : n.kind = .Switch ∨ s.parent.kind = .TxComplete ∨ s.parent.kind = .PacketArrival) :
    c'.val = c.val ∧ ∃ z, Passed r.TRIM n c'.val z y ∧ Handled SWIFT (Left r) n (project r.c.marks s.parent) k l z l' := by
  have on : r.SPRAY = k.spray.isSome := by rw [R.alike.spray]; exact E.sprayer T
  have settled := E.settled' T
  have once := waits_once R P (E.once T member)
  have ids := E.out T member
  have role := host_kind branch rfl
  have event : (handler h).2 = (project r.c.marks s.parent).kind := by rw [branch]; rfl
  have quiet := fun no => kids ▸ E.quietly T member owner R' no
  have single : saved k.packets s.parent.payload.val ≠ 0#u32 → sent (packets k s.parent.payload.val) = 1 := by rw [R.table, R.saves]; exact settled.single _
  cases h <;> simp only [handler] at role event
  case HostTxReady | HostRemoteArrival | HostPacingTimer | HostRetransmissionTimeout =>
    rcases which with no | no | no
    · cases (role.1 trivial).symm.trans no
    all_goals (rw [show (project r.c.marks s.parent).kind = EventProof.kind s.parent.kind from rfl, no] at event; cases event)
  case SwitchTxReady =>
    have kind' : s.parent.kind = .TxReady := kind_injective event.symm
    have dry : ∀ p, saved k.packets p = 0#u32 := fun p => (R.saves p).trans (Backed.dry T kind' p)
    obtain ⟨_, one⟩ := switch_ran run
    obtain ⟨_, two⟩ := switch_ran run'
    obtain ⟨rfl, z, W, T'⟩ := switch_tx_ready_same (l := l) (g := k) P (role.2 trivial) (steering.wakes kind') (clear kind') (once.2 (role.2 trivial)) dry one two
    refine ⟨rfl, z, E.switched T member owner R R' kind' (role.2 trivial) kids T'.whole W, _, T', fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩, fun _ h => h.elim, fun _ h => h.elim,
      fun q waits => ⟨event.symm, .inl (.inr waits), fun host => (by cases host.symm.trans (role.2 trivial)), fun x y here there => ?_⟩⟩
    · rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
    · obtain ⟨y₀, was, zero⟩ := P.rests q waits
      exact (T'.moved q).both (fun h => h.elim) y₀ was zero x y here there
  case' SwitchRemoteArrival =>
    rw [Routing.selected] at run run'
  all_goals
    try simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run run'
    obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound run
    obtain ⟨⟨_, _, _⟩, two, eq'⟩ := Completion.bound run'
    cases same eq
    cases same eq'
  case HostTxComplete =>
    have kind' : s.parent.kind = .TxComplete := kind_injective event.symm
    refine handled (host_tx_complete_same P on single one two) (quiet (by rw [kind']; nofun)) (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun q h => ⟨event.symm, h⟩) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case SwitchTxComplete =>
    have kind' : s.parent.kind = .TxComplete := kind_injective event.symm
    refine handled (switch_tx_complete_same P on (role.2 trivial) single one two) (quiet (by rw [kind']; nofun)) (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun q h => ⟨event.symm, h⟩) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case HostPacketArrival =>
    have kind' : s.parent.kind = .PacketArrival := kind_injective event.symm
    refine handled (host_packet_arrival_same P (role.1 trivial) (idle (.inr (.inl kind'))) (fun yes => steering.starts kind' (role.1 trivial) (fun no => ?_)) one two) (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inr (.inl event.symm), h⟩, fun h => h.2⟩) (fun q h => ⟨h, fun no => ?_⟩) (fun _ h => h.elim) fun _ h => h
    · rw [yes, R.alike.spray, no] at on; cases on
    · cases event.symm.symm.trans no
  case SwitchRemoteArrival =>
    have kind' : s.parent.kind = .RemoteArrival := kind_injective event.symm
    have still := still_of T.sync
    have choosing := still.choosing.of R.alike.image R.alike.spray
    have planned : k.spray.isSome = k.image.spray.isSome := by
      rw [R.alike.spray, R.alike.image, still.image, still.sprays]
    refine handled (switch_arrival_same P on (role.2 trivial) (E.sole T.sync R P member (role.2 trivial)) (fun y here => E.fitting T R P here (idle (.inl kind') y here)) (idle (.inl kind')) ?_
      (steering.lands kind' (role.2 trivial)) (steering.plain kind') choosing planned (fun plan at' mode => by
        have checked := E.fabric T R member (role.2 trivial) plan at' mode
        exact ⟨checked.1, checked.2, Backed.service T R P (role.2 trivial) count⟩) one two) (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inl event.symm, h⟩, fun h => h.2⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    exact fun inside => ids (.inl event.symm) (R.alike.lines n ▸ Part.lined P (.inr inside))

/-- The host table names the packet that this LP transmits. -/
theorem serving_at {h : image.HostState} {p : event.PayloadId} (host : n.kind = .Host)
    (at' : (states z.hosts)[(home n).val]? = some h) (is : h.in_service = some p) : serves z n p.val ≠ 0 := by
  unfold serves; rw [host]; dsimp only; rw [at']; simp [is]

/-- An NSCC ACK in service enables both writes. The other hosts need not
    have selective tables, even when the serial flag is set. -/
theorem Shipped.flags (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val)
    (owner : n.id = s.parent.target) (R : Rowed s.before k) (R' : Rowed s.called y) (P : Part n k l)
    (host : n.kind = .Host) (due : s.parent.kind = .TxReady) : SameFlag n k l y := by
  rintro ⟨h, p, e, slot, busy, here, ack⟩
  obtain ⟨u, _, was, rfl⟩ := R'.rows _ _ slot
  have enabled : selects k.image n = true := by
    rw [R.alike.image, (still_of T.sync).image]
    exact E.selective T member owner host due (serving_at host was busy) (R'.table ▸ here) ack
  exact ((Backed.chosen T R host).flag enabled).trans (P.selective.trans enabled).symm

/-- **Each handler does the same at the worker**, in a run without HPCC and Swift. -/
theorem Shipped.agree_plain (E : Shipped r t false) (off : r.HPCC = false) (pinned : Pinned r pin) :
    AgreeOff r.c.marks r.SPRAY false r.TRIM (Left r) pin (Stands r false) := by
  intro n s k y l l' cs R R' P form stands owner idle count clear keeps call₀ call call'
  obtain ⟨before, b, f, T⟩ := stands
  have on : r.SPRAY = k.spray.isSome := by rw [R.alike.spray]; exact E.sprayer T
  have shown := form
  have form : swifted l = false := form.plain rfl
  obtain ⟨h, c, look, run, kids⟩ := call
  obtain ⟨h', c', look', run', rfl⟩ := call'
  obtain ⟨h₀, c₀, look₀, run₀, _⟩ := call₀
  rw [P.net, look] at look'
  obtain rfl : h = h' := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look'))
  rw [R.alike.image, look₀] at look
  obtain rfl : h₀ = h := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look))
  rw [flag, form, Bool.and_false] at run'
  simp only [Bool.false_eq_true, ite_false] at run run' run₀
  obtain ⟨o, run⟩ := run
  obtain ⟨o', run'⟩ := run'
  obtain ⟨o₀, run₀⟩ := run₀
  obtain rfl := selected_out run
  obtain rfl := selected_out run'
  obtain ⟨member, _, _, branch⟩ := dispatch_target look₀
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  have steering := E.steering T member owner R P shown idle
  rw [kids]
  refine (Classical.em (n.kind = .Switch ∨ s.parent.kind = .TxComplete ∨ s.parent.kind = .PacketArrival)).elim
    (E.usual T member owner R R' P steering count clear idle branch kids run run') fun which => ?_
  have role := host_kind branch rfl
  have settled := E.settled' T
  have once := waits_once R P (E.once T member)
  have ids := E.out T member
  have quiet := fun no => kids ▸ E.quietly T member owner R' no
  have event : (handler h₀).2 = (project r.c.marks s.parent).kind := by rw [branch]; rfl
  cases h₀ <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run run' run₀ <;> simp only [handler] at role event
  case SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => exact absurd (.inl (role.2 trivial)) which
  case HostTxComplete => exact absurd (.inr (.inl (kind_injective event.symm))) which
  case HostPacketArrival => exact absurd (.inr (.inr (kind_injective event.symm))) which
  case HostTxReady =>
    have kind' : s.parent.kind = .TxReady := kind_injective event.symm
    have dry : ∀ p, saved k.packets p = 0#u32 := fun p => (R.saves p).trans (Backed.dry T kind' p)
    have steered : r.SPRAY = true → DispatchProof.Completion.Steered k := fun _ plan rt => by
      rw [R.alike.image, R.alike.spray]; exact (still_of T.sync).choosing.steered plan rt
    have host := role.1 trivial
    obtain ⟨rfl, z, W, T', r, serves', way⟩ := ready_writes (fun q => Serving l' q ∧ AckLeaves n y)
      P host (once.1 host) dry (E.roots T member R host P) (steering.wakes kind') steered
      (fun _ _ => E.flags T member owner R R' P host kind') (fun ack _ _ serving => ⟨serving, ack⟩) run run'
    refine ⟨rfl, z, E.handing T member owner R' kind' kids T'.whole W, _, T', fun _ h => h,
      fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩, fun _ h => h.elim, fun _ h => h.elim, fun q stamped => ?_⟩
    · rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
    · obtain ⟨⟨p, serving, rfl⟩, h, p', e, slot, busy, here, ack⟩ := stamped
      obtain ⟨from', x, w, old, new, same⟩ := way p (serves'.one serving)
      obtain ⟨u, at', is⟩ := T'.serving serving
      have rows := (W.handed T'.whole).rowed
      obtain ⟨_, there⟩ := rows.host at'
      cases slot.symm.trans there
      obtain rfl : p = p' := Option.some.inj (is.symm.trans busy)
      exact ⟨event.symm, from'.imp .inl And.left, fun _ => ⟨.inr ⟨e, rows.table ▸ here, ack⟩, serving_at host at' is⟩,
        fun x' w' old' new' => by cases old.symm.trans old'; cases new.symm.trans new'; exact same.symm⟩
  all_goals
    obtain ⟨⟨_, _, _⟩, zero, eq⟩ := Completion.bound run₀
    cases same eq
    obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound run
    cases same eq
    obtain ⟨⟨_, _, _⟩, two, eq⟩ := Completion.bound run'
    cases same eq
  case HostRemoteArrival =>
    have kind' : s.parent.kind = .RemoteArrival := kind_injective event.symm
    refine handled (remote_arrival_same P (role.1 trivial) on (Backed.chosen T R (role.1 trivial)) (idle (.inl kind')) ?_ (steering.plain kind') (fun _ => steering.hears kind') one two)
      (quiet (by rw [kind']; nofun)) (fun _ h => h) (fun q => ⟨fun h => ⟨.inl event.symm, h⟩, fun h => h.2⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    exact fun inside => ids (.inl event.symm) (R.alike.lines n ▸ Part.lined P (.inl inside))
  case HostRetransmissionTimeout =>
    have kind' : s.parent.kind = .RetransmissionTimeout := kind_injective event.symm
    have known := Shipped.tokened T E pinned member (role.1 trivial) keeps zero
    refine handled (host_timeout_same P (role.1 trivial) (Backed.chosen T R (role.1 trivial)) (fun x here => known x (R.table ▸ here)) one two) (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case HostPacingTimer =>
    have kind' : s.parent.kind = .PacingTimer := kind_injective event.symm
    have moves : ∀ q, LocalProof.Carried k s.parent.payload q ↔ LocalProof.Carried s.before s.parent.payload q := fun q => by unfold LocalProof.Carried; rw [R.table]
    refine handled (host_pacing_same P (role.1 trivial) on (idle (.inr (.inr kind'))) ?_ (fun h => by rw [R.alike.spray]; exact E.unsent off T kind' ((moves _).mp h)) one two) (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => (moves q).trans (E.timed off T kind' q)) (fun q h => ⟨h, fun no => ?_⟩) (fun _ h => h.elim) fun _ h => h
    · intro inside
      have inside := R.alike.lines n ▸ Part.lined P (.inl inside)
      by_cases left : Left r s.parent.payload.val
      · cases settled.one _ _ _ (show At (Left r) s.before s.pending _ (.line n.id.val) from ⟨n, member, rfl, inside⟩) (show At (Left r) s.before s.pending _ .left from left)
      · exact ids (.inr (.inr ⟨event.symm, left⟩)) inside
    · cases event.symm.symm.trans no

end

/-! ## From a call to a round -/

/-- The LP and the event of a handler. -/
theorem serves_of {h : model.TransitionHandler} {a : Raw} {m : Mark} (branch : handler h = (EventProof.role n.kind, EventProof.kind a.kind)) : Serves n (project m a) h := by
  have role := host_kind branch rfl
  have event : (project m a).kind = (handler h).2 := by rw [branch]; rfl
  cases h <;> simp only [handler] at role event <;> first | trivial | exact role.1 trivial | exact role.2 trivial | exact ⟨role.1 trivial, event⟩ | exact ⟨role.2 trivial, event⟩

/-- **In a run without HPCC the theorems about the handlers give `Agree`.** The serial call reads no SACK blocks that are on their way (`Settled.undue`), so it does the
    same from the state of the workers. The worker uses the same port flag as the serial loop. -/
theorem Shipped.agree_off (E : Shipped r t SWIFT) {pin : Node → Nat → Prop} {horizon : Nat} (agree : AgreeOff r.c.marks r.SPRAY SWIFT r.TRIM (Left r) pin (Stands r SWIFT)) :
    Agree r.c.marks false r.SPRAY SWIFT r.TRIM (Left r) pin horizon (Stands r SWIFT) := by
  intro n s k l l' cs flight fs D flying near P form stands owner idle count clear keeps _ call works
  obtain ⟨V, W, ⟨g₁, O, C, eq, none'⟩, _⟩ := D
  subst eq
  obtain ⟨before, b, f, T⟩ := id stands
  have ⟨h, c, look, run, kids⟩ := call
  obtain ⟨member, _, _, branch⟩ := dispatch_target look
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  have own : Undue W n s.before s.parent.payload h := (E.settled' T).undue C flying member (Backed.due T) near.1 (serves_of branch) rfl
  have whole := T.sync.valid.2.2.1.whole
  have store := T.sync.valid.2.2.1.store
  obtain ⟨y, call', O'⟩ : ∃ y, Calls false r.SPRAY SWIFT r.TRIM n s.parent k y s.children ∧ Owing W s.called y := by
    have look : scalar.dispatch_target k.image.nodes.deref s.parent = ok (.Ok (n, h)) := by rw [O.image]; exact look
    cases SWIFT with
    | true => obtain ⟨y, run', O'⟩ := dispatch_swift_rows O whole store own branch run; exact ⟨y, ⟨h, c, look, run', kids⟩, O'⟩
    | false =>
      obtain ⟨o, run⟩ := run
      obtain ⟨y, run', O'⟩ := dispatch_rows O whole store own run
      exact ⟨y, ⟨h, c, look, ⟨o, run'⟩, kids⟩, O'⟩
  obtain ⟨same, z, passed, handled⟩ := agree O.rowed O'.rowed P form stands owner idle count clear keeps call call' works.1
  have image : s.called.image = s.before.image := (still_of T.after).image.trans (still_of T.sync).image.symm
  exact ⟨same, z, y, passed, ⟨V.still, W, ⟨y, O', image ▸ C, rfl, fun f mem => (List.mem_append.mp mem).elim (none' f) (works.2 f)⟩, .still⟩, handled⟩

end RoundProof
