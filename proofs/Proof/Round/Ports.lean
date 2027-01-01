import Proof.Round.Leaving
import Proof.Round.Round
import Proof.Round.ThirdFlag
import Proof.Round.Sprayed

/-! # What a step finds at the ports of a switch, and in the packet table

The theorems of step 3 have premises about the ports of a switch and about the packets that a switch cuts. Here they come from the invariant of the serial run.
`k` is the state that the workers together have (`During`). It differs from the serial state in the tables of SACK blocks only (`Rowed`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets saved Compatible atDeparture trimOf tuningOf)
open DispatchProof.HostArm (wires)
open scoped DispatchProof.HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows}
  {n : Node} {g k l x y z : State} {m : MachineState Rows}

/-- A port of a state with other tables of blocks. -/
theorem _root_.LocalProof.Rowed.port (R : Rowed x y) {j q : Nat} {s : image.SwitchState} {u : image.SwitchQueueState} (at' : y.switch_states.val[j]? = some s) (here : s.queues.val[q]? = some u) :
    ∃ s₀ u₀, x.switch_states.val[j]? = some s₀ ∧ s₀.queues.val[q]? = some u₀ ∧ u₀.drop_mark = u.drop_mark ∧ Relinked u₀.pfc u.pfc := by
  obtain ⟨s₀, there, _, _, all⟩ := R.ports j s at'
  obtain ⟨u₀, c, here₀, rfl, linked⟩ := all q u here
  exact ⟨s₀, u₀, there, here₀, rfl, linked⟩

/-- The other direction: a port that was there is still there. -/
theorem _root_.LocalProof.Rowed.port' (R : Rowed x y) {j q : Nat} {s₀ : image.SwitchState} {u₀ : image.SwitchQueueState} (at' : x.switch_states.val[j]? = some s₀) (here : s₀.queues.val[q]? = some u₀) :
    ∃ s u, y.switch_states.val[j]? = some s ∧ s.queues.val[q]? = some u ∧ u₀.drop_mark = u.drop_mark ∧ Relinked u₀.pfc u.pfc := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨s, there⟩ : ∃ s, y.switch_states.val[j]? = some s := ⟨_, List.getElem?_eq_getElem (R.size ▸ inside)⟩
  obtain ⟨s₁, at₁, _, size, all⟩ := R.ports j s there
  cases at'.symm.trans at₁
  obtain ⟨u, here'⟩ : ∃ u, s.queues.val[q]? = some u := ⟨_, List.getElem?_eq_getElem (size ▸ (List.getElem?_eq_some_iff.mp here).1)⟩
  obtain ⟨u₁, c, here₁, rfl, linked⟩ := all q u here'
  cases here.symm.trans here₁
  exact ⟨s, _, there, here', rfl, linked⟩

theorem relinked_compatible {c c' : Option image.SwitchLinkControl} (L : Relinked c c') (ok' : Compatible c) : Compatible c' := by
  rcases L with rfl | ⟨p, t, rfl, rfl⟩ <;> exact ok'

theorem relinked_trims {c c' : Option image.SwitchLinkControl} (L : Relinked c c') : trimOf c' = trimOf c := by
  rcases L with rfl | ⟨p, t, rfl, rfl⟩ <;> rfl

/-- Only a port that has a table keeps one. -/
theorem relinked_sack {c c' : Option image.SwitchLinkControl} (L : Relinked c c') : (∀ p, c' ≠ some (.Sack p)) ↔ ∀ p, c ≠ some (.Sack p) := by
  rcases L with rfl | ⟨p, t, rfl, rfl⟩
  · rfl
  · exact ⟨fun no => absurd rfl (no _), fun no => absurd rfl (no _)⟩

/-- **A switch has a table for SACK blocks before a step of these tables if and only if it has one after.** -/
theorem Lacks.moved (L : Lacks n y) (R : Rowed x y) : Lacks n x := by
  refine ⟨L.1, fun s here u inside port is => ?_⟩
  obtain ⟨q, at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨s', u', here', at₂, _, linked⟩ := R.port' here at'
  exact (relinked_sack linked).mp (L.2 s' here' u' (List.mem_of_getElem? at₂)) port is

theorem Lacks.back (L : Lacks n x) (R : Rowed x y) : Lacks n y := by
  refine ⟨L.1, fun s here u inside port is => ?_⟩
  obtain ⟨q, at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨s', u', here', at₂, _, linked⟩ := R.port here at'
  exact (relinked_sack linked).mpr (L.2 s' here' u' (List.mem_of_getElem? at₂)) port is

/-! ## The ports of a state of the run -/

section
variable (sync : Synced r.image r.shape g m)
include sync

/-- A port of a state of the run is one of the image. -/
theorem wired_at {j : Nat} {s : image.SwitchState} (here : g.switch_states.val[j]? = some s) {u : image.SwitchQueueState} (inside : u ∈ s.queues.val) :
    ∃ ws ∈ wires r.net.switch_states.val, (u.egress_link, u.pfc.isSome, tuningOf u) ∈ ws :=
  ⟨HostArm.wiresOf s.queues.val, by rw [← (still_of sync).switches]; exact List.mem_map_of_mem (f := fun s : image.SwitchState => HostArm.wiresOf s.queues.val) (List.mem_of_getElem? here),
    List.mem_map_of_mem (f := fun q : image.SwitchQueueState => (q.egress_link, q.pfc.isSome, tuningOf q)) inside⟩

/-- **A port with SACK mixes no trimming with pauses or telemetry.** -/
theorem compatible_at (declared : descriptor n ∈ r.image.nodes) (switch : n.kind = .Switch) {s : image.SwitchState} (here : g.switch_states.val[(home n).val]? = some s) :
    ∀ u ∈ s.queues.val, Compatible u.pfc := by
  have at' := sync.arena _ declared
  have lined := sync.valid.2.2.2.2.2.2.2.2.1.1 _ declared
  obtain ⟨id, k, slot⟩ := n
  have home' : (home ⟨id, k, slot⟩).val = slot.val := StoreProof.cast_u32 slot
  cases switch
  change (((hostStorage r.values.sent).rows g .switch).map _)[slot.val]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  have row : (g.switch_states.val.mapIdx (SwitchArm.row r.values.sent g.switch_queue_bytes g.switch_pfc_orders g.image))[slot.val]? = some R := row
  rw [List.getElem?_mapIdx, ← home', here] at row
  cases row
  rw [← eq] at lined
  intro u mem
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  simp only [descriptor, role, SwitchArm.LinedAt] at lined
  have lines := SwitchArm.EachPort.decode_iff.mp lined i _ (SwitchArm.port_read found)
  exact (SwitchArm.compatible_unrecorded _).mp
    (lines.controls (SwitchArm.erase u) (SwitchArm.atPort_read found).1)

variable (E : Shipped r t SWIFT)
include E

/-- The ports of a worker are those of its switch. -/
theorem Shipped.sole (R : Rowed g k) (P : Part n k l) (member : n ∈ g.image.nodes.val) (switch : n.kind = .Switch) : Sole l := fun s here u inside => by
  obtain ⟨q, at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨s₀, u₀, there, at₀, _, linked⟩ := R.port (P.switches s here) at'
  exact relinked_compatible linked (compatible_at sync (E.declared sync member) switch there u₀ (List.mem_of_getElem? at₀))

/-- **Without the flag of the driver, no port of a worker trims or marks at departure.** -/
theorem Shipped.untuned (R : Rowed g k) (P : Part n k l) (off : r.TRIM = false) : Untuned l where
  away := by rw [P.mine]; nofun
  ports := fun s here u inside => by
    obtain ⟨q, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨s₀, u₀, there, at₀, mark, linked⟩ := R.port (P.switches s here) at'
    obtain ⟨ws, listed, own⟩ := wired_at sync there (List.mem_of_getElem? at₀)
    obtain ⟨departs, trims, _⟩ := E.shared.switchReady.tuned.plain off ws listed _ own
    simp only [tuningOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at departs trims
    exact ⟨mark ▸ departs, (relinked_trims linked).trans trims⟩

/-- **Without the flag of the driver no switch has a table for SACK blocks.** -/
theorem Shipped.lacks (switch : n.kind = .Switch) (off : r.TRIM = false) : Lacks n g := ⟨switch, fun s here u inside port is => by
  obtain ⟨ws, listed, own⟩ := wired_at sync here inside
  have no := (E.shared.switchReady.tuned.plain off ws listed _ own).2.2
  simp [tuningOf, is] at no⟩

/-- **The size of a data packet that a switch may cut fits in the entry of the packet table.** -/
theorem Shipped.small {p : Nat} {x : StoreSpec.Entry image.PacketDescriptor} (here : packets g p = some x) : Small g.image x.descriptor := fun h kind selects => by
  have still := still_of sync
  rw [still.image] at selects
  have now : r.facts.identity g p = some (SwitchArm.factsOf x.descriptor) := by
    change (packets g _).map _ = _
    rw [here, Option.map_some, SwitchArm.Facts.intact]
    change HostArm.kindOf x.descriptor.kind ≠ _
    rw [kind]; nofun
  exact (E.shared.switchArrival.attempts x.descriptor h kind (SwitchArrive.selective_pair selects) (((during_of sync).fits _ _ now).imp And.right id)).2

end

/-- A switch with a port for credits has no table: it has only this port. -/
theorem lacks_credited (E : Shipped r t SWIFT) (sync : Synced r.image r.shape g m) (R : Rowed g k) (switch : n.kind = .Switch) {H : Bool} (C : Credited H n k) : Lacks n k := by
  obtain ⟨i, s, u, c, slot, here, inside, credit⟩ := C
  have whole : k.local_node = none := by rw [R.rest]; exact sync.valid.2.2.1.whole
  have place : i = home n := by
    simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at slot
    cases Completion.same slot; rfl
  subst place
  have ordinary : Routing.adaptive r.net = false := by
    by_contra on
    obtain ⟨j, named⟩ := List.getElem?_of_mem inside
    obtain ⟨s₀, u₀, there, first, _, linked⟩ := R.port here named
    have free := (SwitchArm.unmonitored E.shared.switchReady.uncontrolled (Bool.eq_true_of_not_eq_false on)
      (still_of sync) (List.mem_of_getElem? there) (List.mem_of_getElem? first)).2
    rcases linked with eq | ⟨p, t, _, eq⟩
    · rw [eq, SwitchArrive.credit_none H free] at credit
      cases Completion.same credit
    · rw [eq] at credit
      unfold image.SwitchLinkControl.credit_in at credit
      cases Completion.same credit
  refine ⟨switch, fun s' here' v inside' port is => ?_⟩
  cases here.symm.trans here'
  obtain ⟨s₀, there, _, size, _⟩ := R.ports _ _ here
  obtain ⟨w, one⟩ := List.length_eq_one_iff.mp (size.trans (sync.valid.2.2.1.one (by rw [(still_of sync).image]; exact ordinary) s₀ (List.mem_of_getElem? there)))
  rw [one] at inside inside'
  cases List.mem_singleton.mp inside; cases List.mem_singleton.mp inside'
  rw [is] at credit
  unfold image.SwitchLinkControl.credit_in at credit
  cases Completion.same credit

/-- **A call neither adds a table for SACK blocks to a switch nor removes one.** -/
theorem lacks_along {g' : State} {m' : MachineState Rows} (one : Synced r.image r.shape g m) (two : Synced r.image r.shape g' m') (L : Lacks n g) : Lacks n g' := by
  refine ⟨L.1, fun s' here' u' inside port is => ?_⟩
  have same := ((still_of one).switches.trans (still_of two).switches.symm).symm
  have at' := congrArg (·[(home n).val]?) same
  simp only [wires, List.getElem?_map, here', Option.map_some] at at'
  obtain ⟨s, here, eq⟩ := Option.map_eq_some_iff.mp at'.symm
  obtain ⟨u, mem, same⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem (f := fun q : image.SwitchQueueState => (q.egress_link, q.pfc.isSome, tuningOf q)) inside :
    (u'.egress_link, u'.pfc.isSome, tuningOf u') ∈ HostArm.wiresOf s.queues.val)
  have flag := congrArg (·.2.2.sacks) same
  simp only [tuningOf, is] at flag
  split at flag
  · exact L.2 s here u mem _ ‹_›
  · cases flag

/-! ## A start of a transmission -/

section
variable (T : Taken r SWIFT s before b f)
include T

/-- **When a port starts a transmission, no packet has a saved length.** -/
theorem Backed.dry (ready : s.parent.kind = .TxReady) (p : Nat) : saved s.before.packets p = 0#u32 :=
  T.sync.valid.2.2.2.2.2.2.2.2.1.2.ready T.sync.valid.2.2.2.2.1 T.least (congrArg kind ready) p

variable (E : Shipped r t SWIFT) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E member owner

/-- **A packet with SACK blocks does not come back to the LP that sends it.** No route visits an LP twice. -/
theorem Shipped.away (due : s.parent.kind = .TxReady) {c : Raw} (mem : c ∈ s.children) (kind' : c.kind = .RemoteArrival) (bears : Bears s.called c.payload) : c.target ≠ n.id := fun back => by
  obtain ⟨x, here, carries⟩ := bears
  have is := E.node T member owner
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have sent : project r.c.marks c ∈ (commit r.image before b f).pending := by
    rw [committed T.called]; exact (mem_insertEvents_iff ..).mpr (.inl inside)
  have lane : (r.image.packetIdentity c.payload.val).kind.deliveryLane = some .service := by
    rw [E.lane_of T.after (x := x) here]
    cases h : x.descriptor.kind <;> rw [h] at carries <;> first | rfl | cases carries
  obtain ⟨_, now, _, sends⟩ := (E.started T).ready due
  have busy : c.payload.val ∈ f.result.nextState.committedService := by
    apply now.mem_iff.mpr
    rw [← sends]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, decide_eq_true ⟨congrArg kind kind', lane⟩⟩, rfl⟩
  have course := T.after.valid.2.2.2.2.2.1
  have copy : c.payload.val ∈ ((commit r.image before b f).localState f.node).wireCopies := by
    rw [committed T.called]
    have eq : (materializeScalarResult r.image f.node f.parent f.result before).localState f.node = f.result.nextState := by simp [materializeScalarResult]
    rw [eq]; exact List.mem_append_right _ busy
  have after := (course.flying _ sent (.inl (congrArg kind kind'))).2 f.node T.called.member copy
  rw [is, show (project r.c.marks c).target = (descriptor n).id from congrArg UScalar.val back] at after
  exact not_after after

end

end RoundProof
