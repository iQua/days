import Proof.Pfc.ForecastOrder
import Proof.Pfc.ForecastResources
import Proof.Pfc.InFlightLink

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.pfc.reserve
open EventProof (key)

/-- The ordinary per-origin maximum table, over *all* pending events. -/
def sequences (events : List Event) (owner : NodeId) : List Nat :=
  (events.filter fun e => e.key.origin_node == owner).map fun e => e.key.origin_seq.val

theorem advanced {node : NodeDescriptor} {nodes next controls : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    {events : List Event} {e : Event}
    (run : origin node nodes next maximum owned (transmissions, emissions) controls =
      ok (.Ok ()))
    (read : maximum.map UScalar.val = (sequences events node.id).max?)
    (pending : e ∈ events) (owner : e.key.origin_node = node.id) :
    e.key.origin_seq.val < next.val := by
  have member : e.key.origin_seq.val ∈ sequences events node.id :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨pending, by simp [owner]⟩, rfl⟩
  cases maximum with
  | none =>
    have empty := List.max?_eq_none_iff.mp read.symm
    simp [empty] at member
  | some n =>
    have bounded := (List.max?_eq_some_iff.mp read.symm).2 _ member
    exact lt_of_le_of_lt bounded ((origin_valid run).1 n rfl)

/-- Complete the order argument for a successful transmission at any
subsequent origin slot. The delay and Ordered premises are precisely the
ones furnished by future_order. A time tie uses the checked cursor and
canonical phase, with no assumption of a fresh sequence. -/
theorem imported_before {node : NodeDescriptor} {nodes next controls : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    {events : List Event} {e : Event}
    (run : origin node nodes next maximum owned (transmissions, emissions) controls =
      ok (.Ok ()))
    (read : maximum.map UScalar.val = (sequences events node.id).max?)
    (pending : e ∈ events) (owner : e.key.origin_node = node.id)
    (remote : e.kind = .RemoteArrival) (canonical : event_phase e.kind = ok e.key.phase)
    {first delay : U64} {controlled reverse : LinkDescriptor}
    {q : LeanGuard.Days.LinkReplay.Monitor} {rows : List Pending} {link priority now : Nat}
    (timing : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (order : InFlight.Ordered
      (cutLane first e.key.time_ns delay e.key.origin_node controlled q.asserted rows)
      q (wire e.key.origin_node.val link priority rows))
    (trigger : InFlight.possible
      (cutLane first e.key.time_ns delay e.key.origin_node controlled q.asserted rows)
      q (wire e.key.origin_node.val link priority rows) now)
    {port : Threshold.Lane} {request : Threshold.Request} {inventory : Threshold.Inventory}
    {child : Event} {header : PfcHeader} {i : Nat}
    (route : TimeProof.link reverse = port.reverse)
    (sent : Threshold.Transmission inventory child header
      (Threshold.deliver request port node.id.val nodes.val now (next.val + i))) :
    key e.key < key child.key ∧
      core.cmp.PartialOrd.lt.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey
        e.key child.key = ok true := by
  have fresh := advanced run read pending owner
  have phase : e.key.phase.val = DaysExecutor.eventPhase .remoteArrival := by
    obtain ⟨value, actual, law⟩ := EventProof.event_phase_refines e.kind
    rw [canonical, ok.injEq] at actual
    rw [actual, law, remote]
    rfl
  have delayValue : delay.val = DaysExecutor.linkDelayNs port.reverse 64 := by
    have h := TimeProof.delay_ns_refines reverse 64#u64
    simp only [TimeProof.Refines, timing, show (64#u64).val = 64 from rfl] at h
    split_ifs at h <;> simp at h
    exact route ▸ h
  have delivered : key child.key =
      (Threshold.deliver request port node.id.val nodes.val now (next.val + i)).frame.event.key :=
    congrArg DaysExecutor.Event.key sent.frame.event
  rw [EventProof.lt_refines, delivered]
  have edge := InFlight.imported_lt_delivery (prior := key e.key)
    (next := (Threshold.deliver request port node.id.val nodes.val now (next.val + i)).frame.event.key)
    ((InFlight.accepts_iff_ordered _ _ _).mpr order) trigger (Nat.le_refl _)
    (congrArg (now + ·) delayValue.symm) phase (congrArg UScalar.val owner)
    (lt_of_lt_of_le fresh (Nat.le_add_right _ i))
  exact ⟨edge, congrArg ok (decide_eq_true edge)⟩

end PfcControl.Validated.Forecast
