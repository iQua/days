import Proof.Pfc.InFlightRefinement
import Proof.Pfc.ThresholdLink

namespace PfcControl.InFlight

open Aeneas Aeneas.Std Result
open RustTime.image RustTime.event
open EventProof (key)

/-- Imported commands precede the next control descriptor emitted by
the switch. The validator and the transmitter use the same lane delay.
For the first trigger, use `arrival_possible` or `drain_possible`. -/
theorem checked_before_transmission
    {first last delay down up : U64} {i : PfcIngressState} {p : Usize}
    {bound : p.val < 8} {controlled reverse : LinkDescriptor} {xs : List (U64 × U64)}
    {port : Threshold.Lane} {request : Threshold.Request}
    {inventory : Threshold.Inventory} {prior : EventKey} {child : Event}
    {header : PfcHeader} {controller count now cursor : Nat}
    (rate : 0 < controlled.rate_bps.val)
    (checked : checkClass first last delay i p bound controlled down up xs = ok true)
    (trigger : possible
      (laneView first last delay (Threshold.monitor i p bound).asserted controlled down up)
      (Threshold.monitor i p bound) (wireView xs) now)
    (route : TimeProof.link reverse = port.reverse)
    (timing : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (sent : Threshold.Transmission inventory child header
      (Threshold.deliver request port controller count now cursor))
    (included : prior.time_ns.val ≤ last.val)
    (phase : prior.phase.val = DaysExecutor.eventPhase .remoteArrival)
    (owner : prior.origin_node.val = controller)
    (fresh : prior.origin_seq.val < cursor) :
    key prior < key child.key ∧
      core.cmp.PartialOrd.lt.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey
        prior child.key = ok true := by
  have delayValue : delay.val = DaysExecutor.linkDelayNs port.reverse 64 := by
    have h := TimeProof.delay_ns_refines reverse 64#u64
    simp only [TimeProof.Refines, timing, show (64#u64).val = 64 from rfl] at h
    split_ifs at h <;> simp at h
    exact route ▸ h
  have delivered : key child.key =
      (Threshold.deliver request port controller count now cursor).frame.event.key :=
    congrArg DaysExecutor.Event.key sent.frame.event
  have ordered := (checkClass_iff first last delay i p bound controlled down up xs rate).mp checked
  rw [EventProof.lt_refines, delivered]
  have edge := imported_lt_delivery
    (prior := key prior)
    (next := (Threshold.deliver request port controller count now cursor).frame.event.key)
    ((accepts_iff_ordered _ _ _).mpr ordered) trigger included
    (congrArg (now + ·) delayValue.symm) phase owner fresh
  exact ⟨edge, congrArg ok (decide_eq_true edge)⟩

end PfcControl.InFlight
