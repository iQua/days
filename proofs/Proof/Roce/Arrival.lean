import Proof.Roce.Allocate
import Proof.Roce.ReceiverRow

/-! Host reception. The byte count delivered to a dependent stage is
the increase of the contiguous prefix. Duplicate and gap packets add zero. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce

def snapshot (s : RoceReceiverState) : RoceReceiverView :=
  ⟨s.expected_psn, s.packets_since_ack,
    s.last_nack.map (·.expected_psn), s.last_nack.map (·.time_ns)⟩

theorem snapshot_eq (s : RoceReceiverState) : RoceReceiverView.of s = ok (snapshot s) := by
  unfold RoceReceiverView.of snapshot
  cases s.last_nack <;> simp [core.option.Option.map,
    RoceReceiverView.of.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once,
    RoceReceiverView.of.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once]

def incoming (p : PacketDescriptor) (d : RoceDataHeader) : DataArrival :=
  ⟨d.psn.val, p.size_bytes.val, p.ecn_marked⟩

def delivery (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader)
    (now : U64) : ReceiverResult :=
  onData (receiverConfig s) (receiverState s) now.val (incoming p d)

def progress (s : ReceiverState) (p : DataArrival) : Nat :=
  if p.psn = s.expectedPsn then p.bytes else 0

theorem receiver_progress (c : ReceiverConfig) (s : ReceiverState) (p : DataArrival) (now : Nat) :
    (onData c s now p).state.expectedPsn = s.expectedPsn + progress s p := by
  simp only [onData, progress]
  split_ifs <;> rfl

private theorem in_bounds (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader) :
    core.option.Option.is_none_or qp.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      (U64.checked_add d.psn p.size_bytes) s.total_bytes =
        ok (decide (s.total_bytes.val < d.psn.val + p.size_bytes.val)) := by
  have h := check_add d.psn p.size_bytes
  split at h
  · obtain ⟨x, hx, vx⟩ := h
    simp [hx, core.option.Option.is_none_or,
      qp.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once, UScalar.lt_equiv, vx]
  · have top : s.total_bytes.val ≤ maxU64 := U64.le_max _
    have over : s.total_bytes.val < d.psn.val + p.size_bytes.val := by omega
    simp [h, core.option.Option.is_none_or, over]

theorem arrival_refused (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader)
    (now : U64) (over : s.total_bytes.val < d.psn.val + p.size_bytes.val) :
    qp.arrive s p d now = ok (.Err (.InconsistentRocePacket p.flow p.id), s) := by
  simp [qp.arrive, lift, in_bounds s p d, over]

/-- What the receiver does with a segment that it accepts. The result is the one of the specification. -/
structure Accepted (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader)
    (now : U64) (a : qp.Arrival) (t : RoceReceiverState) : Prop where
  before : a.before = snapshot s
  flow : t.flow = s.flow
  config : receiverConfig t = receiverConfig s
  delta : a.advance.val = progress (receiverState s) (incoming p d)
  result : response t a.action (action a.action).sendsFeedback p.ecn_marked = delivery s p d now

structure Arrived (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader)
    (now : U64) (a : qp.Arrival) (t : RoceReceiverState) : Prop extends Accepted s p d now a t where
  valid : validReceiverState (receiverConfig t) (receiverState t) = true

private theorem arrival_runs (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader) (now : U64)
    (fit : fits s d.psn p.size_bytes) (range : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val) :
    ∃ a t, qp.arrive s p d now = ok (.Ok a, t) ∧ Accepted s p d now a t := by
  obtain ⟨act, t, send, run, output, flow, config, eq⟩ := receive_refines s d.psn p.size_bytes now p.ecn_marked fit
  rw [sends_feedback_refines, Result.ok.injEq] at output
  subst send
  change response t act _ _ = delivery s p d now at eq
  have front := congrArg ReceiverState.expectedPsn (congrArg ReceiverResult.state eq)
  unfold delivery at front
  rw [receiver_progress] at front
  change t.expected_psn.val = s.expected_psn.val + progress (receiverState s) (incoming p d) at front
  obtain ⟨delta, he, ve, _⟩ := success (U64.sub_spec
    (x := t.expected_psn) (y := s.expected_psn) (by omega))
  refine ⟨⟨snapshot s, act, delta⟩, t, ?_, rfl, flow, config, ?_, eq⟩
  · simp [qp.arrive, lift, in_bounds s p d, Nat.not_lt.mpr range, snapshot_eq, run, snapshot, he]
  · change delta.val = _
    omega

/-- **Each segment that the receiver accepts is a step of the specification**, in any state. -/
theorem arrival_accepted {s t : RoceReceiverState} {p : PacketDescriptor} {d : RoceDataHeader} {now : U64} {a : qp.Arrival}
    (run : qp.arrive s p d now = ok (.Ok a, t)) : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val ∧ Accepted s p d now a t := by
  have range : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val := by
    by_contra over
    rw [arrival_refused s p d now (Nat.not_le.mp over)] at run
    simp at run
  have fit : fits s d.psn p.size_bytes := by
    by_contra full
    simp [qp.arrive, lift, in_bounds s p d, Nat.not_lt.mpr range, snapshot_eq, receive_overflow s _ _ now full] at run
  obtain ⟨_, _, run', spec⟩ := arrival_runs s p d now fit range
  have same := run.symm.trans run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨range, spec⟩

/-- A segment keeps a valid receiver valid. -/
theorem Accepted.valid {s t : RoceReceiverState} {p : PacketDescriptor} {d : RoceDataHeader} {now : U64} {a : qp.Arrival}
    (h : Accepted s p d now a t) (range : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val)
    (valid : validReceiverState (receiverConfig s) (receiverState s) = true) :
    validReceiverState (receiverConfig t) (receiverState t) = true := by
  have state : receiverState t = (delivery s p d now).state := congrArg ReceiverResult.state h.result
  rw [h.config, state]
  exact on_data_preserves _ _ _ _ valid range (U64.le_max now)

theorem arrival_refines (s : RoceReceiverState) (p : PacketDescriptor) (d : RoceDataHeader)
    (now : U64) (valid : validReceiverState (receiverConfig s) (receiverState s))
    (range : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val) :
    ∃ a t, qp.arrive s p d now = ok (.Ok a, t) ∧ Arrived s p d now a t := by
  obtain ⟨a, t, run, spec⟩ := arrival_runs s p d now (fits_of_valid s _ _ valid range) range
  exact ⟨a, t, run, spec, spec.valid range valid⟩

end RoceProof
