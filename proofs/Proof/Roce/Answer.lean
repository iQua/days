import Proof.Roce.Reply

/-! A reply charges exactly one fresh payload. A silent packet still
counts as received and produces a complete typed observation. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce

def charged (node : NodeId) (count next sourced next' sourced' : U64)
    (id : Option PayloadId) : Prop :=
  match id with
  | none => next' = next ∧ sourced' = sourced
  | some token => freshPayload node count next sourced token next' sourced'

def ready (send idle pending : Bool) : Bool := send && idle && !pending

def answered (node : NodeId) (count : U64) (key : EventKey) (p : PacketDescriptor)
    (d : RoceDataHeader) (t : RoceReceiverState) (a : qp.Arrival)
    (received next sourced : U64) (idle pending : Bool)
    (id : Option PayloadId) (received' next' sourced' : U64) : Prop :=
  let send := (action a.action).sendsFeedback
  let wake := ready send idle pending
  let report := receiveRecord node key p d t a id
  qp.answer node count key p d t a received next sourced idle pending =
    ok (.Ok (id.map (answerTo t a p.ecn_marked), wake, .Roce (.Receiver report)),
      received', next', sourced', pending || wake) ∧
  received'.val = received.val + 1 ∧ id.isSome = send ∧
  charged node count next sourced next' sourced' id

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift
  core.option.Option.map snapshot_eq sends_feedback_refines

theorem answer_refines (node : NodeId) (count : U64) (key : EventKey) (p : PacketDescriptor)
    (d : RoceDataHeader) (t : RoceReceiverState) (a : qp.Arrival)
    (received next sourced : U64) (idle pending : Bool)
    (kind : p.kind = .RoceData d) (room : received.val < maxU64)
    (capacity : (action a.action).sendsFeedback = true → space node count next sourced) :
    ∃ id received' next' sourced',
      answered node count key p d t a received next sourced idle pending id received' next' sourced' := by
  obtain ⟨ec, he, ce⟩ := data_ce p d kind
  have hc := increment received
  rw [ite_eq_left room] at hc
  obtain ⟨received', hr, vr⟩ := hc
  cases sends : (action a.action).sendsFeedback with
  | false =>
    refine ⟨none, received', next, sourced, ?_⟩
    simp [answered, qp.answer, he, hr, ce, sends, ready, receiveRecord, vr, charged]
  | true =>
    obtain ⟨id, n, s, run, fresh⟩ := allocate_refines node count next sourced (capacity sends)
    refine ⟨some id, received', n, s, ?_⟩
    simp [answered, qp.answer, he, hr, ce, sends, ready, run, receiveRecord, vr, charged, fresh,
      qp.answer.closure.Insts.CoreOpsFunctionFnOnceTuplePayloadIdU64.call_once,
      qp.answer.closure_1.Insts.CoreOpsFunctionFnOnceTuplePayloadIdBool.call_once,
      qp.answer.closure_2.Insts.CoreOpsFunctionFnOnceTuplePayloadIdFeedback.call_once,
      is_nack, answerTo]
    cases idle <;> cases pending <;> simp

theorem answer_overflow (node : NodeId) (count : U64) (key : EventKey) (p : PacketDescriptor)
    (d : RoceDataHeader) (t : RoceReceiverState) (a : qp.Arrival)
    (received next sourced : U64) (idle pending : Bool) (full : maxU64 ≤ received.val) :
    qp.answer node count key p d t a received next sourced idle pending =
      ok (.Err (.CounterOverflow node), received, next, sourced, pending) := by
  have hc := increment received
  rw [ite_eq_right (Nat.not_lt.mpr full)] at hc
  simp [qp.answer, hc]

theorem answer_exhausted (node : NodeId) (count : U64) (key : EventKey) (p : PacketDescriptor)
    (d : RoceDataHeader) (t : RoceReceiverState) (a : qp.Arrival)
    (received next sourced : U64) (idle pending : Bool)
    (kind : p.kind = .RoceData d) (room : received.val < maxU64)
    (sends : (action a.action).sendsFeedback = true) (full : ¬space node count next sourced) :
    ∃ n received' err, qp.answer node count key p d t a received next sourced idle pending =
      ok (.Err err, received', n, sourced, pending) ∧ received'.val = received.val + 1 ∧
      (err = .PayloadSequenceOverflow node ∧ n = next ∨
        err = .CounterOverflow node ∧ n.val = next.val + 1) := by
  obtain ⟨ec, he, ce⟩ := data_ce p d kind
  have hc := increment received
  rw [ite_eq_left room] at hc
  obtain ⟨received', hr, vr⟩ := hc
  have failed := allocate_exhausted node count next sourced full
  split at failed
  · obtain ⟨n, run, vn⟩ := failed
    exact ⟨n, received', .CounterOverflow node, by simp [qp.answer, hr, he, ce, sends, run],
      vr, .inr ⟨rfl, vn⟩⟩
  · exact ⟨next, received', .PayloadSequenceOverflow node,
      by simp [qp.answer, hr, he, ce, sends, failed], vr, .inl ⟨rfl, rfl⟩⟩

end RoceProof
