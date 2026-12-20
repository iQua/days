import Proof.Pfc.GridStatus
import Proof.Words
import Proof.Roce.Spec

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

def receiverConfig (s : RoceReceiverState) : ReceiverConfig where
  totalBytes := s.total_bytes.val
  ackEveryPackets := s.ack_every_packets.val
  nackIntervalNs := s.nack_interval_ns.val
  duplicateAck := s.duplicate_ack
  ackSizeBytes := s.ack_size_bytes.val

def receiverState (s : RoceReceiverState) : ReceiverState where
  expectedPsn := s.expected_psn.val
  packetsSinceAck := s.packets_since_ack.val
  lastNack := s.last_nack.map fun m => ⟨m.expected_psn.val, m.time_ns.val⟩

def action : RoceReceiverAction → Action
  | .Ack => .ack
  | .DuplicateAck => .duplicateAck
  | .Nack => .nack
  | .NackSuppressed => .nackSuppressed
  | .None => .none

/-- Project the typed receiver outputs and echoed CE. -/
def response (t : RoceReceiverState) (a : RoceReceiverAction) (send ce : Bool) : ReceiverResult where
  state := receiverState t
  action := action a
  feedbackAcknowledgment := if send then some t.expected_psn.val else none
  feedbackCeEcho := if send then some ce else none

/-- Only in-order packets execute the two checked additions. -/
def fits (s : RoceReceiverState) (psn bytes : U64) : Prop :=
  psn = s.expected_psn →
    s.expected_psn.val + bytes.val ≤ maxU64 ∧ s.packets_since_ack.val < maxU64

theorem sends_feedback_refines (a : RoceReceiverAction) :
    a.sends_feedback = ok (action a).sendsFeedback := by
  cases a <;> rfl

/-- A natural deadline beyond the word limit cannot be reached by a machine timestamp. -/
theorem opened (last interval now : U64) :
    (U64.checked_add last interval).any (fun earliest => decide (now ≥ earliest)) =
      decide (last.val + interval.val ≤ now.val) := by
  have h := UScalar.tryMkOpt_eq .U64 (last.val + interval.val)
  have he : U64.checked_add last interval = UScalar.tryMkOpt .U64 (last.val + interval.val) :=
    PfcControl.Grid.checked_word _
  rw [he]
  cases e : UScalar.tryMkOpt .U64 (last.val + interval.val) with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    have hn : ¬ last.val + interval.val ≤ now.val := by have := U64.le_max now; omega
    simp [hn]
  | some w =>
    rw [e] at h
    simp only [Option.any_some, ge_iff_le, UScalar.le_equiv, h.1]

theorem nack_admitted_refines (s : RoceReceiverState) (now : U64) :
    core.option.Option.is_none_or
      receive.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkBool
      s.last_nack (s.expected_psn, s.nack_interval_ns, now) =
    ok (nackAdmitted (receiverConfig s) (receiverState s) now.val) := by
  simp only [nackAdmitted, receiverState, receiverConfig, core.option.Option.is_none_or]
  cases s.last_nack with
  | none => rfl
  | some m =>
    simp only [Option.map_some,
      receive.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkBool.call_once,
      lift, bind_ok]
    by_cases h : m.expected_psn.val = s.expected_psn.val
    · have hm := (UScalar.eq_equiv _ _).mpr h
      simp [hm]
      have ho := opened m.time_ns s.nack_interval_ns now
      cases e : U64.checked_add m.time_ns s.nack_interval_ns <;> rw [e] at ho
      all_goals exact congrArg ok ho
    · simp [h]

theorem receive_refines (s : RoceReceiverState) (psn bytes now : U64) (ce : Bool)
    (h : fits s psn bytes) :
    ∃ a t send, receive s psn bytes now = ok (a, t) ∧ a.sends_feedback = ok send ∧
      t.flow = s.flow ∧ receiverConfig t = receiverConfig s ∧
      response t a send ce = onData (receiverConfig s) (receiverState s) now.val
        ⟨psn.val, bytes.val, ce⟩ := by
  unfold receive onData
  by_cases e : psn = s.expected_psn
  · obtain ⟨he, hc⟩ := h e
    obtain ⟨next, hn, hn'⟩ := success (U64.add_spec (x := s.expected_psn) (y := bytes)
      (by rw [U64.max_eq]; exact he))
    obtain ⟨count, hk, hk'⟩ := success (U64.add_spec (x := s.packets_since_ack) (y := 1#u64)
      (by rw [U64.max_eq]; exact hc))
    change count.val = s.packets_since_ack.val + 1 at hk'
    simp only [e, receiverState, receiverConfig, ite_true, hn, hk, bind_ok, UScalar.eq_equiv,
      ge_iff_le, UScalar.le_equiv, hn', hk', Bool.or_eq_true, decide_eq_true_eq]
    by_cases ack : s.ack_every_packets.val ≤ s.packets_since_ack.val + 1
    · simp only [ack, true_or, ite_true, bind_ok, Action.sendsFeedback]
      refine ⟨.Ack, { s with expected_psn := next, packets_since_ack := 0#u64 }, true,
        by simp [RoceReceiverAction.sends_feedback], rfl, rfl, rfl, ?_⟩
      simp [response, receiverState, action, hn']
    · by_cases last : s.expected_psn.val + bytes.val = s.total_bytes.val
      · simp only [ack, last, eq_self, false_or, ite_true, ite_false, bind_ok, Action.sendsFeedback]
        refine ⟨.Ack, { s with expected_psn := next, packets_since_ack := 0#u64 }, true,
          by simp [RoceReceiverAction.sends_feedback], rfl, rfl, rfl, ?_⟩
        simp [response, receiverState, action, hn', last]
      · simp only [ack, last, false_or, ite_false, bind_ok, Action.sendsFeedback]
        refine ⟨.None, { s with expected_psn := next, packets_since_ack := count }, false,
          by simp [RoceReceiverAction.sends_feedback], rfl, rfl, rfl, ?_⟩
        simp [response, receiverState, action, hn', hk']
  · have ne := mt (UScalar.eq_equiv psn s.expected_psn).mpr e
    have e' : psn.val ≠ (receiverState s).expectedPsn := ne
    simp only [ite_eq_right e, e', UScalar.lt_equiv, nack_admitted_refines, bind_ok]
    by_cases lt : psn.val < s.expected_psn.val
    · have lt' : psn.val < (receiverState s).expectedPsn := lt
      have hd : (receiverConfig s).duplicateAck = s.duplicate_ack := rfl
      simp only [lt', lt, hd, ite_true]
      cases he : s.duplicate_ack
      · refine ⟨.None, s, false, ?_, rfl, rfl, rfl, rfl⟩
        simp [RoceReceiverAction.sends_feedback]
        rw [← he]
      · exact ⟨.DuplicateAck, { s with packets_since_ack := 0#u64 }, true,
          by simp [RoceReceiverAction.sends_feedback, he], rfl, rfl, rfl, rfl⟩
    · have lt' : ¬ psn.val < (receiverState s).expectedPsn := lt
      simp only [lt', lt, ite_false]
      cases ha : nackAdmitted (receiverConfig s) (receiverState s) now.val
      · exact ⟨.NackSuppressed, s, false,
          by simp [RoceReceiverAction.sends_feedback], rfl, rfl, rfl, rfl⟩
      · exact ⟨.Nack,
          { s with packets_since_ack := 0#u64, last_nack := some ⟨s.expected_psn, now⟩ }, true,
          by simp [RoceReceiverAction.sends_feedback], rfl, rfl, rfl, rfl⟩

/-- The two optional view columns describe the same optional NACK mark. -/
theorem receiver_view_refines (s : RoceReceiverState) :
    ∃ v, RoceReceiverView.of s = ok v ∧
      v.expected_psn.val = (receiverState s).expectedPsn ∧
      v.packets_since_ack.val = (receiverState s).packetsSinceAck ∧
      v.last_nack_psn.map UScalar.val = (receiverState s).lastNack.map NackMark.expectedPsn ∧
      v.last_nack_time_ns.map UScalar.val = (receiverState s).lastNack.map NackMark.timeNs := by
  unfold RoceReceiverView.of receiverState
  cases s.last_nack <;> simp [core.option.Option.map,
    RoceReceiverView.of.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once,
    RoceReceiverView.of.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once]

end RoceProof
