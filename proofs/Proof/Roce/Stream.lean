import Proof.Roce.Receiver

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

private theorem add_overflow (x y : U64) (h : maxU64 < x.val + y.val) :
    x + y = fail .integerOverflow := by
  change UScalar.tryMk .U64 (x.val + y.val) = _
  have h' := UScalar.tryMkOpt_eq .U64 (x.val + y.val)
  unfold UScalar.tryMk
  cases he : UScalar.tryMkOpt .U64 (x.val + y.val) with
  | none => rfl
  | some v =>
    rw [he] at h'
    have hv : v.val ≤ maxU64 := U64.le_max _
    exact False.elim (h.not_ge (h'.1 ▸ hv))

/-- The domain of receive_refines excludes exactly the machine arithmetic failures. -/
theorem receive_overflow (s : RoceReceiverState) (psn bytes now : U64) (h : ¬fits s psn bytes) :
    receive s psn bytes now = fail .integerOverflow := by
  have he : psn = s.expected_psn := by
    by_contra ne
    exact h (fun eq => (ne eq).elim)
  by_cases front : s.expected_psn.val + bytes.val ≤ maxU64
  · have count : maxU64 < s.packets_since_ack.val + (1#u64).val := by
      have hc : ¬s.packets_since_ack.val < maxU64 := fun hc => h (fun _ => ⟨front, hc⟩)
      change maxU64 < s.packets_since_ack.val + 1
      omega
    obtain ⟨next, hn, _⟩ := success (U64.add_spec (x := s.expected_psn) (y := bytes)
      (by rw [U64.max_eq]; exact front))
    simp only [receive, he, ite_true, hn, add_overflow _ _ count, bind_ok, bind_fail]
  · simp only [receive, he, ite_true, add_overflow _ _ (Nat.lt_of_not_ge front), bind_fail]

theorem fits_of_valid (s : RoceReceiverState) (psn bytes : U64)
    (hs : validReceiverState (receiverConfig s) (receiverState s))
    (hp : psn.val + bytes.val ≤ s.total_bytes.val) : fits s psn bytes := by
  intro he
  rw [he] at hp
  simp only [validReceiverState, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hp.trans (U64.le_max _), Nat.lt_of_lt_of_le hs.1.2 (U64.le_max _)⟩

theorem on_data_preserves (c : ReceiverConfig) (s : ReceiverState) (now : Nat) (p : DataArrival)
    (hs : validReceiverState c s) (hp : p.psn + p.bytes ≤ c.totalBytes) (ht : now ≤ maxU64) :
    validReceiverState c (onData c s now p).state := by
  simp only [validReceiverState, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
  obtain ⟨⟨front, count⟩, last⟩ := hs
  have moved : s.lastNack.all (fun mark =>
      mark.expectedPsn ≤ s.expectedPsn + p.bytes && mark.timeNs ≤ maxU64) = true := by
    cases h : s.lastNack <;> simp [h] at last ⊢
    exact ⟨last.1.trans (Nat.le_add_right _ _), last.2⟩
  unfold onData
  by_cases order : p.psn = s.expectedPsn
  · rw [order] at hp
    simp only [order, ite_true, Bool.or_eq_true, decide_eq_true_eq]
    split <;> simp [Action.sendsFeedback, hp, moved] <;> omega
  · simp only [order, ite_false]
    by_cases dup : p.psn < s.expectedPsn
    · simp only [dup, ite_true]
      cases c.duplicateAck <;> simp [Action.sendsFeedback, front, last] <;> omega
    · simp only [dup, ite_false]
      cases nackAdmitted c s now <;> simp [Action.sendsFeedback, front, last, ht] <;> omega

structure Arrival where
  now : U64
  psn : U64
  bytes : U64
  ce : Bool

def Arrival.packet (a : Arrival) : DataArrival := ⟨a.psn.val, a.bytes.val, a.ce⟩

/-- Repeat the extracted receive and feedback functions in arrival order. -/
def receiveAll (s : RoceReceiverState) :
    List Arrival → Result (List ReceiverResult × RoceReceiverState)
  | [] => ok ([], s)
  | x :: xs => do
    let (a, t) ← receive s x.psn x.bytes x.now
    let send ← a.sends_feedback
    let (ys, u) ← receiveAll t xs
    ok (response t a send x.ce :: ys, u)

def onDataAll (c : ReceiverConfig) (s : ReceiverState) :
    List Arrival → List ReceiverResult × ReceiverState
  | [] => ([], s)
  | x :: xs =>
    let y := onData c s x.now.val x.packet
    let (ys, u) := onDataAll c y.state xs
    (y :: ys, u)

/-- The outputs, including CE echoes and the state after every arrival, agree
    for arbitrary finite traces. No ordering or uniqueness assumption on PSNs. -/
theorem receive_all_refines (s : RoceReceiverState) (xs : List Arrival)
    (hs : validReceiverState (receiverConfig s) (receiverState s))
    (hp : ∀ x ∈ xs, x.psn.val + x.bytes.val ≤ s.total_bytes.val) :
    ∃ ys t, receiveAll s xs = ok (ys, t) ∧
      (ys, receiverState t) = onDataAll (receiverConfig s) (receiverState s) xs ∧
      t.flow = s.flow ∧ receiverConfig t = receiverConfig s ∧
      validReceiverState (receiverConfig t) (receiverState t) := by
  induction xs generalizing s with
  | nil => exact ⟨[], s, rfl, rfl, rfl, rfl, hs⟩
  | cons x xs ih =>
    have hx := hp x (by simp)
    obtain ⟨a, t, send, hr, ha, flow, cfg, step⟩ := receive_refines s x.psn x.bytes x.now x.ce
      (fits_of_valid s x.psn x.bytes hs hx)
    change response t a send x.ce =
      onData (receiverConfig s) (receiverState s) x.now.val x.packet at step
    have valid : validReceiverState (receiverConfig t) (receiverState t) := by
      have h := on_data_preserves (receiverConfig s) (receiverState s) x.now.val x.packet
        hs hx (U64.le_max _)
      rw [cfg]
      rw [← step] at h
      exact h
    have total : t.total_bytes.val = s.total_bytes.val := congrArg ReceiverConfig.totalBytes cfg
    have tail : ∀ z ∈ xs, z.psn.val + z.bytes.val ≤ t.total_bytes.val := by
      intro z hz
      rw [total]
      exact hp z (List.mem_cons_of_mem _ hz)
    obtain ⟨ys, u, he, eq, uf, uc, uv⟩ := ih t valid tail
    refine ⟨response t a send x.ce :: ys, u, ?_, ?_, uf.trans flow, uc.trans cfg, uv⟩
    · simp [receiveAll, hr, ha, he]
    · rw [cfg] at eq
      simp only [onDataAll, ← step,
        show (response t a send x.ce).state = receiverState t by rfl, ← eq]

end RoceProof
