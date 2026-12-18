import Proof.QueuePfc.Threshold

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.mechanism_trace RustQueuePfc.event
open LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics.Pfc

def key (k : EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

/-- The record type is extracted. This field assembly mirrors both
    inline PFC records at scalar.rs:3261–3279 and 6401–6419. -/
def record (k : EventKey) (node queue link : U64) (i : U8) (s : Cell)
    (a : PfcOccupancyAction) (bytes depth : U64) (asserted : Bool)
    (emitted : Option PfcControlAction) : PfcThresholdTransitionRecord :=
  ⟨k, node, queue, link, i, s.xon, s.xoff, s.capacity, bytes, a, s.depth, s.asserted,
    depth, asserted, emitted⟩

/-- Typed projection for PfcLog.checkRow. CSV framing lies outside it. -/
def thresholdRow (r : PfcThresholdTransitionRecord) (line : Nat) : PfcLog.Row :=
  ⟨key r.key, r.node.val, r.queue_id.val, .threshold, r.controlled_link.val, none,
    r.priority.val, some r.xon_bytes.val, some r.xoff_bytes.val, some r.buffer_capacity_bytes.val,
    some r.amount_bytes.val, some (occupancy r.action), some r.before_occupancy_bytes.val,
    some r.before_asserted, some r.after_occupancy_bytes.val, some r.after_asserted,
    r.emitted.map action, [], [], line⟩

def domain (k : EventKey) (i : U8) (s : Cell) (a : PfcOccupancyAction) (bytes : U64) : Prop :=
  i.val < 8 ∧ s.xon.val < s.xoff.val ∧ s.xoff.val ≤ s.capacity.val ∧
  0 < bytes.val ∧ s.depth.val ≤ s.capacity.val ∧ consistent s ∧
  (match a with | .Admit => True | .Drain => bytes.val ≤ s.depth.val) ∧
  depthAfter s a bytes ≤ s.capacity.val ∧
  k.phase.val = (if occupancy a = .admit then 0 else 2)

theorem require_ok (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> simp [LeanGuard.Shared.require, Pure.pure, Except.pure, throw]

theorem require_then {α : Type} (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (y : α) :
    (LeanGuard.Shared.require line b msg >>= f) = .ok y ↔ b = true ∧ f () = .ok y := by
  cases b <;>
    simp [LeanGuard.Shared.require, Bind.bind, Except.bind, Pure.pure, Except.pure, throw]

/-- Both directions of the checker on any proposed threshold output. -/
theorem check_threshold_iff (k : EventKey) (node queue link : U64) (i : U8) (s : Cell)
    (a : PfcOccupancyAction) (bytes depth : U64) (asserted : Bool)
    (emitted : Option PfcControlAction) (line : Nat) :
    PfcLog.checkRow
      (thresholdRow (record k node queue link i s a bytes depth asserted emitted) line) = .ok () ↔
    domain k i s a bytes ∧ depth.val = depthAfter s a bytes ∧
      let expected := occupancyTransition (state s) (depthAfter s a bytes)
      asserted = expected.1.asserted ∧ emitted.map action = expected.2 := by
  cases a <;> cases h : s.asserted <;>
    simp [PfcLog.checkRow, PfcLog.checkThreshold, PfcLog.requireSome, thresholdRow, record,
      key, occupancy, state, require_then, require_ok, domain, depthAfter, consistent, h] <;> tauto

def snapshot (k : EventKey) (node queue link : U64) (i : U8) (s : Cell)
    (a : PfcOccupancyAction) (bytes d : U64) : PfcThresholdTransitionRecord :=
  record k node queue link i s a bytes d (edge s a d).1 (edge s a d).2

theorem domain_safe (k : EventKey) (i : U8) (s : Cell) (a : PfcOccupancyAction)
    (bytes : U64) (valid : domain k i s a bytes) :
    s.xoff ≠ 0#u64 ∧ ∃ d, checked s a bytes = some d ∧ consistent (post s a d) := by
  obtain ⟨_, order, _, _, _, before, safe, bound, _⟩ := valid
  refine ⟨by rw [Ne, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]; omega, ?_⟩
  have fitsStep : fits s a bytes := by
    have cap : s.capacity.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max s.capacity
    cases a <;> simp [depthAfter, fits] at safe bound ⊢ <;> omega
  have spec := checked_refines s a bytes
  cases run : checked s a bytes with
  | none => rw [run] at spec; exact False.elim (spec fitsStep)
  | some d => exact ⟨d, rfl, consistent_preserved s a bytes d order before run⟩

/-- On precisely the checker domain, the inline arithmetic produces an
    enabled row accepted by LeanGuard. -/
theorem threshold_trace_iff (k : EventKey) (node queue link : U64) (i : U8)
    (s : Cell) (a : PfcOccupancyAction) (bytes : U64) (line : Nat) :
    (∃ d, checked s a bytes = some d ∧ s.xoff ≠ 0#u64 ∧
      PfcLog.checkRow (thresholdRow (snapshot k node queue link i s a bytes d) line) = .ok ()) ↔
    domain k i s a bytes := by
  constructor
  · rintro ⟨d, _, _, check⟩
    exact ((check_threshold_iff k node queue link i s a bytes d _ _ line).mp check).1
  · intro valid
    obtain ⟨enabled, d, run, _⟩ := domain_safe k i s a bytes valid
    refine ⟨d, run, enabled, ?_⟩
    rw [snapshot, check_threshold_iff]
    refine ⟨valid, ?_⟩
    obtain ⟨_, _, _, _, _, before, _⟩ := valid
    obtain ⟨value, step⟩ := threshold_refines s a bytes d before run
    refine ⟨value, ?_⟩
    rw [← value, ← step]
    exact ⟨rfl, rfl⟩

end QueuePfcProof
