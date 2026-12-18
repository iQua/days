import Proof.QueuePfc.History

namespace QueuePfcProof

open RustQueuePfc.mechanism_trace
open LeanGuard.Days.MechanismEventLog
open PfcLog (ReplayState Row)
open private Array.qsort.sort Array.qpartition.loop from Init.Data.Array.QSort.Basic

private theorem sorted_pair {α : Type} (x y : α) (lt : α → α → Bool)
    (xx : lt x x = false) (xy : lt x y = true) (yx : lt y x = false) :
    #[x,y].qsort lt = #[x,y] := by
  simp [Array.qsort, Array.qsort.sort, Array.qpartition, Array.qpartition.loop, xx, xy, yx]

private theorem canonical_pair (x y : Row) (later : x.key < y.key) :
    PfcLog.canonicalize [x,y] = .ok [x,y] := by
  have backwards : ¬ y.key < x.key :=
    fun h => x.key.lt_irrefl (DaysExecutor.EventKey.lt_trans later h)
  have sorted : [x,y].toArray.qsort (fun a b => decide (a.key < b.key)) = #[x,y] :=
    sorted_pair x y _ (decide_eq_false x.key.lt_irrefl)
      (decide_eq_true later) (decide_eq_false backwards)
  simp only [PfcLog.canonicalize, sorted, PfcLog.canonicalize.check,
    LeanGuard.Shared.require, decide_eq_true later, ite_true]
  rfl

private theorem complete_pair_iff (x y : Row) (later : x.key < y.key) :
    PfcLog.checkComplete [x,y] = .ok () ↔
      ∃ mid final, PfcLog.stepRow {} x = .ok mid ∧ PfcLog.stepRow mid y = .ok final ∧
        PfcLog.checkPending final = .ok () := by
  simp only [PfcLog.checkComplete, PfcLog.checkRows, PfcLog.checkRowsWithCoverage,
    canonical_pair x y later, PfcLog.replayCanonicalRowsWithCoverage,
    LeanGuard.Shared.TraceSpec.replayWithObserverM, PfcLog.traceSpec, ite_true]
  cases PfcLog.stepRow {} x with
  | error _ => simp
  | ok mid =>
    cases right : PfcLog.stepRow mid y with
    | error _ => simp [right]
    | ok final =>
      cases done : PfcLog.checkPending final <;> simp [right, done, Pure.pure, Except.pure]

theorem pending_iff (st : ReplayState) :
    PfcLog.checkPending st = .ok () ↔ ∀ id, st.pending.getD id 0 = 0 := by
  have all_zero : PfcLog.checkPending st = .ok () ↔
      st.pending.toList.all (·.2 == 0) = true := by
    cases all : st.pending.toList.all (·.2 == 0) <;>
      simp [PfcLog.checkPending, all, Pure.pure, Except.pure, throw]
  rw [all_zero, List.all_eq_true]
  constructor
  · intro checked id
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases found : st.pending[id]? with
    | none => rfl
    | some n => exact beq_iff_eq.mp (checked (id,n)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found))
  · intro checked item mem
    obtain ⟨id, n⟩ := item
    have h := checked id
    rw [Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem] at h
    exact beq_iff_eq.mpr h

/-- Outstanding controls are keyed by the origin, controlled link,
    priority and direction. The key omits the destination queue. -/
theorem pending_pair_iff (t : PfcThresholdTransitionRecord) (r : PfcControlTransitionRecord) :
    PfcLog.checkPending (received (sent {} t) r) = .ok () ↔
      ∀ c, t.emitted = some c → receiveId r = sendId t c := by
  rw [pending_iff]
  cases emitted : t.emitted with
  | none => simp [received, sent, emitted]
  | some c =>
    by_cases same : receiveId r = sendId t c
    · simp [received, sent, emitted, same, Std.HashMap.getD_insert]
    · have ne : sendId t c ≠ receiveId r := Ne.symm same
      simp [received, sent, emitted, same, ne, Std.HashMap.getD_insert]

/-- The real complete checker, including sorting, replay and final pending
    check, on a threshold row followed in key order by a control row.
    With no emission the checker allows an independently valid control. -/
theorem checked_pair_iff (t : PfcThresholdTransitionRecord) (r : PfcControlTransitionRecord)
    (left right : Nat) (later : key t.key < key r.key) :
    PfcLog.checkComplete [thresholdRow t left, controlRow r right] = .ok () ↔
      PfcLog.checkRow (thresholdRow t left) = .ok () ∧
      PfcLog.checkRow (controlRow r right) = .ok () ∧
      ∀ c, t.emitted = some c → receiveId r = sendId t c := by
  rw [complete_pair_iff _ _ later]
  constructor
  · rintro ⟨mid, final, send, get, done⟩
    obtain ⟨_, _, checked, rfl⟩ := (threshold_step_iff _ _ _ _).mp send
    obtain ⟨_, _, valid, rfl⟩ := (control_step_iff _ _ _ _).mp get
    exact ⟨checked, valid, (pending_pair_iff t r).mp done⟩
  · rintro ⟨checked, valid, matched⟩
    refine ⟨_, _, (threshold_step_iff {} (sent {} t) t left).mpr ⟨?_, ?_, checked, rfl⟩,
      (control_step_iff _ _ r right).mpr ⟨?_, ?_, valid, rfl⟩, (pending_pair_iff t r).mpr matched⟩
    · simp [newer]
    · simp [monitorContinuous]
    · simpa [newer, sent] using later
    · simp [queueContinuous, sent]

end QueuePfcProof
