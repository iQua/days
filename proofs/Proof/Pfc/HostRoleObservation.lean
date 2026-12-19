import Proof.Pfc.Advance

/-! Phase-one rate updates and full observations at a timer or feedback.
A simultaneous signal is visible to the phase-one timer. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.dcqcn RustTime.event RustTime.image RustTime.scalar
open RustTime.roce RustTime.mechanism_trace
open LeanGuard.Days.Dcqcn DcqcnProof

theorem snapshot_refines (full : Bool) (g : FlowGeneratorState) (r : RoceGenerator) :
    ∃ before, pfc.host.snapshot full g r = ok (if full then some before else none) ∧
      Grid.senderView before = Grid.senderState g r := by
  obtain ⟨before, get, view⟩ := Grid.sender_view_refines g r
  exact ⟨before, by cases full <;> simp [pfc.host.snapshot, get], view⟩

/-- The bound saturates at the clock sentinel. A completed pair is
frozen. Rate instants, excluding alpha-only updates, have one full row. -/
def Advanced (parent : Event) (id : FlowId) (full frozen : Bool)
    (old current : DcqcnController) (row : Option DcqcnTransitionRecord) : Prop :=
  let bound := later parent.key.time_ns.val 1
  let applied := if frozen then (state old, {}) else materialize (cfg old.config) (state old) bound
  current.config = old.config ∧ state current = applied.1 ∧
    if full ∧ 0 < applied.2.increaseFires + applied.2.decreaseCuts then
      ∃ (b : U64) (a : DcqcnAdvance), b.val = bound ∧ counts a = applied.2 ∧
        row = some ⟨parent.key, parent.target, id, .Advance, b, a, false, old, current⟩
    else row = none

theorem phase_one_refines (parent : Event) (id : FlowId) (full frozen : Bool)
    (old : DcqcnController)
    (valid : frozen = false → Host.WhenDue old (later parent.key.time_ns.val 1)) :
    ∃ current row, pfc.host.phase_one parent id full frozen old = ok (row, current) ∧
      Advanced parent id full frozen old current row := by
  let bound := core.num.U64.saturating_add parent.key.time_ns 1#u64
  have number : bound.val = later parent.key.time_ns.val 1 := sat_val _ _
  have h := materialize_host old frozen bound (by rw [number]; exact valid)
  simp only [pfc.host.phase_one, lift, bind_ok, Advanced, ← number]
  split at h
  · rename_i skipped
    refine ⟨old, none, by unfold bound at h; simp [h], rfl, ?_⟩
    rcases skipped with frozen | early
    · simp [frozen]
    · have same : materialize (cfg old.config) (state old) bound.val =
          (state old, {}) := by
        unfold due at early
        rw [materialize, dite_eq_left (Or.inl early)]
      simp [same]
  · rename_i applied
    obtain ⟨a, d, run, fixed, result, action, _, _⟩ := h
    have active := Bool.eq_false_iff.mpr (not_or.mp applied).1
    have changed := action
    rw [applied_rate_change_refines, ok.injEq, decide_eq_true_eq] at changed
    let row : DcqcnTransitionRecord :=
      ⟨parent.key, parent.target, id, .Advance, bound, a, false, old, d⟩
    refine ⟨d, if full then some row else none, ?_, fixed, ?_⟩
    · unfold bound at run
      cases full <;> simp [run, action, RustTime.scalar.dcqcn_record, row, bound]
    · simp only [active, Bool.false_eq_true, ↓reduceIte, ← result, changed, and_true, true_and]
      cases full with
      | false => rfl
      | true => exact ⟨bound, a, rfl, rfl, rfl⟩

/-- Controller changes precede sender observations in the physical
trace vector. Other modes do not append either kind of record. -/
def Published (full : Bool) (advance : Option DcqcnTransitionRecord)
    (sender : Option MechanismTransitionRecord) : Prop :=
  let rows := if full then advance.toList.map MechanismTransitionRecord.Dcqcn ++ sender.toList else []
  ∀ records : Host.Records, records.val.length + rows.length ≤ Usize.max →
    ∃ out, pfc.host.publish full advance sender records = ok out ∧ out.val = records.val ++ rows

theorem publish_refines (full : Bool) (advance : Option DcqcnTransitionRecord)
    (sender : Option MechanismTransitionRecord) : Published full advance sender := by
  unfold Published
  intro rows records room
  cases full
  · exact ⟨records, rfl, by simp [rows]⟩
  simp only [pfc.host.publish, ↓reduceIte]
  simp only [rows, ↓reduceIte, List.length_append, List.length_map] at room
  cases advance with
  | none =>
    cases sender with
    | none => exact ⟨records, by simp, by simp [rows]⟩
    | some r =>
      simpa [rows] using Protocols.success
        (alloc.vec.Vec.push_spec records r (by simp at room; omega))
  | some a =>
    obtain ⟨mid, push, value⟩ := Protocols.success
      (alloc.vec.Vec.push_spec records (.Dcqcn a) (by simp at room; omega))
    simp only [push, bind_ok]
    cases sender with
    | none => exact ⟨mid, rfl, by simp [rows, value]⟩
    | some r =>
      obtain ⟨out, append, done⟩ := Protocols.success
        (alloc.vec.Vec.push_spec mid r (by simp [value]; simp at room; omega))
      exact ⟨out, append, by simp [rows, done, value]⟩

end PfcControl.HostRole
