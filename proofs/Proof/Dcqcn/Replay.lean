import Proof.Dcqcn.Guard
import Mathlib.Tactic.Tauto

/-! The controller log, from a typed row to chronological replay. The RoCE
sender supplies the freeze decision. Every controller for a flow continues
from its own preceding state across interleaved events. -/

namespace DcqcnProof.Trace

open LeanGuard.Shared LeanGuard.Days LeanGuard.Days.DcqcnEventLog
open DcqcnHostSpec (ControllerStep Continuous)

theorem require_then {α : Type} (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String α) (out : α) :
    (LeanGuard.Shared.require line c msg >>= k) = .ok out ↔ c ∧ k () = .ok out := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem require_last (line : Nat) (c : Bool) (msg : String) :
    LeanGuard.Shared.require line c msg = .ok () ↔ c := by
  cases c
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

private theorem pure_ok {α : Type} (x y : α) :
    (pure x : Except String α) = .ok y ↔ x = y := ⟨Except.ok.inj, congrArg Except.ok⟩

private theorem bind_unit {α : Type} (m : Except String Unit)
    (k : Unit → Except String α) (out : α) :
    (m >>= k) = .ok out ↔ m = .ok () ∧ k () = .ok out := by
  cases m with
  | error => exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  | ok x => cases x; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem checked (w : Row) (h : checkRow w = .ok ()) :
    Dcqcn.validConfig w.config ∧ Dcqcn.validState w.config w.before ∧
    Dcqcn.validState w.config w.after ∧ w.key.phase ≤ 2 ∧
    w.boundNs = w.key.timeNs + min w.key.phase 1 ∧
    (w.kind = .feedback → w.key.phase = 0 ∧ w.frozen = false) ∧
    (w.kind = .advance → w.frozen = true ∨
      0 < (expected w).2.increaseFires + (expected w).2.decreaseCuts) ∧
    (w.after, w.counts) = expected w := by
  unfold checkRow at h
  generalize expected w = result at h ⊢
  obtain ⟨out, diag⟩ := result
  cases hk : w.kind <;>
    simp [hk, require_last, bind_unit] at h ⊢ <;> tauto

theorem row_iff (w : Row) : checkRow w = .ok () ↔ ControllerStep w := by
  constructor
  · intro h
    obtain ⟨hc, hb, ha, phase, bound, fb, adv, out⟩ := checked w h
    refine ⟨hc, hb, ha, ?_⟩
    cases k : w.kind with
    | feedback =>
      obtain ⟨hp, hf⟩ := fb k
      exact ⟨hp, by simpa [hp] using bound, hf, by simpa [expected, k] using out⟩
    | advance =>
      have work := adv k
      rw [← out] at work
      exact ⟨phase, bound, work, by simpa [expected, k] using out⟩
  · rintro ⟨hc, hb, ha, step⟩
    cases k : w.kind <;> rw [k] at step
    · obtain ⟨hp, bound, hf, out⟩ := step
      exact checkRow_ok w hc hb ha (by simp [hp]) (by simpa [hp] using bound)
        (Or.inl ⟨k, hp, hf⟩) (by simpa [expected, k] using out.symm)
    · obtain ⟨phase, bound, work, out⟩ := step
      exact checkRow_ok w hc hb ha phase bound (Or.inr ⟨k, work⟩)
        (by simpa [expected, k] using out.symm)

def inOrder (last : Option (DaysExecutor.EventKey × Nat)) (w : Row) : Prop :=
  last.all (fun x => rowKeyLt x (w.key, w.flowId))

def history (p : ReplayState) (w : Row) : Prop :=
  inOrder p.lastKey w ∧ Continuous (p.sources.get? w.flowId) w

def update (p : ReplayState) (w : Row) : ReplayState :=
  { sources := p.sources.insert w.flowId ⟨w.nodeId, w.config, w.after, w.frozen⟩
    lastKey := some (w.key, w.flowId) }

/-- One actual replay step with all of the inter-row checks explicit. -/
theorem step_checked (p : ReplayState) (w : Row) (out : ReplayState) :
    stepRow p w = .ok out ↔
      history p w ∧ checkRow w = .ok () ∧ update p w = out := by
  rw [stepRow]
  unfold history inOrder Continuous update
  cases p.lastKey <;> cases hp : p.sources.get? w.flowId <;>
    simp only [bind_unit, require_last, decide_eq_true_eq, Option.all,
      Bool.not_eq_true', pure_ok, *] <;> tauto

theorem step_iff (p : ReplayState) (w : Row) (out : ReplayState) :
    stepRow p w = .ok out ↔ history p w ∧ ControllerStep w ∧ update p w = out := by
  rw [step_checked, row_iff]

/-- The chronological run contains one controller transition
    per row. Inclusion of previous state makes history sensitive to interleaving. -/
def runRows (p : ReplayState) : List Row → Prop
  | [] => True
  | w :: tail => history p w ∧ ControllerStep w ∧ runRows (update p w) tail

theorem replay_iff (p : ReplayState) (rows : List Row) :
    (∃ next, TraceSpec.replayM traceSpec p rows = .ok next) ↔ runRows p rows := by
  induction rows generalizing p with
  | nil => exact iff_of_true ⟨p, rfl⟩ trivial
  | cons w tail ih =>
    erw [runRows, TraceSpec.replayM.eq_2]
    cases st : traceSpec.step p w with
    | error e =>
      refine iff_of_false ?_ ?_
      · rintro ⟨_, h⟩
        cases h
      · rintro ⟨past, generated, _⟩
        have h := (step_iff p w _).mpr ⟨past, generated, rfl⟩
        change stepRow p w = .error e at st
        rw [st] at h
        cases h
    | ok q =>
      change stepRow p w = .ok q at st
      constructor
      · intro tailOK
        obtain ⟨past, generated, eq⟩ := (step_iff p w q).mp st
        exact ⟨past, generated, eq.symm ▸ (ih q).mp tailOK⟩
      · rintro ⟨past, generated, later⟩
        have result := (step_iff p w _).mpr ⟨past, generated, rfl⟩
        have eq := Except.ok.inj (st.symm.trans result)
        exact eq.symm ▸ (ih _).mpr later

private theorem canonical_iff (rows out : List Row) :
    canonicalizeRows rows = .ok out ↔
      rows ≠ [] ∧ checkOrder rows = .ok () ∧ rows = out := by
  rw [canonicalizeRows, require_then, bind_unit, pure_ok]
  simp

private theorem ordered {p : ReplayState} {rows : List Row} (h : runRows p rows) :
    checkOrder rows = .ok () := by
  induction rows generalizing p with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      rw [runRows] at h
      have next := h.2.2
      rw [runRows] at next
      rw [checkOrder, require_then]
      refine ⟨?_, ih h.2.2⟩
      simpa [inOrder, rowKeyLt, update] using next.1.1

theorem check_rows_iff (rows : List Row) :
    checkRows rows = .ok () ↔ rows ≠ [] ∧ runRows {} rows := by
  constructor
  · intro ok
    unfold checkRows at ok
    cases hc : canonicalizeRows rows with
    | error => rw [hc] at ok; cases ok
    | ok sorted =>
      obtain ⟨hne, _, rfl⟩ := (canonical_iff rows sorted).mp hc
      rw [hc] at ok
      refine ⟨hne, (replay_iff {} rows).mp ?_⟩
      cases hr : traceSpec.replayM traceSpec.init rows with
      | error => simp [hr] at ok
      | ok p => exact ⟨p, hr⟩
  · rintro ⟨hne, run⟩
    obtain ⟨p, hr⟩ := (replay_iff {} rows).mpr run
    have hc := (canonical_iff rows rows).mpr ⟨hne, ordered run, rfl⟩
    change traceSpec.replayM traceSpec.init rows = .ok p at hr
    simp [checkRows, hc, hr]

private theorem coverage_iff (out : CheckOutcome) (plain : Except String Unit)
    (agree : Except.mapError Prod.fst (out.map (fun _ => ())) = plain) :
    (∃ cov, out = .ok cov) ↔ plain = .ok () := by
  rw [← agree]
  cases out <;> simp [Except.map, Except.mapError]

theorem observed_rows_iff (rows : List Row) :
    (∃ cov, checkRowsWithCoverage rows = .ok cov) ↔ rows ≠ [] ∧ runRows {} rows := by
  rw [coverage_iff _ _ (checkRowsWithCoverage_agrees rows), check_rows_iff]

end DcqcnProof.Trace
