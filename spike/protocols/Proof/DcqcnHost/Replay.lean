import Proof.DcqcnHost.Decode
import Batteries.Tactic.OpenPrivate

open private DcqcnHostProof.require_last from Proof.DcqcnHost.Record

namespace DcqcnHostProof

open LeanGuard.Shared LeanGuard.Days LeanGuard.Days.DcqcnEventLog

def inOrder (last : Option (DaysExecutor.EventKey × Nat)) (w : Row) : Prop :=
  last.all (fun x => rowKeyLt x (w.key, w.flowId))

def continuous (previous : Option SourceState) (w : Row) : Prop :=
  match previous with
  | none => w.before = Dcqcn.pristine w.config
  | some s =>
    s.node = w.nodeId ∧ s.frozen = false ∧ s.config = w.config ∧ s.after = w.before

def grid (previous : Option SourceState) (w : Row) : Prop :=
  match previous.bind (·.lastTick) with
  | none => True
  | some t =>
    let gap := w.key.timeNs - t
    w.kind = .tick → gap > 0 ∧ (previous.bind (·.interval)).all (· == gap)

def history (p : ReplayState) (w : Row) : Prop :=
  inOrder p.lastKey w ∧ continuous (p.sources.get? w.flowId) w ∧
    grid (p.sources.get? w.flowId) w

def nextSource (previous : Option SourceState) (w : Row) : SourceState :=
  let tick := previous.bind (·.lastTick)
  let interval := previous.bind (·.interval)
  let nextTick := if w.kind = .tick then some w.key.timeNs else tick
  let nextInterval := if w.kind = .tick then
    match tick with
    | some t => some (w.key.timeNs - t)
    | none => interval
    else interval
  ⟨w.nodeId, w.config, w.after, w.frozen, nextTick, nextInterval⟩

def update (p : ReplayState) (w : Row) : ReplayState :=
  { sources := p.sources.insert w.flowId (nextSource (p.sources.get? w.flowId) w)
    lastKey := some (w.key, w.flowId) }

private theorem pure_ok {α : Type} (x y : α) :
    (pure x : Except String α) = .ok y ↔ x = y := ⟨Except.ok.inj, congrArg Except.ok⟩

private theorem bind_unit {α : Type} (m : Except String Unit)
    (k : Unit → Except String α) (out : α) :
    (m >>= k) = .ok out ↔ m = .ok () ∧ k () = .ok out := by
  cases m with
  | error => exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  | ok x => cases x; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- One actual replay step with all of the inter-row checks explicit. -/
theorem step_iff (p : ReplayState) (w : Row) (out : ReplayState) :
    stepRow p w = .ok out ∧ widths w ↔
      history p w ∧ machineRow w ∧ update p w = out := by
  rw [← row_iff, stepRow]
  unfold history inOrder continuous grid update nextSource
  cases p.lastKey <;> cases hp : p.sources.get? w.flowId
  all_goals try rename_i s; cases ht : s.lastTick
  all_goals by_cases tick : w.kind = .tick <;>
    simp only [ite_true, ite_false, pure_bind, bind_unit,
      DcqcnHostProof.require_last, decide_eq_true_eq, Option.bind, Option.all,
      Bool.not_eq_true', Bool.and_eq_true, pure_ok, *] <;>
    simp only [and_assoc, true_and, and_true, true_implies, false_implies] <;>
    tauto

/-- The chronological run contains one independently generated machine record
    per row. Inclusion of previous state makes history sensitive to interleaving. -/
def runRows (p : ReplayState) : List Row → Prop
  | [] => True
  | w :: tail => history p w ∧ machineRow w ∧ runRows (update p w) tail

theorem replay_iff (p : ReplayState) (rows : List Row) :
    (∃ next, TraceSpec.replayM traceSpec p rows = .ok next) ∧ (∀ w ∈ rows, widths w) ↔
      runRows p rows := by
  induction rows generalizing p with
  | nil => exact iff_of_true ⟨⟨p, rfl⟩, by simp⟩ trivial
  | cons w tail ih =>
    erw [runRows, TraceSpec.replayM.eq_2, List.forall_mem_cons]
    cases st : traceSpec.step p w with
    | error e =>
      refine iff_of_false ?_ ?_
      · rintro ⟨⟨_, h⟩, _⟩
        cases h
      · rintro ⟨past, generated, _⟩
        have h := ((step_iff p w _).mpr ⟨past, generated, rfl⟩).1
        change stepRow p w = .error e at st
        rw [st] at h
        cases h
    | ok q =>
      change stepRow p w = .ok q at st
      constructor
      · rintro ⟨tailOK, bound, bounds⟩
        obtain ⟨past, generated, eq⟩ := (step_iff p w q).mp ⟨st, bound⟩
        exact ⟨past, generated, eq.symm ▸ (ih q).mp ⟨tailOK, bounds⟩⟩
      · rintro ⟨past, generated, later⟩
        obtain ⟨result, bound⟩ := (step_iff p w _).mpr ⟨past, generated, rfl⟩
        obtain ⟨tailOK, bounds⟩ := (ih _).mpr later
        have eq := Except.ok.inj (st.symm.trans result)
        exact ⟨eq.symm ▸ tailOK, bound, bounds⟩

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
    checkRows rows = .ok () ∧ (∀ w ∈ rows, widths w) ↔ rows ≠ [] ∧ runRows {} rows := by
  constructor
  · rintro ⟨ok, bounds⟩
    unfold checkRows at ok
    cases hc : canonicalizeRows rows with
    | error => rw [hc] at ok; cases ok
    | ok sorted =>
      obtain ⟨hne, _, rfl⟩ := (canonical_iff rows sorted).mp hc
      rw [hc] at ok
      refine ⟨hne, (replay_iff {} rows).mp ⟨?_, bounds⟩⟩
      cases hr : traceSpec.replayM traceSpec.init rows with
      | error => simp [hr] at ok
      | ok p => exact ⟨p, hr⟩
  · rintro ⟨hne, run⟩
    obtain ⟨⟨p, hr⟩, bounds⟩ := (replay_iff {} rows).mpr run
    refine ⟨?_, bounds⟩
    have hc := (canonical_iff rows rows).mpr ⟨hne, ordered run, rfl⟩
    change traceSpec.replayM traceSpec.init rows = .ok p at hr
    simp [checkRows, hc, hr]

/-- The CNP arrival join remains an independent gate. -/
theorem check_trace_iff (rows : List Row) (cnps : List CnpArrival) :
    checkTrace rows cnps = .ok () ∧ (∀ w ∈ rows, widths w) ↔
      rows ≠ [] ∧ runRows {} rows ∧ checkCnpJoin rows cnps = .ok () := by
  rw [← and_assoc, ← check_rows_iff, checkTrace]
  cases checkRows rows with
  | error => simp
  | ok u => cases u; simp [and_comm]

private theorem coverage_iff (out : CheckOutcome) (plain : Except String Unit)
    (agree : Except.mapError Prod.fst (out.map (fun _ => ())) = plain) :
    (∃ cov, out = .ok cov) ↔ plain = .ok () := by
  rw [← agree]
  cases out <;> simp [Except.map, Except.mapError]

theorem observed_rows_iff (rows : List Row) :
    (∃ cov, checkRowsWithCoverage rows = .ok cov) ∧ (∀ w ∈ rows, widths w) ↔
      rows ≠ [] ∧ runRows {} rows := by
  rw [coverage_iff _ _ (checkRowsWithCoverage_agrees rows), check_rows_iff]

theorem observed_trace_iff (rows : List Row) (cnps : List CnpArrival) :
    (∃ cov, checkTraceWithCoverage rows cnps = .ok cov) ∧ (∀ w ∈ rows, widths w) ↔
      rows ≠ [] ∧ runRows {} rows ∧ checkCnpJoin rows cnps = .ok () := by
  rw [coverage_iff _ _ (checkTraceWithCoverage_agrees rows cnps), check_trace_iff]

end DcqcnHostProof
