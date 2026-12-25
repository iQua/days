import Proof.Dcqcn.Guard

/-! The controller log, from the typed row to chronological replay.
The replay argument adapts DcqcnHost/Replay and Record from the protocol
campaign (97493f6f). Here the rows are the unreliable host specification's
records. A tick's freeze bit comes from the transport, which the controller
log alone cannot reconstruct. -/

namespace DcqcnProof.Trace

open LeanGuard.Shared LeanGuard.Days LeanGuard.Days.DcqcnEventLog
open DcqcnHostSpec (ControllerStep Continuous Grid)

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
    Dcqcn.validState w.config w.after ∧ w.boundNs = w.key.timeNs + min w.key.phase 1 ∧
    (w.kind = .feedback → w.key.phase = 0 ∧ w.frozen = false) ∧
    (w.kind = .tick → w.key.phase = 1) ∧ (w.after, w.counts) = expected w := by
  unfold checkRow at h
  generalize expected w = result at h ⊢
  obtain ⟨out, diag⟩ := result
  cases hk : w.kind <;>
    simp [hk, require_last, bind_unit] at h ⊢ <;> tauto

theorem row_iff (w : Row) : checkRow w = .ok () ∧ w.kind ≠ .advance ↔ ControllerStep w := by
  constructor
  · rintro ⟨h, ne⟩
    obtain ⟨hc, hb, ha, bound, fb, tick, out⟩ := checked w h
    refine ⟨hc, hb, ha, ?_⟩
    cases k : w.kind with
    | feedback =>
      obtain ⟨hp, hf⟩ := fb k
      exact ⟨hp, by simpa [hp] using bound, hf, by simpa [expected, k] using out⟩
    | tick =>
      have hp := tick k
      rw [hp, Nat.min_self] at bound
      refine ⟨hp, bound, ?_⟩
      cases frozen : w.frozen <;> simpa [expected, k, bound, frozen] using out
    | advance => exact (ne k).elim
  · rintro ⟨hc, hb, ha, step⟩
    cases k : w.kind <;> rw [k] at step
    · obtain ⟨hp, bound, hf, out⟩ := step
      exact ⟨checkRow_ok w hc hb ha (by simpa [hp] using bound)
        (Or.inl ⟨k, hp, hf⟩) (by simpa [expected, k] using out.symm), by simp⟩
    · obtain ⟨hp, bound, out⟩ := step
      refine ⟨checkRow_ok w hc hb ha (by simpa [hp] using bound) (Or.inr ⟨k, hp⟩) ?_, by simp⟩
      cases frozen : w.frozen <;> simpa [expected, k, bound, frozen] using out.symm
    · exact False.elim step

/-- A checked row is uniquely determined by its input, kind and freeze decision. -/
private theorem unique (w : Row) (r : DcqcnHostSpec.Record) (h : checkRow w = .ok ())
    (hr : checkRow (guardRow w.key w.nodeId w.flowId w.config r w.srcLine) = .ok ())
    (hk : guardKind r.kind = w.kind) (hf : r.frozen = w.frozen) (hb : r.before = w.before) :
    guardRow w.key w.nodeId w.flowId w.config r w.srcLine = w := by
  obtain ⟨-, -, -, bound, -, -, out⟩ := checked w h
  obtain ⟨-, -, -, br, -, -, result⟩ := checked _ hr
  have rb : r.bound = w.boundNs := br.trans bound.symm
  have eq : (r.after, r.counts) = (w.after, w.counts) := by
    rw [out]
    simpa only [expected, guardRow, hk, hf, hb, rb] using result
  obtain ⟨ha, hc⟩ := Prod.mk.inj eq
  simp only [guardRow, hk, hf, hb, rb, ha, hc]

theorem feedback_converse (w : Row) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source)
    (h : checkRow w = .ok ()) (hk : w.kind = .feedback) (hb : s.controller = w.before)
    (live : DcqcnHostSpec.pending s.next) :
    ∃ r, (DcqcnHostSpec.feedback w.config p s w.key.timeNs).2 = some r ∧
      guardRow w.key w.nodeId w.flowId w.config r w.srcLine = w := by
  obtain ⟨hc, hs, -, -, fb, -⟩ := checked w h
  obtain ⟨phase, frozen⟩ := fb hk
  rcases eq : Dcqcn.onFeedback w.config s.controller w.key.timeNs with ⟨ct, k⟩
  have step := spec_pending w.config p s w.key.timeNs live ct k eq
  rw [step]
  refine ⟨_, rfl, unique w _ h ?_ hk.symm frozen.symm hb⟩
  exact feedback_guarded _ p s _ _ _ _ hc (hb.symm ▸ hs) phase _ (by rw [step])

theorem tick_converse (w : Row) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source)
    (stop : ℕ) (h : checkRow w = .ok ()) (hk : w.kind = .tick) (hb : s.controller = w.before)
    (below : w.key.timeNs < Dcqcn.maxU64)
    (freeze : w.frozen = !DcqcnHostSpec.pending
      (DcqcnHostSpec.tick w.config p s w.key.timeNs stop).source.next) :
    guardRow w.key w.nodeId w.flowId w.config
      (DcqcnHostSpec.tick w.config p s w.key.timeNs stop).record w.srcLine = w := by
  obtain ⟨hc, hs, -, -, -, phase, -⟩ := checked w h
  apply unique w _ h (tick_guarded _ p s _ _ _ _ _ hc (hb.symm ▸ hs) (phase hk) below)
  · exact hk.symm
  · exact freeze.symm
  · exact hb

def inOrder (last : Option (DaysExecutor.EventKey × Nat)) (w : Row) : Prop :=
  last.all (fun x => rowKeyLt x (w.key, w.flowId))

def history (p : ReplayState) (w : Row) : Prop :=
  inOrder p.lastKey w ∧ Continuous (p.sources.get? w.flowId) w ∧
    Grid (p.sources.get? w.flowId) w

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

private theorem gap_positive (a b : ℕ) : 0 < a - b ↔ b < a := by omega

/-- One actual replay step with all of the inter-row checks explicit. -/
theorem step_checked (p : ReplayState) (w : Row) (out : ReplayState) :
    stepRow p w = .ok out ↔
      history p w ∧ checkRow w = .ok () ∧ update p w = out := by
  rw [stepRow]
  unfold history inOrder Continuous Grid update nextSource
  cases p.lastKey <;> cases hp : p.sources.get? w.flowId
  all_goals try rename_i s; cases ht : s.lastTick
  all_goals by_cases tick : w.kind = .tick <;>
    simp only [ite_true, ite_false, pure_bind, bind_unit,
      require_last, decide_eq_true_eq, Option.bind, Option.all,
      gap_positive, gt_iff_lt, Bool.not_eq_true', Bool.and_eq_true, pure_ok, *] <;>
    simp only [and_assoc, true_and, and_true, true_implies, false_implies]
  all_goals tauto


theorem step_iff (p : ReplayState) (w : Row) (out : ReplayState) :
    stepRow p w = .ok out ∧ w.kind ≠ .advance ↔
      history p w ∧ ControllerStep w ∧ update p w = out := by
  rw [step_checked, ← row_iff]
  tauto

/-- The chronological run contains one controller transition
    per row. Inclusion of previous state makes history sensitive to interleaving. -/
def runRows (p : ReplayState) : List Row → Prop
  | [] => True
  | w :: tail => history p w ∧ ControllerStep w ∧ runRows (update p w) tail

theorem replay_iff (p : ReplayState) (rows : List Row) :
    (∃ next, TraceSpec.replayM traceSpec p rows = .ok next) ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔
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
    checkRows rows = .ok () ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔ rows ≠ [] ∧ runRows {} rows := by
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
    checkTrace rows cnps = .ok () ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔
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
    (∃ cov, checkRowsWithCoverage rows = .ok cov) ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔
      rows ≠ [] ∧ runRows {} rows := by
  rw [coverage_iff _ _ (checkRowsWithCoverage_agrees rows), check_rows_iff]

theorem observed_trace_iff (rows : List Row) (cnps : List CnpArrival) :
    (∃ cov, checkTraceWithCoverage rows cnps = .ok cov) ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔
      rows ≠ [] ∧ runRows {} rows ∧ checkCnpJoin rows cnps = .ok () := by
  rw [coverage_iff _ _ (checkTraceWithCoverage_agrees rows cnps), check_trace_iff]

end DcqcnProof.Trace
