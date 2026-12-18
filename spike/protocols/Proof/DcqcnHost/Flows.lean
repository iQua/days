import Proof.DcqcnHost.Replay
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog
open private DcqcnHostProof.same_controller from Proof.DcqcnHost.Composition

/-- Each flow starts at the generated constructor, then passes the entire
    machine state to the next transition. A freeze must be final. -/
def ready (prior : Option DcqcnTransitionRecord) (r : DcqcnTransitionRecord) : Prop :=
  match prior with
  | none => DcqcnController.new r.before.config = ok (.Ok r.before)
  | some prev => prev.node = r.node ∧ prev.frozen = false ∧ prev.after = r.before

/-- No assumptions of image validity, continuity of projected states,
    or equality to the Lean reference are made in this execution. -/
def executes (prior : Option DcqcnTransitionRecord) : List Row → Prop
  | [] => True
  | w :: ws => ∃ r, view r w.srcLine = w ∧ ready prior r ∧ eventValid r ∧
      produce r = ok r ∧ executes (some r) ws

private def linked : Option SourceState → Option DcqcnTransitionRecord → Prop
  | none, none => True
  | some s, some r => s.node = r.node.val ∧ s.frozen = r.frozen ∧
    s.config = cfg r.after.config ∧ s.after = state r.after ∧ imageAccepted r.after
  | _, _ => False

private theorem same_config {a b : DcqcnControllerConfig} (h : cfg a = cfg b) :
    a = b := by
  cases a; cases b
  simpa only [cfg, Config.mk.injEq, DcqcnControllerConfig.mk.injEq, UScalar.eq_equiv] using h

private theorem first_iff (s : DcqcnController) :
    state s = pristine (cfg s.config) ∧ imageAccepted s ↔
      DcqcnController.new s.config = ok (.Ok s) := by
  have make := new_refines s.config
  split at make
  · rename_i valid
    obtain ⟨a, new, config, pristine⟩ := make
    rw [new, ok.injEq, core.result.Result.Ok.injEq]
    constructor
    · exact fun h => DcqcnHostProof.same_controller config (pristine.trans h.1.symm)
    · intro eq
      rw [eq] at pristine
      exact ⟨pristine, (image_accepted_iff _).mpr
        ⟨valid, pristine.symm ▸ pristine_valid valid⟩⟩
  · rename_i invalid
    obtain ⟨e, new⟩ := make
    rw [new, image_accepted_iff]
    simp [invalid]

private theorem ready_iff {p : Option SourceState} {prior : Option DcqcnTransitionRecord}
    (link : linked p prior) (r : DcqcnTransitionRecord) (line : Nat) :
    continuous p (view r line) ∧ imageAccepted r.before ↔ ready prior r := by
  cases p <;> cases prior <;> simp only [linked] at link
  · exact first_iff _
  · rename_i s prev
    obtain ⟨node, frozen, config, after, valid⟩ := link
    simp only [continuous, ready, view, node, frozen, config, after, UScalar.eq_equiv]
    constructor
    · rintro ⟨⟨sameNode, live, c, stateEq⟩, _⟩
      exact ⟨sameNode, live, DcqcnHostProof.same_controller (same_config c) stateEq⟩
    · rintro ⟨sameNode, live, eq⟩
      rw [← eq]
      exact ⟨⟨sameNode, live, rfl, rfl⟩, valid⟩

private theorem next_linked (p : Option SourceState) (r : DcqcnTransitionRecord)
    (line : Nat) (good : accepted r) :
    linked (some (nextSource p (view r line))) (some r) := by
  obtain ⟨a, t, run, config, _, valid⟩ := host_refines r line good.1
  rw [(produce_iff _).mp good.2.2, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨rfl, rfl, congrArg cfg config.symm, rfl, valid⟩

private def runSource (p : Option SourceState) : List Row → Prop
  | [] => True
  | w :: ws => continuous p w ∧ machineRow w ∧ grid p w ∧
      runSource (some (nextSource p w)) ws

private def keyOrder (k : Option (DaysExecutor.EventKey × Nat)) : List Row → Prop
  | [] => True
  | w :: ws => inOrder k w ∧ keyOrder (some (w.key, w.flowId)) ws

def flowRows (id : Nat) (rows : List Row) : List Row :=
  rows.filter (fun w => w.flowId == id)

private theorem partition (p : ReplayState) (rows : List Row) :
    runRows p rows ↔ keyOrder p.lastKey rows ∧
      ∀ id, runSource (p.sources.get? id) (flowRows id rows) := by
  induction rows generalizing p with
  | nil => simp [runRows, keyOrder, runSource, flowRows]
  | cons w ws ih =>
    rw [runRows, history, keyOrder]
    constructor
    · rintro ⟨⟨ord, start, gap⟩, generated, tail⟩
      obtain ⟨later, runs⟩ := (ih _).mp tail
      refine ⟨⟨ord, later⟩, ?_⟩
      intro id
      by_cases same : w.flowId = id
      · subst id
        have split : flowRows w.flowId (w :: ws) = w :: flowRows w.flowId ws := by
          simp [flowRows]
        rw [split, runSource]
        exact ⟨start, generated, gap, by simpa [update] using runs w.flowId⟩
      · simpa [flowRows, update, Std.HashMap.getElem?_insert, same] using runs id
    · rintro ⟨⟨ord, later⟩, runs⟩
      have head := runs w.flowId
      simp only [flowRows, List.filter_cons, beq_self_eq_true, ite_true, runSource] at head
      obtain ⟨start, generated, gap, tail⟩ := head
      refine ⟨⟨ord, start, gap⟩, generated, (ih _).mpr ⟨later, ?_⟩⟩
      intro id
      by_cases same : w.flowId = id
      · subst id
        simpa [update, flowRows] using tail
      · simpa [flowRows, update, Std.HashMap.getElem?_insert, same] using runs id

private theorem key_order_iff (rows : List Row) :
    keyOrder none rows ↔ rows.IsChain (fun a b => rowKeyLt (a.key, a.flowId) (b.key, b.flowId)) := by
  induction rows with
  | nil => simp [keyOrder]
  | cons w ws ih =>
    cases ws with
    | nil => simp [keyOrder, inOrder]
    | cons v vs =>
      rw [List.isChain_cons_cons, ← ih]
      simp [keyOrder, inOrder]

def tickTimes (rows : List Row) : List Nat :=
  rows.filterMap (fun w => if w.kind = .tick then some w.key.timeNs else none)

private def regular (previous interval : Option Nat) : List Nat → Prop
  | [] => True
  | t :: ts =>
    match previous with
    | none => regular (some t) interval ts
    | some s =>
      let gap := t - s
      gap > 0 ∧ interval.all (· == gap) ∧ regular (some t) (some gap) ts

private def regularFrom (p : Option SourceState) (ws : List Row) : Prop :=
  regular (p.bind (·.lastTick)) (p.bind (·.interval)) (tickTimes ws)

private theorem clock_step (p : Option SourceState) (w : Row) (ws : List Row) :
    regularFrom p (w :: ws) ↔ grid p w ∧ regularFrom (some (nextSource p w)) ws := by
  cases h : p.bind (·.lastTick) <;> by_cases tick : w.kind = .tick <;>
    simp [regularFrom, tickTimes, nextSource, grid, tick, h, regular, and_assoc]

private theorem regular_fixed (t d : Nat) (ts : List Nat) (pos : 0 < d) :
    regular (some t) (some d) ts ↔ (t :: ts).IsChain (fun a b => b = a + d) := by
  induction ts generalizing t with
  | nil => simp [regular]
  | cons u us ih =>
    simp only [regular, Option.all, beq_iff_eq, List.isChain_cons_cons]
    constructor
    · rintro ⟨gap, eq, more⟩
      rw [← eq] at more
      exact ⟨by omega, (ih u).mp more⟩
    · rintro ⟨eq, more⟩
      have gap : d = u - t := by omega
      exact ⟨by omega, gap, by rw [← gap]; exact (ih u).mpr more⟩

private theorem regular_iff (ts : List Nat) :
    regular none none ts ↔ ∃ d, 0 < d ∧ ts.IsChain (fun a b => b = a + d) := by
  match ts with
  | [] => exact iff_of_true trivial ⟨1, by decide, by simp⟩
  | [_] => exact iff_of_true trivial ⟨1, by decide, by simp⟩
  | t :: u :: us =>
    simp only [regular, Option.all, true_and, List.isChain_cons_cons]
    constructor
    · rintro ⟨gap, more⟩
      exact ⟨u - t, gap, by omega, (regular_fixed _ _ _ gap).mp more⟩
    · rintro ⟨d, pos, eq, more⟩
      have gap : u - t = d := by omega
      rw [gap]
      exact ⟨pos, (regular_fixed _ _ _ pos).mpr more⟩

private theorem source_iff {p : Option SourceState} {prior : Option DcqcnTransitionRecord}
    (rows : List Row) (link : linked p prior) :
    runSource p rows ↔ regularFrom p rows ∧ executes prior rows := by
  induction rows generalizing p prior with
  | nil => simp [runSource, regularFrom, tickTimes, regular, executes]
  | cons w ws ih =>
    rw [runSource, clock_step, executes]
    constructor
    · rintro ⟨start, ⟨r, displayed, generated⟩, gap, tail⟩
      have before := ready_iff link r w.srcLine
      have after := next_linked p r w.srcLine generated
      rw [displayed] at before after
      obtain ⟨regularTail, later⟩ := (ih after).mp tail
      exact ⟨⟨gap, regularTail⟩, r, displayed, before.mp ⟨start, generated.1⟩,
        generated.2.1, generated.2.2, later⟩
    · rintro ⟨⟨gap, regularTail⟩, r, displayed, init, valid, call, later⟩
      have before := ready_iff link r w.srcLine
      rw [displayed] at before
      obtain ⟨start, image⟩ := before.mpr init
      have generated : accepted r := ⟨image, valid, call⟩
      have after := next_linked p r w.srcLine generated
      rw [displayed] at after
      exact ⟨start, ⟨r, displayed, generated⟩, gap, (ih after).mpr ⟨regularTail, later⟩⟩

/-- Strict event-key/flow order is the only check across flows. Each flow
    may choose its own positive tick gap and needs only the actual constructor
    and subsequent generated transitions on its own chronological subsequence. -/
theorem run_by_flow_iff (rows : List Row) :
    runRows {} rows ↔
      rows.IsChain (fun a b => rowKeyLt (a.key, a.flowId) (b.key, b.flowId)) ∧
      ∀ id, executes none (flowRows id rows) ∧
        ∃ d, 0 < d ∧ (tickTimes (flowRows id rows)).IsChain (fun a b => b = a + d) := by
  rw [partition, ← key_order_iff]
  refine and_congr Iff.rfl (forall_congr' fun id => ?_)
  have localRun := source_iff (p := none) (prior := none) (flowRows id rows) trivial
  rw [and_comm] at localRun
  simpa [regularFrom, regular_iff] using localRun

end DcqcnHostProof
