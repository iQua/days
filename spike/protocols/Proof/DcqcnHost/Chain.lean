import Proof.DcqcnHost.Timeline
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row SourceState checkRow)
open private DcqcnHostProof.runSource DcqcnHostProof.partition DcqcnHostProof.first_iff
  from Proof.DcqcnHost.Flows

/-- Successive checked rows of one controller. -/
def chain (c : Config) (start : State) : List Row → Prop
  | [] => True
  | d :: ds => d.config = c ∧ d.before = start ∧ checkRow d = .ok () ∧ chain c d.after ds

private theorem tail_chain (s : SourceState) (rows : List Row)
    (run : DcqcnHostProof.runSource (some s) rows) :
    (∀ d ∈ rows, d.nodeId = s.node) ∧ chain s.config s.after rows := by
  induction rows generalizing s with
  | nil => simp [chain]
  | cons d ds ih =>
    obtain ⟨⟨node, _, config, connected⟩, machine, _, later⟩ := run
    obtain ⟨owner, rest⟩ := ih _ later
    change ∀ row ∈ ds, row.nodeId = d.nodeId at owner
    change chain d.config d.after ds at rest
    rw [← node] at owner
    rw [← config] at rest
    exact ⟨List.forall_mem_cons.mpr ⟨node.symm, owner⟩, config.symm,
      connected.symm, ((row_iff _).mpr machine).1, rest⟩

private theorem initial_chain (d : Row) (ds : List Row)
    (run : DcqcnHostProof.runSource none (d :: ds)) :
    (∀ row ∈ d :: ds, row.nodeId = d.nodeId) ∧
      ∃ s, tracks none s ∧ chain (cfg s.config) (state s) (d :: ds) := by
  obtain ⟨first, machine, _, later⟩ := run
  obtain ⟨owner, rest⟩ := tail_chain _ ds later
  have ok := ((row_iff _).mpr machine).1
  obtain ⟨r, displayed, accepted⟩ := machine
  have config : cfg r.before.config = d.config := congrArg Row.config displayed
  have before : state r.before = d.before := congrArg Row.before displayed
  have init : tracks none r.before := (DcqcnHostProof.first_iff _).mp
    ⟨by rw [config, before]; exact first, accepted.1⟩
  change chain d.config d.after ds at rest
  rw [← config] at rest
  exact ⟨List.forall_mem_cons.mpr ⟨rfl, owner⟩, r.before, init, config.symm, before.symm, ok, rest⟩

theorem controller_chain (dc : List Row) (checked : runRows {} dc)
    (z : SenderRow) (active : controllersAt z dc ≠ []) :
    ∃ s, tracks none s ∧ chain (cfg s.config) (state s) (controllersAt z dc) := by
  have run := ((DcqcnHostProof.partition {} dc).mp checked).2 z.flowId
  have run' : DcqcnHostProof.runSource none (flowRows z.flowId dc) := by simpa using run
  have cut : controllersAt z dc =
      (flowRows z.flowId dc).filter (fun d => d.nodeId == z.nodeId) := by
    simp only [controllersAt, flowRows, List.filter_filter]
    congr 1
  rw [cut] at active ⊢
  cases output : flowRows z.flowId dc with
  | nil => rw [output] at active; contradiction
  | cons d ds =>
    rw [output] at run' active
    obtain ⟨owner, chain⟩ := initial_chain _ _ run'
    by_cases here : d.nodeId = z.nodeId
    · rw [List.filter_eq_self.mpr (fun a h => beq_iff_eq.mpr ((owner a h).trans here))]
      exact chain
    · exact False.elim (active (List.filter_eq_nil_iff.mpr (fun a h => by
        simp [owner a h, here])))

/-- A machine execution includes calls at silent sender events. The caller
    supplies the sender event and the bounds known at this join. -/
def executesSender (previous : Option State) (s : DcqcnController) : List Entry → Prop
  | [] => True
  | (w, d) :: tail =>
    ∃ x r t n known low high updated next,
      AtSender w x previous ∧ dispatch w x s = ok (r, t) ∧
      observable w s previous known low high r t d (updated, next) ∧
      t.due_ns = ok n ∧ w.controllerDueNs = n.val ∧ executesSender next t tail

private def afterRow (s : DcqcnController) : Option Row → State
  | none => state s
  | some row => row.after

private theorem split_chain (s : DcqcnController) (w : SenderRow) (d : Option Row)
    (es : List Entry) :
    paired (.sender w d) ∧
      chain (cfg s.config) (state s) (((w, d) :: es).filterMap Prod.snd) ↔
    companion w s d ∧ chain (cfg s.config) (afterRow s d) (es.filterMap Prod.snd) := by
  cases d <;> simp [paired, companion, chain, afterRow, and_assoc]

private theorem carries {w : SenderRow} {x : SenderEvent} {s : DcqcnController}
    {previous : Option State} {known : Option Nat} {low : Nat} {high : Option Nat}
    {record : Option DcqcnTransitionRecord} {t : DcqcnController} {d : Option Row}
    {updated : Option Nat} {next : Option State}
    (aligned : AtSender w x previous) (h : tracks previous s)
    (run : dispatch w x s = ok (record, t))
    (seen : observable w s previous known low high record t d (updated, next)) :
    tracks next t ∧ t.config = s.config ∧ state t = afterRow s d := by
  obtain ⟨r, u, call, result, final⟩ := dispatch_refines w x s previous aligned h
  rw [run, ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, rfl⟩ := call
  cases record <;> cases d <;> simp only [observable] at seen
  · rw [← (Prod.mk.inj seen).2, result.2]
    exact ⟨h, rfl, rfl⟩
  · rename_i r row
    obtain ⟨_, _, _, _, _, _, before, after, good⟩ := result
    obtain ⟨displayed, _, out⟩ := seen
    have config := ((check_record_iff r row.srcLine).mpr good).2
    rw [before, after] at config
    have last : state r.after = row.after := congrArg Row.after displayed
    rw [after] at last
    rw [← (Prod.mk.inj out).2]
    exact ⟨⟨rfl, final⟩, config, last⟩

theorem timeline_iff (es : List Entry) (previous : Option State) (s : DcqcnController)
    (h : tracks previous s) :
    timeline previous es ∧ chain (cfg s.config) (state s) (es.filterMap Prod.snd) ↔
      executesSender previous s es := by
  induction es generalizing s previous with
  | nil => simp [timeline, chain, executesSender]
  | cons i es ih =>
    obtain ⟨w, d⟩ := i
    rw [timeline, executesSender]
    constructor
    · rintro ⟨⟨pair, ⟨x, aligned⟩, known, low, high, updated, next, check, due, tail⟩, log⟩
      obtain ⟨head, rest⟩ := (split_chain _ _ _ _).mp ⟨pair, log⟩
      obtain ⟨r, t, n, run, seen, dueCall, dueValue⟩ :=
        (join_due_iff w x s previous aligned h known low high d _).mp ⟨⟨check, head⟩, due⟩
      obtain ⟨tracked, config, after⟩ := carries aligned h run seen
      rw [← config, ← after] at rest
      exact ⟨x, r, t, n, known, low, high, updated, next, aligned, run, seen,
        dueCall, dueValue, (ih _ _ tracked).mp ⟨tail, rest⟩⟩
    · rintro ⟨x, r, t, n, known, low, high, updated, next, aligned, run, seen,
        dueCall, dueValue, later⟩
      obtain ⟨⟨check, head⟩, due⟩ :=
        (join_due_iff w x s previous aligned h known low high d (updated, next)).mpr
          ⟨r, t, n, run, seen, dueCall, dueValue⟩
      obtain ⟨tracked, config, after⟩ := carries aligned h run seen
      obtain ⟨tail, rest⟩ := (ih _ _ tracked).mpr later
      rw [config, after] at rest
      obtain ⟨pair, log⟩ := (split_chain _ _ _ _).mpr ⟨head, rest⟩
      exact ⟨⟨pair, ⟨x, aligned⟩, known, low, high, updated, next, check, due, tail⟩, log⟩

/-- A nonempty companion subsequence determines a concrete initial
    controller. A silent pair admits every pristine controller, since no
    controller configuration was revealed by its log. -/
def pairExecution (z : SenderRow) (rows : List SenderRow) (dc : List Row) : Prop :=
  ∃ es : List Entry, es.map Prod.fst = senderAt z rows ∧
    es.filterMap Prod.snd = controllersAt z dc ∧
    (controllersAt z dc ≠ [] → ∃ s, tracks none s ∧ executesSender none s es) ∧
    (controllersAt z dc = [] → ∀ s, tracks none s → executesSender none s es)

theorem checked_pair (stop horizon : Option Nat) (rows : List SenderRow)
    (dc : List Row) (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))
    (latest : Nat) (sender : checkSenderRows stop horizon rows dc pfc latest = .ok ())
    (controller : runRows {} dc) (bounds : ∀ w ∈ rows, senderWidths w)
    (z : SenderRow) (present : z ∈ rows) :
    pairExecution z rows dc := by
  obtain ⟨es, first, second, chronological⟩ :=
    sender_timeline stop horizon rows dc pfc latest sender controller bounds z present
  refine ⟨es, first, second, ?_, ?_⟩
  · intro active
    obtain ⟨s, initialized, log⟩ := controller_chain dc controller z active
    rw [← second] at log
    exact ⟨s, initialized, (timeline_iff es none s initialized).mp ⟨chronological, log⟩⟩
  · intro silent s initialized
    refine (timeline_iff es none s initialized).mp ⟨chronological, ?_⟩
    rw [second, silent]
    trivial

end DcqcnHostProof
