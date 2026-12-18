import Proof.DcqcnHost.Selection
import Proof.DcqcnHost.Flows
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.RoceEventLog
open private DcqcnHostProof.first_iff from Proof.DcqcnHost.Flows
open private DcqcnHostProof.valid_alpha from Proof.DcqcnHost.Composition

/-- The machine words used to record one sender event. -/
structure SenderEvent where
  key : event.EventKey
  node : event.NodeId
  flow : event.FlowId
  bound : U64

/-- The arrival/timer interface to the controller. `echo` requires an
    incomplete pair after the event. Such a pair cannot have completed
    before this event either. An emitted row must represent its exclusive
    bound. Silent events may use Scalar's saturated timer at maxU64. -/
structure AtSender (w : SenderRow) (x : SenderEvent) (previous : Option State) : Prop where
  sameKey : key x.key = w.key
  owner : x.node.val = w.nodeId
  flow : x.flow.val = w.flowId
  phase : x.key.phase.val ≤ 1
  bound : x.bound.val = later x.key.time_ns.val x.key.phase.val
  fits : requested w previous → w.key.timeNs + w.key.phase ≤ maxU64
  feedback : echo w → complete w = false ∧ x.key.phase.val = 0
  passive : w.kind ≠ .ack → w.kind ≠ .nack → w.after.sndUna = w.before.sndUna

/-- The exact arrival time or Rust's saturating timer successor. -/
theorem sender_clock {w : SenderRow} {x : SenderEvent} {p : Option State}
    (h : AtSender w x p) :
    x.bound = if x.key.phase.val = 0 then x.key.time_ns
      else core.num.U64.saturating_add x.key.time_ns 1#u64 := by
  split
  · rename_i arrival
    rw [UScalar.eq_equiv, h.bound, later, arrival, Nat.add_zero, Nat.min_eq_right (u64_le _)]
  · rename_i timer
    have upper := h.phase
    have eq : x.key.phase.val = 1 := by omega
    rw [UScalar.eq_equiv, h.bound, eq, sat_val]
    rfl

/-- An unseen controller is pristine. A seen controller must agree with
    the previous log state, including all flags. -/
def tracks (previous : Option State) (s : DcqcnController) : Prop :=
  match previous with
  | none => DcqcnController.new s.config = ok (.Ok s)
  | some p => state s = p ∧ imageAccepted s

theorem tracks_invariants (previous : Option State) (s : DcqcnController)
    (h : tracks previous s) :
    imageAccepted s ∧ (∀ p, previous = some p → state s = p) ∧
      (previous = none → due s = maxU64) := by
  cases previous with
  | none =>
    obtain ⟨init, valid⟩ := (DcqcnHostProof.first_iff _).mpr h
    exact ⟨valid, by simp, by simp [due, init, pristine, increaseDue, decreaseDue]⟩
  | some p =>
    obtain ⟨same, valid⟩ := h
    exact ⟨valid, by simpa using same, by simp⟩

private theorem pulse (s : DcqcnController) (b : U64) (a : DcqcnAdvance)
    (t : DcqcnController) (valid : imageAccepted s)
    (call : hostMaterialize s b = ok (a, t)) :
    a.applied_rate_change = ok (decide (due s < b.val)) ∧ (b.val ≤ due s → t = s) := by
  obtain ⟨hc, hs⟩ := (image_accepted_iff s).mp valid
  have step := materialize_host s false b (fun _ _ => ⟨hc, DcqcnHostProof.valid_alpha hs⟩)
  unfold hostMaterialize at call
  split at step
  · rename_i skip
    have stop : b.val ≤ due s := skip.resolve_left (by decide)
    simp [step] at call
    obtain ⟨rfl, rfl⟩ := call
    simp [applied_rate_change_refines, counts, zeroAdvance, Nat.not_lt.mpr stop]
  · rename_i active
    have dueNow := Nat.lt_of_not_ge (not_or.mp active).2
    obtain ⟨z, u, run, _, _, change, _, _⟩ := step
    simp [run] at call
    obtain ⟨rfl, rfl⟩ := call
    simp [change, dueNow, Nat.not_le.mpr dueNow]

private theorem due_test (w : SenderRow) (x : SenderEvent) (previous : Option State)
    (s : DcqcnController) (aligned : AtSender w x previous) (live : complete w = false)
    (enabled : w.config.congestionControl ≠ .none) (h : tracks previous s) :
    pastDue w previous = decide (due s < x.bound.val) := by
  obtain ⟨_, seen, initial⟩ := tracks_invariants previous s h
  cases previous with
  | none =>
    simp [pastDue, initial rfl, Nat.not_lt.mpr (u64_le x.bound)]
  | some p =>
    have same : pastDue w (some p) = decide (due s < w.key.timeNs + w.key.phase) := by
      simp only [pastDue, live, Bool.not_false, Bool.true_and, Option.any, ← seen p rfl, due]
      rfl
    have bound : x.bound.val = min maxU64 (w.key.timeNs + w.key.phase) := by
      rw [← aligned.sameKey, aligned.bound]
      rfl
    by_cases dueNow : pastDue w (some p)
    · have fit := aligned.fits ⟨enabled, Or.inr (Or.inr dueNow)⟩
      rw [same, bound, Nat.min_eq_right fit]
    · rw [same] at dueNow ⊢
      simp only [decide_eq_true_eq] at dueNow
      rw [bound]
      have none := Nat.not_lt.mpr (Nat.le_trans (Nat.min_le_right maxU64 _) (Nat.le_of_not_gt dueNow))
      simp only [decide_eq_false dueNow, decide_eq_false none]

private def input (w : SenderRow) (x : SenderEvent) (s : DcqcnController) :
    DcqcnTransitionRecord :=
  ⟨x.key, x.node, x.flow, if echo w then .Feedback else .Advance, x.bound,
    zeroAdvance, freezes w, s, s⟩

/-- The controller part of a fully traced queue-pair event. The surrounding
    mode and emission guards are inline in Scalar. The calls for due work,
    feedback, freeze, change detection and record creation are extracted. -/
def dispatch (w : SenderRow) (x : SenderEvent) (s : DcqcnController) :
    Result (Option DcqcnTransitionRecord × DcqcnController) :=
  if w.config.congestionControl = .none then ok (none, s)
  else if complete w then do
    let (_, t) ← scalar.dcqcn_materialize s true x.bound
    ok (none, t)
  else do
    let i := input w x s
    let result ← hostCall i
    let a := result.1
    let t := result.2
    let change ← a.applied_rate_change
    if echo w || freezes w || change then do
      let r ← scalar.dcqcn_record i.key i.node i.flow i.kind i.bound_ns a i.frozen s t
      ok (some r, t)
    else ok (none, t)

def dispatchResult (w : SenderRow) (previous : Option State) (x : SenderEvent)
    (s : DcqcnController) (record : Option DcqcnTransitionRecord) (t : DcqcnController) : Prop :=
  match record with
  | none => ¬requested w previous ∧ t = s
  | some r =>
    requested w previous ∧ r.key = x.key ∧ r.node = x.node ∧ r.flow = x.flow ∧
    r.kind = (if echo w then .Feedback else .Advance) ∧ r.frozen = freezes w ∧
    r.before = s ∧ r.after = t ∧ accepted r

private theorem echo_live (w : SenderRow) (h : echo w) : freezes w = false := by
  simp only [echo, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [freezes, Nat.not_le.mpr h.2]

private theorem gate (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s)
    (enabled : w.config.congestionControl ≠ .none) (live : complete w = false)
    (a : DcqcnAdvance) (t : DcqcnController) (run : hostCall (input w x s) = ok (a, t))
    (change : Bool) (changed : a.applied_rate_change = ok change) :
    ((echo w || freezes w || change) = true ↔ requested w previous) ∧
      ((echo w || freezes w || change) = false → t = s) := by
  by_cases e : echo w
  · simp [e, requested, enabled]
  by_cases f : freezes w
  · simp [f, requested, enabled]
  have materialized : hostMaterialize s x.bound = ok (a, t) := by
    simpa [hostCall, operation, input, e, f] using run
  obtain ⟨signal, idle⟩ := pulse s x.bound a t (tracks_invariants _ _ h).1 materialized
  rw [changed, ok.injEq] at signal
  simp [e, f, signal, requested, enabled, due_test w x previous s aligned live enabled h]
  exact idle

theorem dispatch_refines (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s) :
    ∃ r t, dispatch w x s = ok (r, t) ∧ dispatchResult w previous x s r t ∧ imageAccepted t := by
  have valid := (tracks_invariants _ _ h).1
  by_cases fixed : w.config.congestionControl = .none
  · exact ⟨none, s, by simp [dispatch, fixed],
      by simp [dispatchResult, requested, fixed], valid⟩
  by_cases done : complete w
  · have quiet : ¬echo w := fun ec => by
      have : complete w = false := (aligned.feedback ec).1
      rw [done] at this
      contradiction
    refine ⟨none, s, ?_, ?_, valid⟩
    · simp [dispatch, fixed, done, scalar.dcqcn_materialize]
    · simp [dispatchResult, requested, quiet, freezes, pastDue, done]
  have live := Bool.eq_false_iff.mpr done
  obtain ⟨a, t, run, _, _, final⟩ := host_refines (input w x s) w.srcLine valid
  let change := decide (0 < (counts a).increaseFires + (counts a).decreaseCuts)
  have changed : a.applied_rate_change = ok change := applied_rate_change_refines a
  obtain ⟨whenEmit, idle⟩ := gate w x s previous aligned h fixed live a t run change changed
  simp only [dispatch, fixed, live, Bool.false_eq_true, ite_false, run, bind_ok]
  simp only [changed, bind_ok]
  cases emit : echo w || freezes w || change with
  | false =>
    refine ⟨none, t, rfl, ⟨?_, idle emit⟩, final⟩
    rw [← whenEmit, emit]
    decide
  | true =>
    let r := {input w x s with advance := a, after := t}
    refine ⟨some r, t, by simp [record_refines, r, input],
      ⟨whenEmit.mp emit, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      valid, ?_, (produce_iff _).mpr run⟩, final⟩
    have exactBound := aligned.fits (whenEmit.mp emit)
    rw [← aligned.sameKey] at exactBound
    change x.key.time_ns.val + x.key.phase.val ≤ maxU64 at exactBound
    refine ⟨aligned.phase, aligned.bound.trans (Nat.min_eq_right exactBound), ?_⟩
    by_cases ec : echo w
    · simp [r, input, ec, (aligned.feedback ec).2, echo_live w ec]
    · simpa [r, input, ec, changed] using emit

end DcqcnHostProof
