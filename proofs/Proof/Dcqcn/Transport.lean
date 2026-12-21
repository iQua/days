import Proof.Dcqcn.Replay
import Proof.Dcqcn.Quanta
import LeanGuard.Days.DcqcnWitness

/-! Bridge the step checks used by transport replay. The message checks
adapt the protocol campaign (97493f6f, Roce/Cnp and Rate/Dcqcn). The
bucket, prediction and stop rule below use SourceSpec.Rate directly. -/

namespace DcqcnProof.Wire

open LeanGuard.Days LeanGuard.Days.Transport LeanGuard.Days.Semantics
open LeanGuard.Shared.Witness
open DcqcnProof.Quanta

abbrev receiver (size : ℕ) (s : DcqcnHostSpec.Np) : DcqcnWitness.Receiver :=
  ⟨size, s.interval, s.last⟩

def notification (size : ℕ) (step : Step) (p : LeanGuard.Shared.Witness.Packet) (send : Bool) : Bool :=
  p.kind == "data" &&
    if send then
      match step.enqueued with
      | [cnp] => cnp.kind == "dcqcn_cnp" && cnp.stamp == .step step.id &&
          cnp.flow == p.flow && cnp.trigger == some p.payload && cnp.bytes == size && !cnp.ce
      | _ => false
    else step.enqueued.isEmpty

private theorem pure_iff {α : Type} (x out : α) :
    (pure x : Except String α) = .ok out ↔ out = x := by
  change Except.ok x = (Except.ok out : Except String α) ↔ out = x
  simp [eq_comm]

theorem receive_iff (s : DcqcnHostSpec.Np) (size : ℕ) (step : Step) (p : LeanGuard.Shared.Witness.Packet) (ce : Bool)
    (hc : step.row.ce = some ce) (out : DcqcnWitness.Receiver) :
    DcqcnWitness.receive step p (receiver size s) = .ok out ↔
      notification size step p (s.sends step.row.event.key.time ce) ∧
        out = receiver size (s.after step.row.event.key.time ce) := by
  simp only [DcqcnWitness.receive, hc, receiver, notification, DcqcnHostSpec.Np.after,
    DcqcnHostSpec.Np.sends, Trace.require_then]
  by_cases h : (ce && s.last.all (fun last => decide (last + s.interval ≤ step.row.event.key.time))) = true
  · rw [ite_eq_left h]
    simp only [h, ↓reduceIte]
    match step.enqueued with
    | [_] => simp only [Trace.require_then, pure_iff, Bool.and_eq_true, and_assoc]
    | [] | _ :: _ :: _ =>
      simp only [Bool.and_false, Bool.false_eq_true, false_and]
      exact iff_of_false (fun a => by cases a.2) id
  · rw [ite_eq_right h]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Trace.require_then, pure_iff,
      Bool.and_eq_true, and_assoc]

theorem notify_witness (s : RustTime.image.DcqcnReceiverState) (now : Aeneas.Std.U64) (ce : Bool)
    (step : Step) (p : LeanGuard.Shared.Witness.Packet) (ht : step.row.event.key.time = now.val)
    (hc : step.row.ce = some ce) :
    ∃ send t, RustTime.roce.notification_point_sends_cnp s now ce = Aeneas.Std.Result.ok (send, t) ∧
      ∀ out, DcqcnWitness.receive step p (receiver s.cnp_size_bytes.val (np s)) = .ok out ↔
        notification s.cnp_size_bytes.val step p send ∧ out = receiver t.cnp_size_bytes.val (np t) := by
  obtain ⟨t, run, post, -, size⟩ := cnp_refines s now ce
  refine ⟨_, _, run, fun out => ?_⟩
  rw [receive_iff _ _ _ _ ce hc out, ht, post, size]

def pacing (src : Source) : DcqcnHostSpec.Pacing :=
  ⟨src.first, src.interval, src.size, src.total⟩

def bucket (s : Sender) : SourceSpec.Rate.Sender :=
  holder s.bytes s.packets s.credit 1000000000

def statusName : SourceSpec.Status → String
  | .scheduled => "scheduled"
  | .blocked => "blocked"
  | .finished => "finished"
  | .stopped => "stopped"

private theorem gain (src : Source) (rate : ℕ) :
    ((pacing src).at rate).gain = ((rate * src.interval : ℕ) : ℚ) / 1000000000 := by
  simp [pacing, DcqcnHostSpec.Pacing.at, SourceSpec.Rate.gain]

private theorem fits (src : Source) (rate b bytes : ℕ) :
    (8 * (bytes : ℚ) ≤ (b : ℚ) / 1000000000 + ((pacing src).at rate).gain) ↔
      bytes * 8 * 1000000000 ≤ b + rate * src.interval := by
  have hg : ((pacing src).at rate).gain =
      ((rate * src.interval : ℕ) : ℚ) / ((1000000000 : ℕ) : ℚ) := by simp [gain]
  simpa only [Nat.cast_ofNat] using enough (b := b) (show 0 < (1000000000 : ℕ) by decide) hg bytes

/-- Initial and post-feedback prediction use the controller-selected rate. -/
theorem prediction_eq (src : Source) (s : Sender) (den : src.denominator = 1) :
    DcqcnWitness.prediction (DcqcnWitness.pacer src s) =
      statusName (DcqcnHostSpec.predict (pacing src) s.rate (bucket s)) := by
  have key := fits src s.rate s.credit (min src.size (src.total - s.bytes))
  simp only [DcqcnWitness.prediction, DcqcnWitness.pacer, DcqcnHostSpec.predict,
    Rate.packetCost, Rate.tickCredit, den, Nat.mul_one, ge_iff_le]
  have ready : ((pacing src).at s.rate).ready (bucket s) = true ↔
      min src.size (src.total - s.bytes) * 8 * 1000000000 ≤ s.credit + s.rate * src.interval := by
    rw [SourceSpec.Rate.ready, decide_eq_true_eq]
    simp only [bucket, holder, Nat.cast_ofNat]
    exact key
  simp only [ready]
  split <;> rfl

def witnessStatus : Rate.Status → String
  | .scheduled => "scheduled"
  | .blocked => "blocked"
  | .finished => "finished"
  | .stopped => "stopped"

def updated (s : Sender) (emitted bytes balance time : Nat) (v : Rate.Status) : Sender :=
  { s with status := witnessStatus v, nextTime := time, bytes, credit := balance
           packets := s.packets + if emitted > 0 then 1 else 0 }

/-- Keep the original witness gates for packet identity, freeze and child timers. -/
def evidence (t : Trace) (src : Source) (s : Sender) (step : Step) (row : DcqcnEventLog.Row)
    (emitted : Nat) (after next : Sender) : Prop :=
  let children := step.children.filter (·.kind == "pacing_timer")
  step.row.enqueued = (if emitted > 0 then [s.nextPayload] else []) ∧
  (row.kind == .tick && row.frozen == !DcqcnWitness.armed after) ∧
    if !DcqcnWitness.armed after then children = [] ∧ next = after
    else ∃ child, children = [child] ∧
      next = (if emitted > 0 then {after with nextPayload := child.payload} else after) ∧
      DcqcnWitness.checkTimer t src next child
        (if emitted > 0 then some (.step step.id) else none) = .ok ()

private theorem checked_sender (m : Except String Unit) (k : Unit → Except String Sender)
    (next : Sender) :
    (m >>= k) = .ok next ↔ m = .ok () ∧ k () = .ok next := by
  cases m <;> simp [Bind.bind, Except.bind]

theorem reference_tick (t : Trace) (src : Source) (s : Sender)
    (step : Step) (row : DcqcnEventLog.Row) (next : Sender) :
    let tick := Rate.tick (DcqcnWitness.pacer src s) (min src.size (src.total - s.bytes))
      step.row.event.key.time t.run.stop
    DcqcnWitness.tick t src s step row = .ok next ↔
      evidence t src s step row tick.emittedBytes
        (updated s tick.emittedBytes tick.state.emittedBytes tick.state.creditQuanta
          (tick.nextTimeNs.getD step.row.event.key.time) tick.nextStatus) next := by
  simp only [DcqcnWitness.tick, evidence, Trace.require_then, beq_iff_eq]
  generalize Rate.tick _ _ _ _ = result
  generalize step.children.filter _ = children
  refine and_congr_right fun _ => ?_
  refine and_congr_right fun _ => ?_
  let after := updated s result.emittedBytes result.state.emittedBytes result.state.creditQuanta
    (result.nextTimeNs.getD step.row.event.key.time) result.nextStatus
  change (if !DcqcnWitness.armed after then _ else _) = (Except.ok next : Except String Sender) ↔
    if !DcqcnWitness.armed after then _ else _
  by_cases h : (!DcqcnWitness.armed after) = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Trace.require_then, List.isEmpty_iff, Pure.pure, Except.pure, Except.ok.injEq]
    exact and_congr_right (fun _ => eq_comm)
  · rw [ite_eq_right h, ite_eq_right h]
    cases children with
    | nil => simp [throw]
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [checked_sender, Pure.pure, Except.pure, Except.ok.injEq, List.cons.injEq,
          and_true, exists_eq_left']
        constructor
        · rintro ⟨check, rfl⟩
          exact ⟨rfl, check⟩
        · rintro ⟨rfl, check⟩
          exact ⟨check, rfl⟩
      | cons => simp [throw]

private theorem fields {t : Trace} {src : Source} {s : Sender} {step : Step}
    {row : DcqcnEventLog.Row} {emitted : Nat} {after next : Sender}
    (h : evidence t src s step row emitted after next) :
    bucket next = bucket after ∧ next.nextTime = after.nextTime ∧
      next.status = after.status ∧ row.frozen = !DcqcnWitness.armed next := by
  have result := h.2.2
  have frozen := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.2.1).2
  split at result
  · rw [result.2]
    exact ⟨rfl, rfl, rfl, frozen⟩
  · obtain ⟨_, _, rfl, _⟩ := result
    split <;> exact ⟨rfl, rfl, rfl, frozen⟩

private theorem earned (src : Source) (s : Sender) (positive : 0 < min src.size (src.total - s.bytes)) :
    let head := min src.size (src.total - s.bytes)
    let sum := s.credit + s.rate * src.interval
    let amount := if head * 8 * 1000000000 ≤ sum then head else 0
    let left := if amount = 0 then sum else sum - amount * 8 * 1000000000
    ((pacing src).at s.rate).tick (bucket s) =
      (holder (s.bytes + amount) (s.packets + if amount > 0 then 1 else 0) left 1000000000,
        decide (amount > 0)) := by
  have hs : 0 < (1000000000 : ℕ) := by decide
  have hg : ((pacing src).at s.rate).gain =
      ((s.rate * src.interval : ℕ) : ℚ) / ((1000000000 : ℕ) : ℚ) := by simp [gain]
  dsimp only
  by_cases ready : min src.size (src.total - s.bytes) * 8 * 1000000000 ≤
      s.credit + s.rate * src.interval
  · simp only [ready, ↓reduceIte, positive.ne', gt_iff_lt, positive, decide_true]
    exact sent (b := s.credit) hs hg s.bytes s.packets ready
  · simp only [ready, ↓reduceIte, Nat.add_zero, gt_iff_lt, Nat.lt_irrefl, decide_false]
    exact blocked (b := s.credit) hs hg s.bytes s.packets ready

private theorem result_fields (src : Source) (s : Sender) (now stop : ℕ)
    (den : src.denominator = 1) (positive : 0 < min src.size (src.total - s.bytes)) :
    let result := Rate.tick (DcqcnWitness.pacer src s) (min src.size (src.total - s.bytes)) now stop
    let after := updated s result.emittedBytes result.state.emittedBytes result.state.creditQuanta
      (result.nextTimeNs.getD now) result.nextStatus
    let r := (pacing src).at s.rate
    let nxt := r.after stop now (bucket after)
    r.tick (bucket s) = (bucket after, decide (result.emittedBytes > 0)) ∧
      nxt.time = after.nextTime ∧ statusName nxt.status = after.status := by
  have eq := earned src s positive
  dsimp only at eq
  generalize raw : Rate.tick (DcqcnWitness.pacer src s) (min src.size (src.total - s.bytes)) now stop = ticked
  simp +instances only [Rate.tick, DcqcnWitness.pacer, Rate.packetCost, Rate.tickCredit, den, Nat.mul_one] at raw
  let amount := if min src.size (src.total - s.bytes) * 8 * 1000000000 ≤ s.credit + s.rate * src.interval
    then min src.size (src.total - s.bytes) else 0
  let left := if amount = 0 then s.credit + s.rate * src.interval else
    s.credit + s.rate * src.interval - amount * 8 * 1000000000
  have ha : (if min src.size (src.total - s.bytes) * 8 * 1000000000 ≤ s.credit + s.rate * src.interval
    then min src.size (src.total - s.bytes) else 0) = amount := rfl
  have hb : (if amount = 0 then s.credit + s.rate * src.interval else
    s.credit + s.rate * src.interval - amount * 8 * 1000000000) = left := rfl
  simp +instances only [ha, hb] at raw eq
  split at raw
  · rename_i done
    subst ticked
    refine ⟨eq, ?_⟩
    simp [SourceSpec.Rate.after, bucket, holder, updated, DcqcnHostSpec.Pacing.at, pacing, done,
      statusName, witnessStatus]
  rename_i more
  split at raw
  · rename_i past
    subst ticked
    refine ⟨eq, ?_⟩
    simp [SourceSpec.Rate.after, bucket, holder, updated, DcqcnHostSpec.Pacing.at, pacing, more,
      past, statusName, witnessStatus]
  rename_i live
  subst ticked
  refine ⟨eq, ?_⟩
  simp only [SourceSpec.Rate.after, bucket, holder, updated, Option.getD_some,
    SourceSpec.Rate.ready, Nat.cast_ofNat, decide_eq_true_eq, fits]
  have incomplete : ¬ ((pacing src).at s.rate).total ≤ s.bytes + amount := more
  have pending : ¬ stop < now + ((pacing src).at s.rate).interval := live
  rw [ite_eq_right incomplete, ite_eq_right pending]
  refine ⟨rfl, ?_⟩
  have names (c : Prop) [Decidable c] : statusName (if c then .scheduled else .blocked) =
      witnessStatus (if c then .scheduled else .blocked) := by split <;> rfl
  exact names _

/-- Every accepted witness tick reports the bucket, emission, deadline,
prediction and freeze of the specification. The checked packet exists
and has positive length. No constraint on whether enough credit accrues. -/
theorem tick_witness (t : Trace) (src : Source) (s : Sender) (step : Step)
    (row : DcqcnEventLog.Row) (next : Sender) (den : src.denominator = 1)
    (positive : 0 < min src.size (src.total - s.bytes))
    (ok : DcqcnWitness.tick t src s step row = .ok next) :
    let r := (pacing src).at s.rate
    let out := r.tick (bucket s)
    let nxt := r.after t.run.stop step.row.event.key.time out.1
    bucket next = out.1 ∧ step.row.enqueued = (if out.2 then [s.nextPayload] else []) ∧
      next.nextTime = nxt.time ∧ next.status = statusName nxt.status ∧
      row.frozen = !DcqcnHostSpec.pending nxt := by
  have evidence := (reference_tick t src s step row next).mp ok
  obtain ⟨same, time, status, frozen⟩ := fields evidence
  obtain ⟨tickEq, nextEq, statusEq⟩ :=
    result_fields src s step.row.event.key.time t.run.stop den positive
  dsimp only
  rw [tickEq]
  refine ⟨same, by simpa using evidence.1, time.trans nextEq.symm, status.trans statusEq.symm, ?_⟩
  rw [frozen]
  have shown := status.trans statusEq.symm
  unfold DcqcnWitness.armed
  rw [shown]
  unfold DcqcnHostSpec.pending
  generalize (SourceSpec.Rate.after _ _ _ _).status = st
  cases st <;> rfl

end DcqcnProof.Wire
