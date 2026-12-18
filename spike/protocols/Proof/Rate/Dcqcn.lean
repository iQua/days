import Proof.Rate.Tick

namespace RateProof
open Aeneas Aeneas.Std Result RustRate LeanGuard.Days Semantics Transport
open private DcqcnWitness.pacer DcqcnWitness.tick DcqcnWitness.armed DcqcnWitness.checkTimer
  from LeanGuard.Days.DcqcnWitness

def witnessStatus : Rate.Status → String
  | .scheduled => "scheduled"
  | .blocked => "blocked"
  | .finished => "finished"
  | .stopped => "stopped"

/-- When the tick remains live, Scalar uses the DCQCN prediction helper at
    scalar.rs:5157. Both terminal cases use a fixed status at :5172–5176. -/
def writesStatus (r : image.RateGenerator) (sent balance time stop : Nat) (text : String) : Prop :=
  ∃ s, (if r.total_bytes.val ≤ sent then s = image.GeneratorStatus.Finished
        else if stop < time then s = .Stopped
        else ∃ b : U128, b.val = balance ∧
          ∃ n : U64, n.val = nextSize r sent ∧
            scalar.dcqcn_tick_status { r with credit_quanta := b } n = ok s) ∧
    ∃ h, mechanism_trace.status s = ok (toStr text h)

theorem dcqcn_status_refines (r : image.RateGenerator) (sent balance now stop time : Nat)
    (v : Rate.Status) (den : r.rate_denominator.val = 1)
    (run : settles r sent balance now stop time v) :
    writesStatus r sent balance time stop (witnessStatus v) := by
  have bytes (s : image.GeneratorStatus) (hv : label s v) :
      ∃ h, mechanism_trace.status s = ok (toStr (witnessStatus v) h) := by
    rw [(label_iff s v).mp hv]
    rw [show witnessStatus (statusValue s) = statusName s from by cases s <;> rfl]
    exact (status_label_refines s).1
  unfold settles at run
  unfold writesStatus
  split at run
  · rename_i done
    simp only [done, ite_true]
    exact ⟨.Finished, rfl, bytes _ run.2⟩
  · rename_i live
    obtain ⟨_, _, t, _, rfl, choice⟩ := run
    simp only [live, ite_false]
    split at choice
    · rename_i past
      simp only [past, ite_true]
      exact ⟨.Stopped, rfl, bytes _ choice⟩
    · rename_i active
      simp only [active, ite_false]
      obtain ⟨_, fits, hv⟩ := (predicts_iff r sent balance v).mp choice
      obtain ⟨b, hb, n, hn, _⟩ := choice
      let raw : image.GeneratorStatus :=
        if price r (nextSize r sent) ≤ balance + earned r then .Scheduled else .Blocked
      refine ⟨raw, ⟨b, hb, n, hn, ?_⟩, bytes raw ?_⟩
      · rw [status_exact]
        have amount : credit {r with credit_quanta := b} = balance + earned r := by
          simp only [credit, hb]; rfl
        have cost : n.val * 8 * 1000000000 = price r (nextSize r sent) := by
          simp [price, Rate.packetCost, state, den, hn]
        simp only [amount, cost, fits, true_and, raw]
      · rw [label_iff, hv]
        unfold raw
        split <;> rfl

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

private theorem require_sender (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String Sender) (next : Sender) :
    (LeanGuard.Shared.require line c msg >>= k) = .ok next ↔ c ∧ k () = .ok next := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem checked_sender (m : Except String Unit) (k : Unit → Except String Sender)
    (next : Sender) :
    (m >>= k) = .ok next ↔ m = .ok () ∧ k () = .ok next := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem reference_tick (t : Trace) (src : Source) (s : Sender)
    (step : Step) (row : DcqcnEventLog.Row) (next : Sender) :
    let tick := Rate.tick (DcqcnWitness.pacer src s) (min src.size (src.total - s.bytes))
      step.row.event.key.time t.run.stop
    DcqcnWitness.tick t src s step row = .ok next ↔
      evidence t src s step row tick.emittedBytes
        (updated s tick.emittedBytes tick.state.emittedBytes tick.state.creditQuanta
          (tick.nextTimeNs.getD step.row.event.key.time) tick.nextStatus) next := by
  simp only [DcqcnWitness.tick, evidence, require_sender, beq_iff_eq]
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
    simp only [require_sender, List.isEmpty_iff, Pure.pure, Except.pure, Except.ok.injEq]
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

private theorem evidence_fields {t : Trace} {src : Source} {s : Sender} {step : Step}
    {row : DcqcnEventLog.Row} {emitted : Nat} {after next : Sender}
    (h : evidence t src s step row emitted after next) :
    next.bytes = after.bytes ∧ next.credit = after.credit ∧ next.nextTime = after.nextTime ∧
      next.status = after.status := by
  have h' := h.2.2
  split at h'
  · rw [h'.2]; simp
  · obtain ⟨_, _, rfl, _⟩ := h'
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- This equivalence includes rejection. The caller supplies matching pacer
    state with the controller-selected rate, packet size and unit denominator. -/
theorem dcqcn_witness_iff (r : image.RateGenerator) (n : U64) (t : Trace)
    (src : Source) (s : Sender) (step : Step) (row : DcqcnEventLog.Row) (next : Sender)
    (pacer : DcqcnWitness.pacer src s = state r s.bytes)
    (size : n.val = min src.size (src.total - s.bytes)) (den : r.rate_denominator.val = 1) :
    let now := step.row.event.key.time
    DcqcnWitness.tick t src s step row = .ok next ∧ chargeFits r n ∧
        scheduleFits r next.bytes next.credit now t.run.stop ↔
      ∃ emitted v,
        runTick r n s.bytes now t.run.stop emitted next.bytes next.credit next.nextTime v ∧
        writesStatus r next.bytes next.credit next.nextTime t.run.stop next.status ∧
        evidence t src s step row emitted
          (updated s emitted next.bytes next.credit next.nextTime v) next := by
  dsimp only
  have check := reference_tick t src s step row next
  dsimp only at check
  rw [pacer, ← size] at check
  let now := step.row.event.key.time
  let result := Rate.tick (state r s.bytes) n.val now t.run.stop
  constructor
  · rintro ⟨passed, hc, hs⟩
    have ev := check.mp passed
    obtain ⟨bytes, balance, time, status⟩ := evidence_fields ev
    simp only [updated] at bytes balance time status
    have run : runTick r n s.bytes now t.run.stop result.emittedBytes
        next.bytes next.credit next.nextTime result.nextStatus :=
      (tick_iff ..).mpr ⟨hc, hs, rfl, bytes, balance, time, rfl⟩
    refine ⟨_, _, run, ?_, ?_⟩
    · rw [status]
      exact dcqcn_status_refines r _ _ now _ _ _ den run.2.2
    · rw [bytes, balance, time]
      exact ev
  · rintro ⟨emitted, v, run, _, ev⟩
    obtain ⟨hc, hs, emit, bytes, balance, time, status⟩ := (tick_iff ..).mp run
    rw [emit, bytes, balance, time, status] at ev
    exact ⟨check.mpr ev, hc, hs⟩

end RateProof
