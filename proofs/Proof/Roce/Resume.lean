import Proof.Roce.Pacer

namespace RoceProof

open PfcControl.Grid (senderConfig status pacer pacerFor senderState restart_time_refines limit)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- Pacing may edit only the status and time of the resident token. -/
def retimed (g j : FlowGeneratorState) : Prop :=
  j = {g with next_emission := {g.next_emission with
    status := j.next_emission.status, departure_time_ns := j.next_emission.departure_time_ns}}

/-- The reference keeps the queried time even beyond the stop time. The host
    returns a tick only if it should actually enqueue one. -/
structure RestartMatches (g : FlowGeneratorState) (r : RoceGenerator) (stop : U64)
    (expected : SenderState × Option Nat) (tick : Option U64)
    (g' : FlowGeneratorState) (r' : RoceGenerator) : Prop where
  state : senderState g' r' = expected.1
  scheduled : tick.map UScalar.val = expected.2.filter (· ≤ stop.val)
  config : senderConfig r' = senderConfig r
  rate : r'.controller.current_rate_bps = r.controller.current_rate_bps
  acknowledged : r'.snd_una = r.snd_una
  emitted : g'.bytes_emitted = g.bytes_emitted
  domain : armedDomain r' ↔ armedDomain r
  writes : retimed g g'
  control : r'.controller = r.controller
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  deadline : r'.rto_deadline_ns = r.rto_deadline_ns

theorem RestartMatches.settle_sender {g g' : FlowGeneratorState} {r r' : RoceGenerator}
    {stop : U64} {out : SenderState × Option Nat} {tick : Option U64}
    (m : RestartMatches g r stop out tick g' r')
    (ha : armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ t, scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      senderState t r' =
        settle (senderConfig r) r.controller.current_rate_bps.val out.1 out.1.status ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      t.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  have hd : settleDomain r' := fun _ _ => m.domain.mpr ha
  have ho' : r'.snd_una.val ≤ g'.bytes_emitted.val := by rw [m.acknowledged, m.emitted]; exact ho
  obtain ⟨t, he, hs, hc, hu⟩ := settle_sender_refines g' r' hd ho'
  rw [m.acknowledged, m.emitted] at hc hu
  refine ⟨t, he, ?_, hc, hu⟩
  rw [hs, m.config, m.rate, show status g'.next_emission.status = (senderState g' r').status
    by rfl, m.state]

theorem restart_blocked_iff (g : FlowGeneratorState) (r : RoceGenerator) :
    ((senderState g r).pacer = .armed ||
      (senderState g r).nextPsn ≥ (senderConfig r).totalBytes ||
      (senderState g r).sndUna ≥ (senderConfig r).totalBytes) = true ↔ ¬canRestart r := by
  simp only [senderState, senderConfig, canRestart, Bool.or_eq_true, decide_eq_true_eq,
    pacerFor_armed]
  cases r.pacer_armed <;> simp
  omega

theorem restart_grid_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (feedback : Bool) (hm : feedback = false ∨ r.window_parked = false) (h : gridFits r now) :
    let expected := restart (senderConfig r) now.val (decide (gridTick r now ≤ stop.val))
      false (senderState g r)
    ∃ tick g' r', scalar.restart_roce_pacer g r now stop feedback = ok (.Ok tick, g', r') ∧
      r'.window_parked = false ∧ RestartMatches g r stop expected tick g' r' := by
  by_cases start : canRestart r
  · obtain ⟨hi, ht⟩ := h start
    obtain ⟨t, he, hv⟩ := restart_time_refines r now hi
    change t.map UScalar.val = limit (gridTick r now) at hv
    rw [limit, show PfcControl.maxWord = maxU64 by rfl, ite_eq_left ht] at hv
    obtain ⟨tick, rfl, vt⟩ := Option.map_eq_some_iff.mp hv
    have run := pacer_grid g r now stop feedback start hm (some tick) he
    simp only [restart, restart_blocked_iff, start, not_true_eq_false, Bool.false_eq_true,
      ite_false, decide_eq_true_eq]
    by_cases withinStop : gridTick r now ≤ stop.val
    · simp only [atTick, vt, withinStop, ite_true] at run ⊢
      refine ⟨_, _, _, run, rfl, ⟨?_, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩⟩
      · simp [senderState, timed, pacerFor, vt, gridTick]
        rfl
      · simp [gridTick] at vt withinStop
        simp [senderState, vt, withinStop, Option.filter]
    · simp only [atTick, vt, withinStop, ite_false] at run ⊢
      refine ⟨_, _, _, run, rfl, ⟨?_, ?_, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩⟩
      · simp [senderState, timed, updateStatus, pacerFor, start.1, status, vt, gridTick]
        rfl
      · unfold gridTick at withinStop
        simp [senderState, withinStop, Option.filter]
  · refine ⟨_, _, _, pacer_idle g r now stop feedback start, rfl, ?_⟩
    simp only [restart, restart_blocked_iff, start]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩

/-- The ordinary restart and settlement after a host link release,
    at the rate supplied by the current controller. -/
theorem resume_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : gridFits r now) (ha : armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    let expected := onResume (senderConfig r) r.controller.current_rate_bps.val now.val
      (decide (gridTick r now ≤ stop.val)) (senderState g r)
    ∃ tick g' r' t, scalar.restart_roce_pacer g r now stop false = ok (.Ok tick, g', r') ∧
      scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      senderState t r' = expected.state ∧ expected.emission = none ∧
      tick.map UScalar.val = expected.stopQuery.filter (· ≤ stop.val) ∧
      r'.window_parked = false ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      t.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  obtain ⟨tick, g', r', hr, hp, hv⟩ := restart_grid_refines g r now stop false (.inl rfl) h
  obtain ⟨t, he, hs, hc, hu⟩ := hv.settle_sender ha ho
  exact ⟨tick, g', r', t, hr, he, hs, rfl, hv.scheduled, hp, hc, hu⟩

end RoceProof
