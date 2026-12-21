import Proof.Roce.Timeout
import Proof.Roce.Transport

/-! The live-timeout guard reads both identities as well as the time.
A stale event cannot run any part of the rewind. The new deadline and
ordinary restart have independent arithmetic checks. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def expires (g : FlowGeneratorState) (r : RoceGenerator) (parent : Event) : Bool :=
  RoceSpec.liveTimeout (senderState g r) r.pacing_timer_payload.val parent.payload.val
    parent.key.time_ns.val

theorem live_timeout_refines (g : FlowGeneratorState) (r : RoceGenerator) (parent : Event) :
    qp.live_timeout g r parent = ok (expires g r parent) := by
  by_cases off : r.rto_ns.val = 0 <;>
    by_cases live : r.snd_una.val < g.bytes_emitted.val <;>
      simp [qp.live_timeout, expires, RoceSpec.liveTimeout, senderState, off, live,
        PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  split <;> simp_all
  rw [UScalar.eq_equiv]

theorem expires_iff (g : FlowGeneratorState) (r : RoceGenerator) (parent : Event) :
    expires g r parent = true ↔ r.pacing_timer_payload = parent.payload ∧
      r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val ∧
      r.rto_deadline_ns = parent.key.time_ns := by
  simp [expires, RoceSpec.liveTimeout, senderState, UScalar.eq_equiv]

def alarm (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) : SenderResult :=
  onTimeout (senderConfig r) r.controller.current_rate_bps.val now.val
    (decide (gridTick r now ≤ stop.val)) (senderState g r)

def timeoutFits (r : RoceGenerator) (now : U64) : Prop :=
  now.val + r.rto_ns.val ≤ maxU64 ∧
  (r.pacer_armed = false → r.snd_una.val < r.pacer.total_bytes.val → gridTick r now ≤ maxU64)

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem timeout_error (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (period : 0 < r.pacer.pacing_interval_ns.val) (bad : ¬timeoutFits r now) :
    ∃ a, qp.timeout g r g.flow now stop = ok (.Err (.GeneratorTimeOverflow g.flow), g, a) := by
  have hd := check_add now r.rto_ns
  split at hd
  · rename_i room
    obtain ⟨d, hd, _⟩ := hd
    have fail : ¬(r.pacer_armed = false →
        r.snd_una.val < r.pacer.total_bytes.val → gridTick r now ≤ maxU64) :=
      fun ok => bad ⟨room, ok⟩
    obtain ⟨off, hn⟩ := not_imp.mp fail
    obtain ⟨live, late⟩ := not_imp.mp hn
    have restart := pacer_grid_overflow g (rewind r d) now stop false ⟨off, live, live⟩
      (.inl rfl) (fun _ => period) (Nat.lt_of_not_ge late)
    unfold rewind at restart
    simp [qp.timeout, hd, restart]
  · simp [qp.timeout, hd]

structure Expired (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (j : FlowGeneratorState) (a : RoceGenerator) (deadline : U64) (tick : Option U64) : Prop where
  view : responseView j a = (alarm g r now stop).state
  deadlineTime : deadline.val = now.val + r.rto_ns.val
  timer : a.rto_deadline_ns = deadline
  tickTime : tick.map UScalar.val = (alarm g r now stop).stopQuery.filter (· ≤ stop.val)
  clear : a.window_parked = false
  frame : retimed g j
  config : senderConfig a = senderConfig r
  control : a.controller = r.controller
  token : a.pacing_timer_payload = r.pacing_timer_payload
  una : a.snd_una = r.snd_una
  cursor : a.next_psn = r.snd_una

theorem timeout_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (period : 0 < r.pacer.pacing_interval_ns.val) (fits : timeoutFits r now) :
    ∃ d tick j a, qp.timeout g r g.flow now stop = ok (.Ok (d, tick), j, a) ∧
      Expired g r now stop j a d tick := by
  have hd := check_add now r.rto_ns
  rw [ite_eq_left fits.1] at hd
  obtain ⟨d, hd, vd⟩ := hd
  have domain : gridFits (rewind r d) now :=
    fun start => ⟨fun _ => period, fits.2 start.1 start.2.2⟩
  obtain ⟨tick, j, a, run, clear, m⟩ :=
    restart_grid_refines g (rewind r d) now stop false (.inl rfl) domain
  have step := run
  unfold rewind at step
  refine ⟨d, tick, j, a, by simp [qp.timeout, hd, step], ?_, vd, m.deadline, ?_, clear, m.writes,
    m.config, m.control, m.token, m.acknowledged, ?_⟩
  · have h := m.view
    rw [rewind_view g r now d hd] at h
    exact h
  · have h := m.scheduled
    rw [rewind_view g r now d hd] at h
    exact h
  · rw [UScalar.eq_equiv]
    change (senderState j a).nextPsn = _
    rw [m.state]
    simp only [restart, Bool.false_eq_true, ite_false]
    split_ifs <;> rfl

end RoceProof
