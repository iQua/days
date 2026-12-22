import Proof.Roce.Expiry
import Proof.Roce.Install
import Proof.Pfc.HostRoleObservation

/-! The host timeout branch advances the controller only after the live
test. There is no window-clocked restart on a loss timeout. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState senderView)
open PfcControl.HostRole (Advanced expected phase_one_refines)
open PfcControl.Host (WhenDue)

def controlled (r : RoceGenerator) (d : DcqcnController) : RoceGenerator :=
  {r with controller := d}

theorem same_config (r : RoceGenerator) (d : DcqcnController)
    (fixed : d.config = r.controller.config) : senderConfig (controlled r d) = senderConfig r := by
  simp [controlled, senderConfig, fixed]

def withinGrid (r : RoceGenerator) (now stop : U64) :=
  decide (gridTick r now ≤ stop.val)

theorem alarm_stop (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :
    RoceSpec.consistentStop stop.val (withinGrid r now stop) (alarm g r now stop) := by
  intro t ht
  simp only [alarm, onTimeout, restart, Bool.false_eq_true, ite_false] at ht
  split_ifs at ht <;> simp at ht
  all_goals
    subst t
    change decide (gridTick r now ≤ stop.val) = true ↔ gridTick r now ≤ stop.val
    exact decide_eq_true_iff

theorem timeout_response {g j : FlowGeneratorState} {r a : RoceGenerator} {parent : Event}
    {ctrl : DcqcnController} {d stop : U64} {tick : Option U64}
    (step : Expired g (controlled r ctrl) parent.key.time_ns stop j a d tick)
    (fixed : ctrl.config = r.controller.config) (maximum : variableOk r)
    (outstanding : r.snd_una.val < g.bytes_emitted.val) :
    Response parent none g j r a (withinGrid r parent.key.time_ns stop) := by
  have same := same_config r ctrl fixed
  have cfg := step.config.trans same
  have view : responseView j a = (expected parent none g r a
      (withinGrid r parent.key.time_ns stop)).1 := by
    rw [step.view, alarm, same]
    simp only [expected, PfcControl.HostRole.interpretation, PfcControl.HostRole.Response.outcome,
      step.control]
    rfl
  refine ⟨transport_of_view (writes_retimed step.frame) cfg view step.clear,
    ?_, fun h => ?_, view, cfg, step.token⟩
  · rw [step.una, step.frame]
    exact outstanding.le
  · have var : a.variable_window = r.variable_window := congrArg SenderConfig.variableWindow cfg
    have mx : a.controller.config.maximum_rate_bps.val = r.controller.config.maximum_rate_bps.val :=
      congrArg SenderConfig.maximumRateBps cfg
    rw [mx]
    exact maximum (var.symm.trans h)

theorem timeout_children {g j : FlowGeneratorState} {r a : RoceGenerator} {parent : Event}
    {d stop : U64} {tick : Option U64} (step : Expired g r parent.key.time_ns stop j a d tick)
    (seq : U64) (children : Children) :
    qp.timers parent.target parent parent.payload tick (some d) seq children =
      emitAll parent parent.target parent.payload seq children
        (RoceSpec.children ((alarm g r parent.key.time_ns stop).stopQuery.filter (· ≤ stop.val))
          (some (parent.key.time_ns.val + r.rto_ns.val))) := by
  rw [timers_refines, step.tickTime, Option.map_some, step.deadlineTime]

/-- The live branch, from the snapshot through the renewal to the
ordinary response consumed by both variants of pfc::host::respond. -/
theorem host_timeout_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (parent : Event) (stop : U64) (full : Bool)
    (live : qp.live_timeout g r parent = ok true)
    (period : 0 < r.pacer.pacing_interval_ns.val) (maximum : variableOk r)
    (valid : WhenDue r.controller (LeanGuard.Days.Dcqcn.later parent.key.time_ns.val 1))
    (fits : timeoutFits r parent.key.time_ns) :
    ∃ before advance ctrl d tick j a,
      pfc.host.snapshot full g r = ok (if full then some before else none) ∧
      senderView before = senderState g r ∧
      pfc.host.phase_one parent g.flow full false r.controller = ok (advance, ctrl) ∧
      Advanced parent g.flow full false r.controller ctrl advance ∧
      qp.timeout g (controlled r ctrl) g.flow parent.key.time_ns stop = ok (.Ok (d, tick), j, a) ∧
      Expired g (controlled r ctrl) parent.key.time_ns stop j a d tick ∧
      a.pacing_timer_payload = parent.payload ∧
      Response parent none g j r a (withinGrid r parent.key.time_ns stop) := by
  rw [live_timeout_refines, ok.injEq, expires_iff] at live
  obtain ⟨before, snapshot, view⟩ := PfcControl.HostRole.snapshot_refines full g r
  obtain ⟨ctrl, advance, phase, applied⟩ :=
    phase_one_refines parent g.flow full false r.controller (fun _ => valid)
  obtain ⟨d, tick, j, a, run, step⟩ :=
    timeout_refines g (controlled r ctrl) parent.key.time_ns stop period fits
  exact ⟨before, advance, ctrl, d, tick, j, a, snapshot, view, phase, applied, run, step,
    step.token.trans live.1, timeout_response step applied.1 maximum live.2.2.1⟩

end RoceProof
