import Proof.Roce.Send
import Proof.Roce.Feedback

/-! The fast fixed-window guard is redundant with the close decision.
A deadline armed on this very send can keep the pacing timer alive. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status pacerFor)

abbrev ScheduleReturn := core.result.Result (GeneratorStatus × Option U64) ExecutionError ×
  FlowGeneratorState × RoceGenerator

def closes (c : SenderConfig) (s : SenderState) (rate due t : Nat) (e : Option Emission) : Bool :=
  e.isSome && windowBound c rate s && !(c.variableWindow && due ≤ t) &&
    s.rtoDeadlineNs != some t

def closeAt (g : FlowGeneratorState) (r : RoceGenerator) (t : U64)
    (e : Option RoceEmission) : Bool :=
  closes (senderConfig r) (senderState g r) r.controller.current_rate_bps.val
    (controllerDue r.controller) t.val (e.map emitted)

def choose (g : FlowGeneratorState) (r : RoceGenerator) (t stop : U64)
    (e : Option RoceEmission) : ScheduleReturn :=
  if t.val ≤ stop.val then
    if closeAt g r t e then (.Ok (.Blocked, none), timed g t, {r with window_parked := true})
    else (.Ok (.Blocked, some t), timed g t, {r with pacer_armed := true})
  else (.Ok (.Stopped, none), timed g t, r)

def variableOk (r : RoceGenerator) : Prop :=
  r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem reschedule_done (g : FlowGeneratorState) (r : RoceGenerator)
    (flow : FlowId) (e : Option RoceEmission) (now stop : U64)
    (done : r.pacer.total_bytes.val ≤ r.next_psn.val) :
    qp.reschedule g r flow e now stop = ok (.Ok (.Blocked, none), g, r) := by
  simp [qp.reschedule, done]

theorem reschedule_overflow (g : FlowGeneratorState) (r : RoceGenerator)
    (flow : FlowId) (e : Option RoceEmission) (now stop : U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (bad : maxU64 < now.val + r.pacer.pacing_interval_ns.val) :
    qp.reschedule g r flow e now stop = ok (.Err (.GeneratorTimeOverflow flow), g, r) := by
  have hd := check_add now r.pacer.pacing_interval_ns
  rw [ite_eq_right (Nat.not_le.mpr bad)] at hd
  simp [qp.reschedule, Nat.not_le.mpr hp, hd]

theorem reschedule_next (g : FlowGeneratorState) (r : RoceGenerator)
    (flow : FlowId) (e : Option RoceEmission) (now stop t : U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (varOk : variableOk r) (live : e.isSome = true → r.snd_una.val < g.bytes_emitted.val)
    (ht : U64.checked_add now r.pacer.pacing_interval_ns = some t) :
    qp.reschedule g r flow e now stop = ok (choose g r t stop e) := by
  simp only [qp.reschedule, ge_iff_le, UScalar.le_equiv, Nat.not_le.mpr hp,
    ite_false, lift, ht, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, gt_iff_lt, UScalar.lt_equiv, choose, timed]
  by_cases stopAt : t.val ≤ stop.val
  · rw [ite_eq_right (Nat.not_lt.mpr stopAt), ite_eq_left stopAt]
    cases e with
    | none => simp [closeAt, closes, core.option.Option.is_some]
    | some e =>
      have hc := closing_refines g r t (boundDomain_pending r varOk hp) (live rfl)
      simp only [core.option.Option.is_some, ite_true, bind_ok,
        saturating_sub, hc, closeAt, closes, Option.map_some, Option.isSome_some,
        Bool.true_and]
      by_cases off : r.window_bytes.val = 0
      · simp [off, windowBound, window, senderConfig]
      by_cases var : r.variable_window = true
      · simp [off, var, branch]
      by_cases block : r.window_bytes.val ≤ r.next_psn.val - r.snd_una.val
      · simp [off, var, block, branch]
      · simp [off, var, block, windowBound, window, senderConfig, senderState]
  · rw [ite_eq_left (Nat.lt_of_not_ge stopAt), ite_eq_right stopAt]

end RoceProof
