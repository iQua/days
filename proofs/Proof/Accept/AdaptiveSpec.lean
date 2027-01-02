import Proof.Adaptive.ChoiceSpec

/-! # Switch memory in a fresh image or a checkpoint -/

namespace AdaptiveProof.Initial

open Aeneas Aeneas.Std Result RustTime

/-- The two translated checks used by validate_spray_image. Its outer
driver also checks wiring, flow rows, live choices and placement. The
adaptive check excludes link credits. PFC uses the normal lane checks. -/
structure Passed (im : image.SimulationImage) (plan : spray.SprayImage) : Prop where
  present : im.spray = some plan
  policy : plan.config.mode = .Adaptive
  basic : validate.spray.plan im plan = ok (.Ok ())
  checked : validate.adaptive.refusal im plan = ok none

/-- The validator can check local consistency at a cut. The preceding
sequence of packets cannot be inferred from the decision count. -/
structure InitialRow (plan : spray.SprayImage) (s : U32) (ss : image.SwitchState)
    (st : adaptive.AdaptiveState) : Prop where
  number : ss.physical_switch.val = s.val
  row : plan.switches.val[s.val]? = some st
  shape : Shape plan.fabric
  valid : s.val < nodes plan.fabric
  consistent : ∀ ports, Consistent (model plan.fabric) ss.arrived_packets.val (asSwitch s ports st)
  fresh : ss.arrived_packets.val = 0 →
    st.memory = none ∧ st.decisions.val = 0 ∧
    asSwitch s (fun _ => AdaptiveSpec.emptyPort) st = AdaptiveSpec.Switch.init s.val

def InitialClaim : Prop :=
  ∀ {im plan} {s : U32} {ss}, Passed im plan →
    im.switch_states.val[s.val]? = some ss →
    plan.switches.val.length = im.switch_states.val.length ∧ ∃ st, InitialRow plan s ss st

/-- Both construction paths carry exactly the validated rows. In a worker
for a switch its slot is zero, regardless of its physical number. -/
def LoadRowsClaim : Prop :=
  (∀ {plan runtime}, scalar.SprayRuntime.for_scalar plan = ok runtime →
    runtime.switches = plan.switches) ∧
  (∀ {im plan n resident runtime st}, scalar.SprayRuntime.for_local im plan n resident = ok runtime →
    n.kind = .Switch → plan.switches.val[n.state_slot.val]? = some st →
    runtime.switches.val = [st])

def OtherClaim : Prop :=
  ∀ {im plan}, validate.adaptive.refusal im plan = ok none →
    plan.config.mode ≠ .Adaptive → plan.switches.val = []

end AdaptiveProof.Initial
