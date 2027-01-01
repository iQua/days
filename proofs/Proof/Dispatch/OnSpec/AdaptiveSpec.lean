import Proof.Adaptive.ChoiceSpec

/-! # The switch arrival calls the choice before any queue operation -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime AdaptiveProof

/-- This equation holds for every result of the subsequent handler, including
a drop or trim. No assumption on admission, queue capacity or marks. -/
def BeforeClaim : Prop :=
  ∀ {a ep ports rank hop} (hpcc trim : Bool) (parent : event.Event)
    (children : alloc.vec.Vec event.Event) (out : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)),
    Comparing a ep ports rank hop → parent.payload = a.id →
    ∃ y, Chosen a ep ports rank hop y ∧
      scalar.TransitionState.dispatch_selected hpcc true trim a.x a.node .SwitchRemoteArrival
        parent children out = (do
          let (r, z, pending) ← scalar.switch.TransitionState.switch_remote_arrival
            hpcc true trim y a.node parent children
          ok (r, z, pending, out))

/-- Every newly constructed reply starts a separate route. -/
def ReplyClaim : Prop :=
  ∀ {x : State} {plan : spray.SprayImage} (id : event.PayloadId),
    x.image.spray = some plan → plan.config.mode = .Adaptive →
    scalar.host.TransitionState.echoed_choice true x id = ok (some 0#u32)

/-- The sender assigns zero to a fresh, routed payload. No epoch or
ordinal is consumed. Existing choices are covered by PlbProof.injection_keeps. -/
def InjectionClaim : Prop :=
  ∀ {x : State} {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}
    {flow : event.FlowId} {sf : spray.SprayFlowState} {cache write} (id : event.PayloadId) (now : U64),
    x.image.spray = some plan → plan.config.mode = .Adaptive → x.spray = some runtime →
    StoreProof.StoreInv entryId runtime.packets → StoreProof.Room runtime.packets →
    StoreProof.storeMap entryId runtime.packets id.val = none →
    runtime.flows.flow_mut flow = ok (some (sf, cache), write) →
    sf.plb = none → sf.src_slot ≠ sf.dst_slot →
    SprayProof.ParamsMatch plan.fabric.kind plan.fabric.param_a plan.fabric.param_b →
    sf.src_slot.val < plan.fabric.host_switch.length → sf.dst_slot.val < plan.fabric.host_switch.length →
    ∃ packets, StoreProof.StoreInv entryId packets ∧
      StoreProof.storeMap entryId packets =
        (StoreProof.storeMap entryId runtime.packets).put id.val { payload := id, value := 0#u32 } ∧
      x.spray_commit_injection flow id now = ok (.Ok (), { x with
        spray := some { runtime with packets, flows := write (some (sf, cache)) } })

/-- A drop may retire the payload and its rank. It leaves the decision
of this and every other switch intact. HPCC is excluded by the plan. -/
def DropClaim : Prop :=
  ∀ {PORTS : Bool} {x y : State} {slot q : Usize} {pkt : image.PacketDescriptor},
    scalar.switch.TransitionState.drop_arrival false true PORTS x slot q pkt = ok (.Ok (), y) →
    y.spray.map (·.switches) = x.spray.map (·.switches)

end DispatchProof.OnSpec.Adaptive
