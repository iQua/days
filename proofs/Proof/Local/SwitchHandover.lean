import Proof.Local.Handover
import Proof.Local.SwitchReady

/-! # The start of a transmission at a switch: the SACK blocks of the packet move to the next LP last

The serial engine moves the blocks of a reply with SACK in the call that starts its transmission, before the switch writes its telemetry and takes
its sequence numbers. A worker sends the blocks with the event. As at a host ([Handover.lean](Handover.lean)), the serial engine could also move the
blocks last: a serial start is a start that keeps the blocks, and then a handover of the blocks. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.HostArm.SackTable (carries Pass)

/-! ## The start in short -/

/-- The end of a start: the switch records the service, moves the SACK blocks of the packet, sends the packet, and schedules the events. -/
def closes (HPCC TRIM : Bool) (x : State) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) (packet : Packet) (target : core.result.Result event.NodeId scalar.ExecutionError)
    (plan : Option scalar.PfcFramePlan) (transition : Option mechanism_trace.PfcThresholdTransitionRecord) (row : Option mechanism_trace.MechanismTransitionRecord)
    (children : alloc.vec.Vec event.Event) (out : Option Outgoing) (bit : Bool) : Result (core.result.Result Bool scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing) := do
  let (r2, self2) ←
    scalar.switch.TransitionState.observe_service x node
      parent port.queue_slot packet transition row
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if TRIM
    then
      let (pk, b1) ← ok (packet.kind, carries packet.kind)
      if b1
      then
        let (r3, self3) ←
          scalar.sack.TransitionState.forward_sack self2 node
            target packet.id
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r4, self4, hpcc_outbound1) ←
            scalar.switch.TransitionState.launch HPCC self3 node
              parent port
              { packet with kind := pk } target
              out
          let cf4 ←
            core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r5, self5, children1) ←
              scalar.switch.TransitionState.publish_switch_children
                self4 port.state_slot parent plan val2 children
            let cf5 ←
              core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok bit, self5, children1,
                hpcc_outbound1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Bool (core.convert.FromSame
                  scalar.ExecutionError) residual
              ok (r6, self5, children1, hpcc_outbound1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame
                scalar.ExecutionError) residual
            ok (r5, self4, children, hpcc_outbound1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError)
              residual
          ok (r4, self3, children, out)
      else
        let (r3, self3, hpcc_outbound1) ←
          scalar.switch.TransitionState.launch HPCC self2 node
            parent port
            { packet with kind := pk } target out
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r4, self4, children1) ←
            scalar.switch.TransitionState.publish_switch_children
              self3 port.state_slot parent plan val2 children
          let cf4 ←
            core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok bit, self4, children1,
              hpcc_outbound1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Bool (core.convert.FromSame
                scalar.ExecutionError) residual
            ok (r5, self4, children1, hpcc_outbound1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError)
              residual
          ok (r4, self3, children, hpcc_outbound1)
    else
      let (r3, self3, hpcc_outbound1) ←
        scalar.switch.TransitionState.launch HPCC self2 node
          parent port
          packet target out
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r4, self4, children1) ←
          scalar.switch.TransitionState.publish_switch_children
            self3 port.state_slot parent plan val2 children
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok bit, self4, children1,
            hpcc_outbound1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError)
              residual
          ok (r5, self4, children1, hpcc_outbound1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError)
            residual
        ok (r4, self3, children, hpcc_outbound1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Bool (core.convert.FromSame scalar.ExecutionError)
        residual
    ok (r3, self2, children, out)

/-- The same end, but the SACK blocks stay where they are. -/
def closing (HPCC : Bool) (x : State) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) (packet : Packet) (target : core.result.Result event.NodeId scalar.ExecutionError)
    (plan : Option scalar.PfcFramePlan) (transition : Option mechanism_trace.PfcThresholdTransitionRecord) (row : Option mechanism_trace.MechanismTransitionRecord)
    (children : alloc.vec.Vec event.Event) (out : Option Outgoing) (bit : Bool) : Result (core.result.Result Bool scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing) := do
  let (r2, self2) ←
    scalar.switch.TransitionState.observe_service x node
      parent port.queue_slot packet transition row
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, self3, hpcc_outbound1) ←
      scalar.switch.TransitionState.launch HPCC self2 node
        parent port
        packet target out
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let (r4, self4, children1) ←
        scalar.switch.TransitionState.publish_switch_children
          self3 port.state_slot parent plan val2 children
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok bit, self4, children1,
          hpcc_outbound1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError)
            residual
        ok (r5, self4, children1, hpcc_outbound1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame scalar.ExecutionError)
          residual
      ok (r4, self3, children, hpcc_outbound1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Bool (core.convert.FromSame scalar.ExecutionError)
        residual
    ok (r3, self2, children, out)

/-- `switch_tx_ready_with` in short: a port with credits has its own rule. Every other port serves a packet, a port may mark it at departure, and `tail` ends the start. -/
def switchOf (tail : State → Node → event.Event → scalar.switch.SwitchPort → Packet → core.result.Result event.NodeId scalar.ExecutionError → Option scalar.PfcFramePlan →
      Option mechanism_trace.PfcThresholdTransitionRecord → Option mechanism_trace.MechanismTransitionRecord → alloc.vec.Vec event.Event → Option Outgoing → Bool →
      Result (core.result.Result Bool scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing))
    (HPCC SPRAY TRIM_OR_DEPARTURE : Bool) (self : State) (node : Node) (parent : event.Event) (children : alloc.vec.Vec event.Event) (hpcc_outbound : Option Outgoing) :
    Result (core.result.Result Bool scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing) := do
  let r ← scalar.TransitionState.switch_port self node parent.payload
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (state_slot, queue_slot) := val
    let ss ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        image.SwitchState) self.switch_states state_slot
    let queue ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        image.SwitchQueueState) ss.queues queue_slot
    match queue.egress_link with
    | none =>
      ok (core.result.Result.Err (scalar.ExecutionError.MissingSwitchQueue
        node.id none), self, children, hpcc_outbound)
    | some egress_link =>
      let o ← image.SwitchLinkControl.credit_in HPCC queue.pfc
      let b := core.option.Option.is_some o
      if b
      then
        let (r1, self1, children1, hpcc_outbound1) ←
          scalar.switch.TransitionState.switch_credit_tx_ready HPCC SPRAY self
            node parent { state_slot, queue_slot, egress_link } children
            hpcc_outbound
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok false, self1, children1, hpcc_outbound1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError) residual
          ok (r2, self1, children1, hpcc_outbound1)
      else
        let (r1, self1) ←
          scalar.switch.TransitionState.serve HPCC SPRAY TRIM_OR_DEPARTURE self
            node parent { state_slot, queue_slot, egress_link }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          match val1 with
          | none =>
            ok (core.result.Result.Ok false, self1, children, hpcc_outbound)
          | some sp =>
            let (pfc_plan, pfc_transition) := sp.update
            scalar.TransitionState.debug_assert_switch_queue_aux self1 node
              state_slot queue_slot
            if TRIM_OR_DEPARTURE
            then
              let ss1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  image.SwitchState) self1.switch_states state_slot
              let queue1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  image.SwitchQueueState) ss1.queues queue_slot
              match queue1.drop_mark with
              | model.DropMarkPolicy.TailDrop =>
                tail self1 node parent { state_slot, queue_slot, egress_link } sp.packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound false
              | model.DropMarkPolicy.EcnRamp _ =>
                tail self1 node parent { state_slot, queue_slot, egress_link } sp.packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound false
              | model.DropMarkPolicy.EcnRampAtDeparture policy =>
                let o1 ← image.SwitchQueueState.trim_state queue1
                let b1 := core.option.Option.is_none o1
                if b1
                then
                  let (r2, self2, packet) ←
                    scalar.switch.TransitionState.mark_leaving self1 parent
                      { state_slot, queue_slot, egress_link } sp.packet policy
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    tail self2 node parent { state_slot, queue_slot, egress_link } packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound val2
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Bool (core.convert.FromSame scalar.ExecutionError) residual
                    ok (r3, self2, children, hpcc_outbound)
                else
                  let b2 ← image.PacketKind.is_data sp.packet.kind
                  if b2
                  then
                    let (r2, self2, packet) ←
                      scalar.switch.TransitionState.mark_leaving self1 parent
                        { state_slot, queue_slot, egress_link } sp.packet
                        policy
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      tail self2 node parent { state_slot, queue_slot, egress_link } packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound val2
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r3 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Bool (core.convert.FromSame scalar.ExecutionError) residual
                      ok (r3, self2, children, hpcc_outbound)
                  else
                    tail self1 node parent { state_slot, queue_slot, egress_link } sp.packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound false
            else
              tail self1 node parent { state_slot, queue_slot, egress_link } sp.packet sp.target pfc_plan pfc_transition sp.row children hpcc_outbound false
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError) residual
          ok (r2, self1, children, hpcc_outbound)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Bool (core.convert.FromSame scalar.ExecutionError) residual
    ok (r1, self, children, hpcc_outbound)

theorem rest_same {α β : Type} {m : Result α} {k k' : α → Result β} (h : ∀ a, k a = k' a) : Bind.bind m k = Bind.bind m k' := by rw [funext h]

set_option maxHeartbeats 3200000 in
theorem switches_as {H S C : Bool} {x : State} {n : Node} {parent : event.Event} {children} {out} :
    scalar.switch.TransitionState.switch_tx_ready_with H S C x n parent children out = switchOf (closes H C) H S C x n parent children out := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with switchOf closes
  cases C <;> simp only [kind_sort, bind_ok, if_true, Bool.false_eq_true, if_false, uncurry]
  · rfl
  · apply rest_same; intro r
    apply rest_same; intro cf
    cases cf with
    | Break => rfl
    | Continue val =>
    dsimp only
    apply rest_same; intro ss
    apply rest_same; intro queue
    cases queue.egress_link with
    | none => rfl
    | some egress =>
    dsimp only
    apply rest_same; intro o
    split
    · rfl
    apply rest_same; rintro ⟨r₁, x₁⟩
    apply rest_same; intro cf
    cases cf with
    | Break => rfl
    | Continue served =>
    cases served with
    | none => rfl
    | some sp =>
    dsimp only
    apply rest_same; intro _
    apply rest_same; intro ss
    apply rest_same; intro queue
    cases queue.drop_mark with
    | TailDrop => rfl
    | EcnRamp => rfl
    | EcnRampAtDeparture policy =>
    dsimp only
    apply rest_same; intro state
    split
    · apply rest_same; rintro ⟨r₂, x₂, p⟩
      apply rest_same; intro cf
      cases cf <;> dsimp only <;> rfl
    · apply rest_same; intro data
      split
      · apply rest_same; rintro ⟨r₂, x₂, p⟩
        apply rest_same; intro cf
        cases cf <;> dsimp only <;> rfl
      · rfl

/-- In a run without SACK, or for a packet that brings no blocks, the two ends are the same. -/
theorem closes_plain {H C : Bool} {x : State} {n parent port packet target plan transition row children out bit} (free : C = true → carries packet.kind = false) :
    closes H C x n parent port packet target plan transition row children out bit = closing H x n parent port packet target plan transition row children out bit := by
  unfold closes closing
  cases C
  · rfl
  · simp only [free rfl, bind_ok, if_true, Bool.false_eq_true, if_false, uncurry]

end LocalProof
