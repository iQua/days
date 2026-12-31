import Proof.Dispatch.BbrTickArm
import Proof.Dispatch.OnSpec.TcpTimeout

/-! # The departure event of a TCP sender with BBR -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {fabric : SimulationImage (family (Role HostArm.Kept))} {net : RustTime.image.SimulationImage} {a : Raw} {mark : Bool} {seq : U64}
  {id slot : Nat} {h : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-- **A departure event**: the sender of the flow of the packet does the step `.Tick` of its rows, which `BbrProof.Host.tick_spec` relates to
    `BbrSpec.Sender.onTick`. The step queues at most one packet, and can replace the retransmission timer. Then the host cancels the old one. -/
def BbrDeparts (fabric : SimulationImage (family (Role HostArm.Kept))) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ (flow : event.FlowId) (plan : Plan HostArm.Kept) (req : Option scalar.SupersededTimer), flow.val = tokenFlow fabric a ∧
    TcpTimeout.Turns flow .Tick input a plan req ∧ Follows input a mark seq plan res (Model.retired req)

/-- The arm of the departure events does this step. -/
theorem bbr_departs (call : Retimes fabric (SenderTicks fabric) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    BbrDeparts fabric a mark seq input res := by
  obtain ⟨_, r0, ⟨p, q, busy, marks, _, _, plan, call⟩, rfl, _, _⟩ := call
  obtain ⟨flow, own, turn⟩ := call.does
  have F := queued_follows call
  exact ⟨flow, plan, req, own, turn, F.state, F.sends, rfl⟩

/-- **What the step of a departure event did.** -/
theorem _root_.DispatchProof.TcpTimeout.Takes.went {k : HostArm.Kept} (now : Occurs net k) {flow : event.FlowId} {i : stage_index.HostStageSlot}
    {position : Usize} {nodes : U64} {step : scalar.host.bbr.Step} {next : image.HostState}
    (T : TcpTimeout.Takes k a.target a flow .Tick i position nodes step next) :
    ∃ (rows o : BbrProof.Host.Rows) (out : List sack.Segment),
      BbrCall.Went ⟨a.target, nodes, flow, a.key.time_ns⟩ k.state position rows rows.tcp.active_timer rows.table.live 0 none step next o out ∧
      k.state.generators.val[position.val]? = some rows.gen ∧ next.generators = k.state.generators.set position o.gen := by
  obtain ⟨g, t, at', kind⟩ := BbrCall.ran_sender T.steps
  have C := ((TcpCounts.counted_tcp kind).mp (now.counted g (List.mem_of_getElem? at'))).1
  obtain ⟨rows, o, out, rfl, rfl, _, W, _⟩ := BbrCall.tick_went at' (now.named T.index T.finds at') kind C.valid
    (fun e is => (C.timer e is).1) (BbrCall.lone_boarded now.agreed (List.mem_of_getElem? at')) T.steps
  exact ⟨rows, o, out, W, at', by rw [W.left.frame]; rfl⟩

end DispatchProof.OnSpec
