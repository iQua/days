import Proof.Dispatch.HostChoice
import Proof.Tcp.Arrival

/-! # How `host_remote_arrival` reaches the two TCP handlers

A TCP segment goes to the data handler of its flow's target, an acknowledgment to the
feedback handler of its flow's source. The flow says whether DCTCP is on. This holds with
and without selective RoCE in the run. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The profile check names the endpoint of the flow and gives its DCTCP flag. -/
private theorem profiled {node endpoint : event.NodeId} {flow : event.FlowId} {dctcp echo : Bool}
    (run : scalar.tcp.arrival_profile node endpoint flow dctcp = ok (.Ok echo)) : node = endpoint ∧ echo = dctcp := by
  rw [TcpProof.Host.arrival_profile] at run
  split at run
  · rename_i eq; cases same run; exact ⟨eq, rfl⟩
  · simp at run

macro "tcp_route" run:ident kind:ident : tactic => `(tactic| (
  simp only [$kind:ident] at $run:ident
  obtain ⟨r, profile, onward⟩ := bound $run
  cases r with
  | Err e => simp at onward
  | Ok echo =>
  obtain ⟨here, same'⟩ := profiled profile
  refine ⟨_, by assumption, here, ?_⟩
  rw [← same']
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at onward
  split at onward
  · rename_i on; rw [on]; exact onward
  · rename_i off; rw [Bool.eq_false_iff.mpr off]; exact onward))

/-- **A TCP segment runs the data handler of its target.** -/
theorem tcp_data_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpDataHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpData header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ flow, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧ node.id = flow.target ∧
      scalar.host.TransitionState.host_tcp_data_arrival SPRAY flow.dctcp x node a e.descriptor header blank =
        ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [kind] at selective
    cases same selective
    simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [bind_ok] at run
    unfold scalar.TransitionState.flow at look
    tcp_route run kind
  · obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [bind_ok] at run
    unfold scalar.TransitionState.flow at look
    tcp_route run kind

/-- **An acknowledgment runs the feedback handler of its source.** -/
theorem tcp_ack_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpAckHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpAck header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ flow, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧ node.id = flow.source ∧
      scalar.host.TransitionState.host_tcp_ack_arrival SPRAY flow.dctcp x node a e.descriptor header blank =
        ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [kind] at selective
    cases same selective
    simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [bind_ok] at run
    unfold scalar.TransitionState.flow at look
    tcp_route run kind
  · obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [bind_ok] at run
    unfold scalar.TransitionState.flow at look
    tcp_route run kind

end DispatchProof.HostArm
