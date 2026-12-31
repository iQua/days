import Proof.Dispatch.OnSpec.NsccSource
import Proof.Dispatch.OnSpec.NsccTimer
import Proof.Dispatch.OnSpec.NsccService

/-! # The NSCC history across each host call -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem replies {hpcc : Bool} (remote : a.kind = .RemoteArrival)
    (does : hostReplies hpcc run.values.content run.values.carried .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, rfl, _⟩ := does; exact c.quiet
  | tcpData => exact c.tcpData does loc
  | tcpAck => exact c.ack does loc
  | sackAck => exact c.sackAck does loc
  | header => exact c.header remote does
  | roceData => exact c.roceData does loc
  | plainFeedback => exact c.feedback remote does
  | roceFeedback =>
    exact c.answers remote (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote) .inl does) loc
  | selectiveData => exact c.data remote does loc
  | selectiveFeedback =>
    exact c.answers remote (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote)
      (.inr ∘ .inl) does) loc
  | hpccData => exact c.hpccData does.2 loc
  | hpccFeedback =>
    exact c.answers remote (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote)
      (.inr ∘ .inr ∘ .inl) does.2) loc
  | pause | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact c.quiet
  | notice => exact c.notice does loc

theorem common {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (covers : AllFound input.privateState.rest) (on : selectiveOn run.net = true)
    (early : run.net.stop_time_ns.val ≤ NsccProof.maxTimeNs)
    (call : bodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  cases arm with
  | HostTxReady | SwitchTxReady => exact c.wakes unwritten preserves_plain on early (by rw [writing_none]; exact call)
  | HostTxComplete | SwitchTxComplete => exact c.completes call
  | HostPacketArrival =>
    obtain ⟨pr, q, busy, marks, _, _, plan, call⟩ := call
    have arrives : a.kind = .PacketArrival := kind_injective (congrArg Prod.snd call.branch).symm
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call)
      (c.injects machine mapped covers arrives call.does)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.inr call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) (c.tcpTimeout call.does)
  | HostRemoteArrival =>
    obtain ⟨⟨pr, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (answered_follows call) (c.replies call.remote call.does)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ := call
      exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) follows (c.departs does)
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.inl call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call)
        (c.paces (kind_injective (congrArg Prod.snd call.branch).symm) call.does)
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end AtCall

end DispatchProof.OnSpec.Nscc
