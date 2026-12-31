import Proof.Dispatch.OnSpec.NsccFalcon

/-! # NSCC in the presence of Swift receivers -/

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
private theorem swift_only {node : event.NodeId} {nodes stop received received' seq seq' sourced sourced' : U64}
    {parent : event.Event} {packet made : image.PacketDescriptor} {header : image.SwiftDataHeader}
    {full idle pending pending' : Bool} {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node nodes parent packet header stop full r received seq sourced idle
      pending = ok (.Ok out, r', received', seq', sourced', pending')) (reply : out.reply = some made) :
    ¬Watched made.kind := by
  have all : Sizes.Holds (scalar.swift.receive_data node nodes parent packet header stop full r received seq
      sourced idle pending) fun res => ∀ out made, res.1 = .Ok out → out.reply = some made → ¬Watched made.kind := by
    unfold scalar.swift.receive_data
    unwind
    all_goals intro out made eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq; cases has
         have made' := ‹scalar.swift.feedback_packet _ _ _ _ _ = ok _›
         unfold scalar.swift.feedback_packet at made'
         split at made' <;> (cases Completion.same made'; simp [Watched]))
  exact all _ run _ _ rfl reply

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem withSwift (remote : a.kind = .RemoteArrival)
    (does : arrivalsOf run .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, _, does⟩ := does
  have data : swiftDataReplies run.values.content .host input a plan timer →
      MovedTo run p u h id slot a plan.rest plan.waiting := by
    rintro ⟨_, _, _, _, _, _, _, _, out, _, _, _, _, _, _, _, _, _, _, _, step, rfl, _⟩
    refine c.unchanged rfl rfl rfl (c.waiting.answered ?_)
    intro d wake made
    obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
    cases same'
    exact fun _ => irrelevant (swift_only step reply)
  have pairs : pairReplies run.values.content run.values.carried swiftHears .host input a plan timer →
      MovedTo run p u h id slot a plan.rest plan.waiting := fun d =>
    c.answers remote (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote)
      (.inr ∘ .inr ∘ .inr) d) loc
  have rest : hostReplies false run.values.content run.values.carried .host input a plan timer →
      MovedTo run p u h id slot a plan.rest plan.waiting := fun d => c.replies remote d loc
  cases kind : packet.kind <;> rw [kind] at does <;> first | exact data does | exact pairs does | exact rest does | exact c.falcon_replies does loc

theorem swift {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (covers : AllFound input.privateState.rest) (on : selectiveOn run.net = true)
    (early : run.net.stop_time_ns.val ≤ NsccProof.maxTimeNs)
    (call : swiftBodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  cases arm with
  | HostTxReady => exact c.wakes stamped_writes preserves_swift on early call
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact c.falcon_alarm call
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.inr call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) (c.tcpTimeout call.does)
  | HostRemoteArrival =>
    obtain ⟨⟨pr, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (answered_follows call) (c.withSwift call.remote call.does)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ := call
      exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) follows (c.departs does)
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact c.falcon_alarm call
      · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) fun _ => c.falcon_ack call.does
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.inl call)
    · refine c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) fun loc => ?_
      obtain ⟨own, b, mark, does, rfl⟩ := call.does
      cases does with
      | sender does =>
        exact c.paces (kind_injective (congrArg Prod.snd call.branch).symm) ⟨own, b, mark, does, rfl⟩ loc
      | drain _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
        exact c.unchanged rfl rfl rfl c.waiting
  | SwitchTxReady => exact c.common (arm := .SwitchTxReady) machine mapped covers on early call
  | HostTxComplete => exact c.common (arm := .HostTxComplete) machine mapped covers on early call
  | SwitchTxComplete => exact c.common (arm := .SwitchTxComplete) machine mapped covers on early call
  | HostPacketArrival => exact c.common (arm := .HostPacketArrival) machine mapped covers on early call
  | SwitchRemoteArrival => exact c.common (arm := .SwitchRemoteArrival) machine mapped covers on early call

end AtCall

end DispatchProof.OnSpec.Nscc
