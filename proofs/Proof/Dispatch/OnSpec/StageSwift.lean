import Proof.Dispatch.OnSpec.StageFalcon

/-! # Hosts with stages in a run with Swift

A step of a Swift sender or of a Swift receiver is one of the steps that `HostSteps` has. So a host keeps its state in a run with Swift too
(`swift_steps`). This file says of the calls of such a run which packets they send and queue. `swift_walks` puts this together, and
`resting` then holds for a run with Swift. `StageSwiftWitness` has a compiled image with stages and a Swift sender. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {slot id : Nat} {a : Raw} {input : RoleState Rows .host}
  {h : model.TransitionHandler} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}

/-- **Which packets a step sends on**, in a run with Swift. -/
theorem swift_sent_on {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : swiftBodies r h h n a mark input seq rows req res) : Leaves r input res := by
  cases h with
  | HostTxReady => exact .wakes stamped_writes call
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ := call
      exact .joins call.joins (by rw [call.result, call.wires]; rfl)
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact .alarms call
      · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms call
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact .alarms call
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms call
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostPacketArrival => exact sent_on (h := .HostPacketArrival) call
  | HostTxComplete => exact sent_on (h := .HostTxComplete) call
  | SwitchTxReady => exact sent_on (h := .SwitchTxReady) call
  | SwitchTxComplete => exact sent_on (h := .SwitchTxComplete) call
  | SwitchRemoteArrival => exact sent_on (h := .SwitchRemoteArrival) call

variable {res : TransitionResult Rows .host} {W : event.FlowId → Prop}

/-- The queue after a packet that arrives, in a run with Swift. -/
theorem Adds.swift_replies {label nodes spray} {net : image.SimulationImage} {content : Sent} {carried : Carried} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (awake : Awake W input.privateState.rest)
    (came : ∀ packet, Brings content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow) (tame : Tame W input.privateState.waiting)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (does : swiftReplies content carried (falconAnswers content carried label nodes spray) .host input a plan timer) : Adds W input.privateState.rest plan.rest plan.waiting := by
  obtain ⟨packet, _, does⟩ := does
  have data : swiftDataReplies content .host input a plan timer → Adds W input.privateState.rest plan.rest plan.waiting := by
    rintro ⟨p, _, _, _, _, _, _, _, out, _, _, _, _, brings, is, _, _, _, _, _, run, rfl, _⟩
    refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
    have answer := (swift_received run).2.2
    rw [Option.mem_toList] at mem
    cases reply : out.reply with
    | none => simp [reply] at mem
    | some f =>
      rw [reply] at answer mem
      obtain rfl : f = d := by simpa using mem
      rw [answer.2.2.2.2.1]
      exact came p brings (.inl (by rw [is]; rfl))
  have pairs : pairReplies content carried swiftHears .host input a plan timer → Adds W input.privateState.rest plan.rest plan.waiting :=
    fun does => .pairs awake tame (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inr) does)
  have rest : hostReplies false content carried .host input a plan timer → Adds W input.privateState.rest plan.rest plan.waiting :=
    Adds.replies now one joined all told quiet old awake came tame
  have special : falconAnswers content carried label nodes spray .host input a plan timer → Adds W input.privateState.rest plan.rest plan.waiting :=
    Adds.falcon_replies now one joined old awake time came tame
  cases kind : packet.kind <;> rw [kind] at does <;> first | exact data does | exact pairs does | exact rest does | exact special does

/-- **Each step of a host queues only packets of flows that are not in `W`**, in a run with Swift. -/
theorem Adds.swift_step (sources : FalconSources r.net) (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (waiting : WaitingPairs r.net W) (awake : Awake W input.privateState.rest) (covers : AllFound input.privateState.rest)
    (came : a.kind = .RemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow)
    (home : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → W d.flow → ∃ (i : Nat) (g : image.FlowGeneratorState),
      input.privateState.rest.state.generators.val[i]? = some g ∧ g.flow = d.flow)
    (tame : Tame W input.privateState.waiting)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  cases h with
  | HostTxReady => exact .wakes tame call
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact .swift_replies now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old awake (came call.remote) tame heeds.time call.does
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact .falcon_alarm tame call
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms tame call
    · rw [call.result]; exact .expires now awake.tcps tame call.does
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      rw [follows.rest, follows.waiting]; exact .departs now awake.tcps tame does
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact .falcon_alarm tame call
      · rw [call.result]; exact .falcon_ack now one sources waiting tame call.does
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms tame call
    · rw [call.result]
      obtain ⟨own, b, m, does, rfl⟩ := call.does
      cases does with
      | sender does => exact .paces now one joined staffed (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old awake tame ⟨own, b, m, does, rfl⟩
      | drain _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact ⟨tame, rfl⟩
  | HostPacketArrival => exact Adds.step (h := .HostPacketArrival) now one joined all staffed heeds old awake covers came home tame call
  | HostTxComplete => exact Adds.step (h := .HostTxComplete) now one joined all staffed heeds old awake covers came home tame call
  | SwitchTxReady => exact Adds.step (h := .SwitchTxReady) now one joined all staffed heeds old awake covers came home tame call
  | SwitchTxComplete => exact Adds.step (h := .SwitchTxComplete) now one joined all staffed heeds old awake covers came home tame call
  | SwitchRemoteArrival => exact Adds.step (h := .SwitchRemoteArrival) now one joined all staffed heeds old awake covers came home tame call

/-- A call at a switch is one of a run without Swift. -/
theorem swift_at_switch {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (call : swiftBodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res := by
  cases h with
  | HostTxReady =>
    rcases call with ⟨taken, _⟩ | ⟨_, _, _, _, _, _, _, at', _⟩
    · exact taken.elim
    · exact absurd (congrArg Prod.fst at') (by simp [handler])
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, _⟩ := call
      exact absurd call.host (by simp)
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact absurd call.2.2.2.2.1 (by simp)
      · exact absurd call.host (by simp)
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | _ => exact call

/-- A step is at the LP that its event names. -/
theorem swift_owned {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : swiftBodies r h h n a mark input seq rows req res) : n.id = a.target.val := by
  cases h with
  | HostTxReady => exact Wakes.owned call
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact call.owner
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact call.2.1
    rcases call with ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact owner
    · exact call.owner
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, _⟩ := call
      exact call.owner
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact owner
      · exact call.owner
    rcases call with ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact owner
    · exact call.owner
  | HostPacketArrival => exact owned (h := .HostPacketArrival) call
  | HostTxComplete => exact owned (h := .HostTxComplete) call
  | SwitchTxReady => exact owned (h := .SwitchTxReady) call
  | SwitchTxComplete => exact owned (h := .SwitchTxComplete) call
  | SwitchRemoteArrival => exact owned (h := .SwitchRemoteArrival) call

/-- **The calls of a run with Swift.** -/
theorem swift_walks (r : Setting HeapT M A Y) (sources : FalconSources r.net) : Walks r (swiftBodies r) where
  sends := swift_sent_on
  joins := by
    intro h n a mark input seq rows req res switch call
    obtain ⟨id, role, slot⟩ := n
    obtain rfl : role = .switch := switch
    exact switch_joins rfl (swift_at_switch call)
  away := by
    intro h n a mark input seq rows req res switch call
    obtain ⟨id, role, slot⟩ := n
    obtain rfl : role = .switch := switch
    exact switch_away rfl (swift_at_switch call)
  owner := swift_owned
  keeps := swift_steps
  adds := Adds.swift_step sources

end DispatchProof.OnSpec
