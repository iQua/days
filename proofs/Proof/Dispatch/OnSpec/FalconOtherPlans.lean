import Proof.Dispatch.OnSpec.FalconOtherData

/-! # Ordinary host plans in a run that also has Falcon -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

theorem replies {hpcc : Bool} (there : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (all : Controlled net) (separate : SeparatePackets net)
    (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest)
    (does : hostReplies hpcc content carried .host input a plan timer) : Ordinary input a plan := by
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := does
    exact ⟨.same rfl rfl rfl (.refl _), rfl⟩
  | tcpData => exact tcpData there one joined old does
  | tcpAck => exact tcp_ack there one joined all old does
  | sackAck => exact sack_ack there one joined old does
  | header => exact header does
  | roceData => exact roceData there one joined old does
  | plainFeedback => exact plain_feedback one separate told there does
  | roceFeedback => exact pair_reply (pair_plans there one joined told old quiet .inl does)
  | selectiveData => exact selective there one joined old does
  | selectiveFeedback => exact pair_reply (pair_plans there one joined told old quiet (.inr ∘ .inl) does)
  | hpccData => exact hpccData there one joined old does.2
  | hpccFeedback => exact pair_reply (pair_plans there one joined told old quiet (.inr ∘ .inr ∘ .inl) does.2)
  | pause =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does
    exact ⟨.same rfl rfl rfl (.refl _), rfl⟩
  | credit =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does
    exact ⟨.same rfl rfl rfl (.refl _), rfl⟩
  | notice => exact notice there one joined old does

theorem swift_data (does : swiftDataReplies content .host input a plan timer) : Ordinary input a plan := by
  obtain ⟨_, _, _, _, _, _, _, _, out, _, _, _, _, _, _, host, _, _, _, _, step, rfl, _⟩ := does
  refine ⟨?_, rfl⟩
  refine Apart.same rfl rfl ?_ (.answered ?_)
  · rw [host]; rfl
  intro d wake made
  obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
  cases same'
  have sent := (swift_received step).2.2
  rw [reply] at sent
  exact sent.2.2.2.2.2.2.2.2

variable {node : event.NodeId} {sel : Option roce_selective.HostSelectiveRoceState}
  {b b' : Tables} {ms : List Begun}

theorem launched_queue (starts : Launched net node now sel b ms b') :
    b'.port.queue = HostArm.line now b.port.queue (ms.flatMap Begun.burst) := by
  induction starts with
  | done => rfl
  | @more t t' m ms i g stage port pairs first at' _ launch _ rest ih =>
    rw [ih]
    change HostArm.line now port.queue _ = _
    simp only [launch.queued.1.1, HostArm.line, List.flatMap_cons, List.foldl_append]

theorem fed_queue {side flow step} (starts : Feeds net node now sel side flow step b ms b') :
    b'.port.queue = HostArm.line now b.port.queue (ms.flatMap Begun.burst) := by
  obtain ⟨_, _, ⟨_, rfl, rfl⟩ | runs⟩ := starts
  · rfl
  · have result := launched_queue runs
    exact result

theorem paces {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest)
    (one : OneSender net) (joined : Joined net) (staffed : Staffed net)
    (noticed : Announced net image timed a) (old : HostStands net input.privateState.rest) (does : Paces image timed .host input a plan) :
    Ordinary input a plan := by
  have ticks : ∀ {message flow b mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Ordinary input a (tickPlan input a none b mark) := by
    intro message flow b mark gate does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, ⟨c', kind⟩, gated, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old gate does
    obtain ⟨_, kind'⟩ := constant_fixed (E.kept ⟨_, kind⟩ input.privateState.rest.state.roce_selective).1 kind
    have before : Beside a.key.time_ns input.privateState.rest.state.generators.val
        (input.privateState.rest.state.generators.val.set position.val g') input.privateState.rest.state.stages.val
          input.privateState.rest.state.stages.val := .set (by simp [kind'])
    have timers := Attempts.Origin.set (q := []) (g' := g') at' (.no (by simp [kind']))
    have eq := fed_queue feeds
    have keep := (beside_feeds feeds).2
    have addedBy := (Attempts.feeds feeds).1
    rw [eq] at keep addedBy
    refine ⟨⟨rfl, before.trans (beside_feeds feeds).1, ?_, keep⟩, rfl⟩
    intro f p held
    rcases addedBy _ _ held with prev | added
    · rcases timers _ _ prev with prior | ⟨_, _, mem, _⟩
      · exact .inl prior
      · cases mem
    · exact .inr added
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact ticks (by simp) does
  | message carries known notice does => exact ticks (fun _ => now.gated one (noticed carries _ known notice)) does

end DispatchProof.OnSpec.Falcon
