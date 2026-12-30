import Proof.Dispatch.OnSpec.PairTimers
import Proof.Dispatch.OnSpec.StageHost
import Proof.Dispatch.ReactionArm

/-! # A reply at a queue pair

`PairReply` is the step of a host at an ACK or a NACK for one of its queue pairs, for all four transports. The pair takes the step of its
specification (`PairAnswers`), waits at the card if it has a frame to send now, and sets its timers. If the reply ends the flow, the
end counts at each stage of the host that lists the flow, and the stages that are ready start (`Feeds`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {mark : Bool} {seq : Nat}

/-- **What feedback does at a queue pair**: `o` is what the pair at `place` does, `carried` holds its telemetry and options,
    and `after` the host after the step of the pair. The reply can cancel a timeout, and the host can wake its transmitter. -/
def PairPlans (net : image.SimulationImage) (content : Sent) (carried : Carried) (a : Raw) (input : RoleState Rows .host)
    (plan : Plan HostArm.Kept) (timer : Option ArmedTimer) : Prop :=
  let k := input.privateState.rest
  ∃ (packet : image.PacketDescriptor) (place : Usize) (g : image.FlowGeneratorState) (o : Reaction) (port : Option image.HostPfcState)
    (after : HostArm.Kept) (token : Option event.PayloadId) (first : Plan HostArm.Kept),
    Brings content a packet ∧ k.state.generators.val[place.val]? = some g ∧ g.flow = packet.flow ∧
    PairAnswers net packet (carried a.payload.val a.target.val).1 k.state.roce_selective k.state.pfc g a o ∧
    Left g.flow k.state.roce_selective o.toRenewal ∧ LinkStep net (k.state.generators.val.set place.val o.generator) none none o.link port ∧
    after = { k with state := { k.state with
      generators := k.state.generators.set place o.generator, pfc := port, roce_selective := o.selective } } ∧
    token.map (·.val) = tokenAt input after ∧
    first = { rest := after, wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
              join := ⟨false, [], [], [], input.serviceQueue⟩, ops := reactionOps a o token, ends := some .Feedback } ∧
    timer = (o.superseded.map fun t => ⟨.roce o.token.val, t.val⟩) ∧
    (o.ended = none ∧ plan = first ∨
      o.ended ≠ none ∧ ∃ (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun), k.index = some i ∧
        Feeds net a.target a.key.time_ns o.selective (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
        c.index.generators_by_flow = i.index.generators_by_flow ∧ plan = withStarts first i c ms)

/-- **The step of a host at feedback for one of its queue pairs.** -/
def PairReply (net : image.SimulationImage) (content : Sent) (carried : Carried) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ plan timer, PairPlans net content carried a input plan timer ∧ Follows input a mark seq plan res timer

/-- **No feedback arrives for a queue pair whose stage has not started.** -/
def Unheard (content : Sent) (a : Raw) (k : HostArm.Kept) : Prop :=
  ∀ packet, Brings content a packet → kindOf packet.kind = .feedback → ∀ (i : Nat) g, k.state.generators.val[i]? = some g →
    g.flow = packet.flow → QueuePair g → ¬Dormant k.state.stages.val i

/-- A pair that a reply can reach is a queue pair. -/
theorem QueuePair.of_reply {packet : image.PacketDescriptor} {hops : Option Hops} {sel : Option roce_selective.HostSelectiveRoceState}
    {link : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {o : Reaction}
    (step : roceHears net packet hops sel link position g a o ∨ selectiveHears net packet hops sel link position g a o ∨
      hpccHears net packet hops sel link position g a o ∨ swiftHears net packet hops sel link position g a o) : QueuePair g := by
  rcases step with step | step | step | step
  · obtain ⟨_, _, r, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inl ⟨r, kind⟩
  · obtain ⟨_, _, r, _, _, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inl ⟨r, kind⟩
  · obtain ⟨_, _, _, _, _, q, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inr (.inl ⟨q, kind⟩)
  · obtain ⟨_, _, q, _, _, _, _, _, kind, _⟩ := step; exact .inr (.inr ⟨q, kind⟩)

theorem swift_feedback {kind : image.PacketKind} {said header} (word : Into.SwiftSays kind said header) : kindOf kind = .feedback := by
  unfold Into.SwiftSays at word
  split at word <;> first | rfl | exact word.elim

/-- The packet of a reply is feedback. -/
theorem hears_feedback {packet : image.PacketDescriptor} {hops : Option Hops} {sel : Option roce_selective.HostSelectiveRoceState}
    {link : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {o : Reaction}
    (step : roceHears net packet hops sel link position g a o ∨ selectiveHears net packet hops sel link position g a o ∨
      hpccHears net packet hops sel link position g a o ∨ swiftHears net packet hops sel link position g a o) :
    kindOf packet.kind = .feedback := by
  rcases step with step | step | step | step
  · obtain ⟨_, nack, _, _, _, _, _, _, said, _⟩ := step; unfold Says at said; rw [said]; cases nack <;> rfl
  · obtain ⟨said, _, _, _, _, _, _, _, _, _, is, _⟩ := step; rw [is]; cases said <;> rfl
  · obtain ⟨_, nack, _, _, _, _, _, _, _, _, _, _, _, said, _⟩ := step; unfold HpccSays at said; rw [said]; cases nack <;> rfl
  · obtain ⟨_, _, _, _, _, _, _, word, _⟩ := step; exact swift_feedback word

/-- The telemetry that a reply brings is no part of what the link keeps of the card. -/
theorem PairAnswers.waiting {packet : image.PacketDescriptor} {hops : Option Hops} {sel : Option roce_selective.HostSelectiveRoceState}
    {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction} (does : PairAnswers net packet hops sel link g a o) :
    waitingOf o.link = waitingOf link ∧ o.link.map (·.paused_by_controller) = link.map (·.paused_by_controller) := by
  cases does with
  | goBackN _ _ _ _ _ _ kept | swift _ _ _ _ kept => rw [kept]; exact ⟨rfl, rfl⟩
  | ack _ _ _ _ _ _ _ kept | nack _ _ _ _ _ _ _ kept | nscc _ _ _ _ _ _ _ kept => rw [kept]; exact ⟨rfl, rfl⟩
  | hpcc _ _ _ _ _ _ _ _ kept => obtain ⟨_, _, _, _, _, rfl, is, _⟩ := kept; rw [is]; exact ⟨rfl, rfl⟩

/-- A reply comes from feedback at a queue pair. -/
theorem answers_feedback {packet : image.PacketDescriptor} {hops : Option Hops} {sel : Option roce_selective.HostSelectiveRoceState}
    {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction} (does : PairAnswers net packet hops sel link g a o) :
    kindOf packet.kind = .feedback := by
  cases does with
  | @goBackN _ nack _ _ _ _ _ said => unfold Says at said; rw [said]; cases nack <;> rfl
  | ack said | nack said => rw [said]; rfl
  | @nscc said _ _ _ _ _ _ _ _ spoken => rw [spoken]; cases said <;> rfl
  | @hpcc _ nack _ _ _ _ _ _ _ _ _ _ said => unfold HpccSays at said; rw [said]; cases nack <;> rfl
  | swift word => exact swift_feedback word

theorem answers_pair {packet : image.PacketDescriptor} {hops : Option Hops} {sel : Option roce_selective.HostSelectiveRoceState}
    {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction} (does : PairAnswers net packet hops sel link g a o) :
    QueuePair g := by
  cases does with
  | goBackN _ kind | ack _ _ kind | nack _ _ kind | nscc _ _ kind => exact .inl ⟨_, kind⟩
  | hpcc _ _ _ _ kind => exact .inr (.inl ⟨_, kind⟩)
  | swift _ kind => exact .inr (.inr ⟨_, kind⟩)

/-- **What the end of a flow does to the tables**: the sender at `place` moved from `g` to `g'`. If the flow has ended, its end counts and
    stages start. -/
theorem follows_feeds {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel ended} {packet : image.PacketDescriptor}
    {place : Usize} {g g' : image.FlowGeneratorState} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (index : input.privateState.rest.index = some i)
    (found : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some place, i.index))
    (at' : input.privateState.rest.state.generators.val[place.val]? = some g) (flow : g'.flow = g.flow) (other : ∀ t, g'.kind ≠ .Tcp t)
    (gens : first.rest.state.generators = input.privateState.rest.state.generators.set place g')
    (stages : first.rest.state.stages = input.privateState.rest.state.stages) (within : Within input.privateState.rest.state.stages.val)
    {stop : U64} (stands : SendersStand stop sel (input.privateState.rest.state.generators.val.set place.val g') input.privateState.rest.state.stages.val)
    (starts : PairFollows net a.target a.key.time_ns ended packet (boardAfter input first i) ms c) :
    ended = none ∧ ms = [] ∧ c = boardAfter input first i ∨
      ended ≠ none ∧ Feeds net a.target a.key.time_ns sel (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms (tablesOf c) := by
  have list : first.rest.state.generators.val = input.privateState.rest.state.generators.val.set place.val g' := by
    rw [gens, alloc.vec.Vec.set_val_eq]
  have H : Hosted net (boardAfter input first i) := by
    refine (now.hosted one joined index (portAfter input first)).reflowed stages rfl rfl ?_ fun h mem => ?_
    · change first.rest.state.generators.val.map _ = input.privateState.rest.state.generators.val.map _
      rw [list, List.map_set, flow]
      refine List.ext_getElem? fun j => ?_
      by_cases eq : place.val = j
      · subst eq; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'; simp [inside, value]
      · rw [List.getElem?_set_ne eq]
    · change h ∈ first.rest.state.generators.val at mem
      rw [list] at mem
      rcases List.mem_or_eq_of_mem_set mem with was | rfl
      · exact (now.occurs.counted h was).windowed
      · exact fun t is => absurd is (other t)
  have here : (boardAfter input first i).senders.val[place.val]? = some g' := by
    change first.rest.state.generators.val[place.val]? = _
    rw [list, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
  refine starts.feeds H (stop := stop) ?_ rfl (by change Within first.rest.state.stages.val; rw [stages]; exact within) found here
    (flow.trans (now.occurs.named index found at'))
  change SendersStand stop sel first.rest.state.generators.val first.rest.state.stages.val
  rw [list, stages]; exact stands

/-- **Each reply at a queue pair is a reply of the specification of its transport.** -/
theorem pair_plans {content : Sent} {carried : Carried} {hears : Hears} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (told : Told net content a) (old : HostStands net input.privateState.rest) (quiet : Unheard content a input.privateState.rest)
    (which : ∀ {packet hops sel link position g o}, hears net packet hops sel link position g a o →
      roceHears net packet hops sel link position g a o ∨ selectiveHears net packet hops sel link position g a o ∨
        hpccHears net packet hops sel link position g a o ∨ swiftHears net packet hops sel link position g a o)
    (does : pairReplies content carried hears .host input a plan timer) : PairPlans net content carried a input plan timer := by
  obtain ⟨packet, place, i, g, o, after, token, c, ms, first, brings, index, finds, at', step, placed, wakes, made, starts, rfl, rfl⟩ := does
  have own : g.flow = packet.flow := now.occurs.named index finds at'
  rw [now.occurs.image] at step starts
  have step := which step
  have feedback := hears_feedback step
  have pair := QueuePair.of_reply step
  have table := follows_table starts
  have up := quiet _ brings feedback _ _ at' own pair
  have intact : kindOf packet.kind ≠ .roceTrimmed := by rw [feedback]; simp
  obtain ⟨does, left⟩ := (old.senders.stands at' pair up).answers own
    (fun n ends size total fixed => now.edge told brings at' own intact ends fixed) step
  obtain ⟨class', waited, port, prio, waits, seated, rfl⟩ := placed
  rw [show input.privateState.rest.net = net from now.occurs.image, ← own] at prio
  have linked : LinkStep net (input.privateState.rest.state.generators.val.set place.val o.generator) none none o.link port :=
    .reseat (does.waiting.1 ▸ now.attended) at' left.own prio waits seated
  refine ⟨packet, place, g, o, port, _, token, first, brings, at', own, does, left, linked, rfl, wakes, made, rfl, ?_⟩
  have stands := old.senders.pair at' left up fun there flow => now.single one there at' flow
  have other : ∀ t, o.generator.kind ≠ .Tcp t := fun t is => by
    rcases left.stands.pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases is.symm.trans is'
  rcases follows_feeds now one joined index finds at' left.own other (by rw [made]) (by rw [made]) old.within stands starts
    with ⟨none', rfl, rfl⟩ | ⟨some', feeds⟩
  · exact .inl ⟨none', by subst made; exact withStarts_quiet index rfl⟩
  · exact .inr ⟨some', i, c, ms, index, feeds, table, rfl⟩

end DispatchProof.OnSpec
