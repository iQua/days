import Proof.Dispatch.OnSpec.HostTurn
import Proof.Dispatch.OnSpec.OtherCalls
import Proof.Dispatch.OnSpec.PairReplies
import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.SwiftOpen

/-! # Each step of a host keeps its state

`HostStands` says what holds of the senders, the stages and the receivers of a host between two events. Here is that each call of a host
keeps it, for each of the five kinds of events. A call also never puts a stage back to the state before its start (`HostSteps.fewer`), so
a queue pair that has started once has a valid state for the rest of the run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host} {a : Raw}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {k k' k'' : HostArm.Kept}

/-- **What a step of a host leaves.** -/
structure HostSteps (net : image.SimulationImage) (k k' : HostArm.Kept) : Prop where
  stands : HostStands net k'
  /-- A stage that had started before the step has started after it. -/
  fewer : ∀ i, Dormant k'.state.stages.val i → Dormant k.state.stages.val i

namespace HostSteps

theorem trans (one : HostSteps net k k') (two : HostSteps net k' k'') : HostSteps net k k'' :=
  ⟨two.stands, fun i off => one.fewer i (two.fewer i off)⟩

/-- A step that writes neither a stage nor a receiver with selective recovery. -/
theorem written (old : HostStands net k)
    (senders : SendersStand net.stop_time_ns k'.state.roce_selective k'.state.generators.val k.state.stages.val)
    (stages : k'.state.stages = k.state.stages)
    (receivers : k'.state.roce_selective.map (·.receivers) = k.state.roce_selective.map (·.receivers)) : HostSteps net k k' := by
  refine ⟨⟨stages ▸ senders, stages ▸ old.within, fun state is p mem => ?_⟩, fun i off => stages ▸ off⟩
  rw [is] at receivers
  obtain ⟨was, is', same'⟩ := Option.map_eq_some_iff.mp receivers.symm
  exact old.receivers was is' p (by rw [same']; exact mem)

/-- A step that writes none of the three. -/
theorem quiet (old : HostStands net k) (gens : k'.state.generators = k.state.generators) (stages : k'.state.stages = k.state.stages)
    (sel : k'.state.roce_selective = k.state.roce_selective) : HostSteps net k k' :=
  .written old (by rw [sel, gens]; exact old.senders) stages (by rw [sel])

/-- A step of senders that are no queue pairs. -/
theorem others (old : HostStands net k) (path : Path (Sourced net.stop_time_ns) k.state.generators.val k'.state.generators.val)
    (stages : k'.state.stages = k.state.stages) (sel : k'.state.roce_selective = k.state.roce_selective) : HostSteps net k k' :=
  .written old (by rw [sel]; exact old.senders.others path) stages (by rw [sel])

/-- A step of one queue pair whose stage has started. -/
theorem paired (now : OccursAt net slot k) (one : OneSender net) (old : HostStands net k) {place : Usize} {g : image.FlowGeneratorState}
    {new : Renewal} (at' : k.state.generators.val[place.val]? = some g) (left : Left g.flow k.state.roce_selective new)
    (awake : ¬Dormant k.state.stages.val place.val) (gens : k'.state.generators = k.state.generators.set place new.generator)
    (stages : k'.state.stages = k.state.stages) (sel : k'.state.roce_selective = new.selective) : HostSteps net k k' := by
  refine .written old ?_ stages (by rw [sel]; exact left.receivers)
  rw [sel, gens, alloc.vec.Vec.set_val_eq]
  exact old.senders.pair at' left awake fun there flow => now.single one there at' flow

/-- **The end of a flow or new bytes count, and stages start.** -/
theorem fed {node : event.NodeId} {time : U64} {side flow step} {t : Tables} {ms : List Begun} {c : Board} {i : stage_index.HostStageSlot}
    (old : HostStands net k) (feeds : Feeds net node time k.state.roce_selective side flow step t ms (tablesOf c))
    (senders : SendersStand net.stop_time_ns k.state.roce_selective t.senders k.state.stages.val) (stages : t.stages = k.state.stages.val) :
    HostSteps net k (k.after i c) := by
  obtain ⟨stands, within, fewer⟩ := feeds.stands (stages ▸ senders) (stages ▸ old.within)
  exact ⟨⟨stands, within, old.receivers⟩, fun j off => stages ▸ fewer j off⟩

/-- **The plan `first`, and the starts after it.** -/
theorem starts {node : event.NodeId} {time : U64} {side flow step} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board}
    {ms : List Begun} (one : HostSteps net k first.rest)
    (feeds : Feeds net node time first.rest.state.roce_selective side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c)) :
    HostSteps net k (withStarts first i c ms).rest :=
  one.trans (.fed one.stands feeds one.stands.senders rfl)

end HostSteps

/-- **Feedback at a queue pair.** -/
theorem PairPlans.steps (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (old : HostStands net input.privateState.rest)
    (quiet : Unheard content a input.privateState.rest) (does : PairPlans net content carried a input plan timer) :
    HostSteps net input.privateState.rest plan.rest := by
  obtain ⟨packet, place, g, o, port, after, token, first, brings, at', own, does, left, _, rfl, _, rfl, _, how⟩ := does
  have mid : HostSteps net input.privateState.rest { input.privateState.rest with state := { input.privateState.rest.state with
      generators := input.privateState.rest.state.generators.set place o.generator, pfc := port, roce_selective := o.selective } } :=
    .paired now one old at' left (quiet _ brings (answers_feedback does) _ _ at' own (answers_pair does)) rfl rfl rfl
  rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, _, rfl⟩
  · exact mid
  · exact .starts mid feeds

/-- **A packet from a link.** -/
theorem replies_steps {HPCC : Bool} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (does : hostReplies HPCC content carried .host input a plan timer) :
    HostSteps net input.privateState.rest plan.rest := by
  have own' := now.occurs.image
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    have ⟨index, stages, senders, records⟩ : input.privateState.rest.index = some i ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.state.generators = input.privateState.rest.state.generators ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by
      cases takes with | takes _ _ _ index => exact ⟨index, rfl, rfl, rfl⟩
    have mid : HostSteps net input.privateState.rest first.rest := .quiet old senders stages records
    exact .starts mid (arrived.feeds (hosted_after now one joined index senders stages) mid.stands.senders rfl)
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨path, stages, index, later, records⟩ : Path (Sourced net.stop_time_ns) input.privateState.rest.state.generators.val
          first.rest.state.generators.val ∧
        first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by
      cases credits with
      | rests hears _ => exact ⟨Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec), rfl, hears.index, rfl, rfl⟩
      | sends hears _ _ _ prepares =>
        have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
          rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
        exact ⟨(Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec)).trans
          (Path.at (mid _) (.tcp (tcp_prepared prepares).choose_spec)), rfl, hears.index, rfl, rfl⟩
    have mid : HostSteps net input.privateState.rest first.rest := .others old path stages records
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]; exact mid
    · exact .starts mid (records ▸ ack_feeds now one joined all old credits counts starts last)
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .starts (.quiet old rfl rfl rfl) (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl)
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine .written old ?_ rfl rfl
      have := old.senders.tallied at' (quiet _ brings tallied.feedback.1 _ _ at' (now.occurs.named index found at')) count
      simpa [quietly, resend] using this
    · exact .quiet old rfl rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does
    exact .others old (Path.at at' (.noted step)) rfl rfl
  | roceFeedback => exact (pair_plans now one joined told old quiet .inl does).steps now one old quiet
  | selectiveData =>
    obtain ⟨_, _, sel, position, _, r', _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, data, some', chosen, _, _, arrive, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have mid : HostStands net { input.privateState.rest with state := { input.privateState.rest.state with
        roce_selective := some { sel with receivers := sel.receivers.set position r' } } } := by
      refine ⟨?_, old.within, fun state is q mem => ?_⟩
      · have := old.senders; rw [some'] at this; exact this.recorded fun _ => recordFor_receivers _
      · cases Option.some.inj is
        rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
        · exact old.receivers sel some' q mem
        · exact (arrive_received (old.receivers sel some' _ (List.mem_of_getElem? chosen.2)) data arrive).2
    exact .starts ⟨⟨mid.senders, mid.within, mid.receivers⟩, fun _ => id⟩
      (starts.feeds (hosted_after now one joined index rfl rfl) mid.senders rfl)
  | selectiveFeedback => exact (pair_plans now one joined told old quiet (.inr ∘ .inl) does).steps now one old quiet
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .starts (.quiet old rfl rfl rfl) (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl)
  | hpccFeedback => exact (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inl) does.2).steps now one old quiet
  | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .fed old (Arrived.feeds (now.hosted one joined has (portIn input)) old.senders rfl ⟨stages, index, causes, counts, starts⟩) old.senders rfl

/-- **A pacing timer of a source or of a stage.** -/
theorem paces_steps {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest)
    (one : OneSender net) (joined : Joined net) (staffed : Staffed net) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (noticed : Announced net image timed a) (old : HostStands net input.privateState.rest) (does : Paces image timed .host input a plan) :
    HostSteps net input.privateState.rest plan.rest := by
  have ticks : ∀ {message flow b mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a b mark →
      HostSteps net input.privateState.rest (tickPlan input a none b mark).rest := by
    intro message flow b mark gate does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, ⟨c', kind⟩, gated, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old gate does
    obtain ⟨_, kind'⟩ := constant_fixed (E.kept ⟨_, kind⟩ input.privateState.rest.state.roce_selective).1 kind
    have step := HostSteps.fed (i := i) old feeds (old.senders.constant at' kind' fun free => absurd free gated) rfl
    exact ⟨⟨step.stands.senders, step.stands.within, step.stands.receivers⟩, step.fewer⟩
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    rw [now.occurs.image] at step
    exact .others old (Path.at at' (.ticked step time)) rfl rfl
  | compute _ _ _ _ does => exact ticks (by simp) does
  | message carries known notice does => exact ticks (fun _ => now.gated one (noticed carries _ known notice)) does

/-- **The timeout of the TCP senders of a host.** -/
theorem expiry_steps (old : HostStands net input.privateState.rest) (does : TcpTimeout.Timeouts input a plan) :
    HostSteps net input.privateState.rest plan.rest := by
  cases does with
  | stale => exact .quiet old rfl rfl rfl
  | due R =>
    refine .others old ?_ rfl rfl
    have := Path.set (R := Sourced net.stop_time_ns) R.sender (.tcp (tcp_prepared R.prepares).choose_spec)
    rw [← R.stores] at this
    exact (Path.expired_loop (fun due => .tcp (tcp_expired due).choose_spec) _ _ R.expires).trans this

/-- **The packet has the size of its source**, if this is a constant source without a stage. -/
def Whole (k : HostArm.Kept) (d : image.PacketDescriptor) : Prop := ∀ {i : Nat} {g : image.FlowGeneratorState} {c},
  k.state.generators.val[i]? = some g → g.flow = d.flow → g.kind = .Constant c → Ungated k.state.stages.val i → d.size_bytes = c.packet_size_bytes

/-- **A packet at its source.** -/
theorem injects_steps {brings : Raw → Seen} {marks : Mark} (now : OccursAt net slot input.privateState.rest)
    (sized : ∀ t d, brings a = some (t, d) → Whole input.privateState.rest d) (old : HostStands net input.privateState.rest)
    (does : Injects brings marks carried .host input a plan) : HostSteps net input.privateState.rest plan.rest := by
  obtain ⟨_, _, b, came, does, rfl⟩ := does
  cases does with
  | preloaded => exact .quiet old rfl rfl rfl
  | constant found _ at' _ step _ stored =>
    rw [now.occurs.image] at step
    obtain ⟨c, kind, _⟩ := constant_due step
    obtain ⟨c', kind'⟩ := constant_made step
    refine .written old ?_ rfl rfl
    refine stored ▸ old.senders.constant at' kind' fun free => ?_
    have good := constant_emits step kind (sized _ _ came at' (now.occurs.named found.choose_spec.1 found.choose_spec.2 at') kind free)
      (old.senders.constants at' kind free)
    cases kind'.symm.trans good.2.1
    exact good.2.2
  | tcp _ _ at' first _ _ prepares _ stored =>
    refine .others old ?_ rfl rfl
    have two := (Path.set (R := Sourced net.stop_time_ns) at' (.tcp (tcp_first first).choose_spec)).trans
      (Path.set (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcp (tcp_prepared prepares).choose_spec))
    rw [List.set_set] at two
    exact stored ▸ two

/-! ## The whole call -/

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id : Nat} {h : model.TransitionHandler} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- **A wake-up of the transmitter**: the turn of a sender, or a packet of the queue leaves, or nothing does. -/
theorem wakes_steps {write} (writes : HeaderWrites write) (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (old : HostStands net input.privateState.rest)
    (call : Wakes r.image write (pathsOf r.values.chosen) (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSteps net input.privateState.rest res.nextState.privateState.rest := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · obtain ⟨place, class', link, g, count, token, o, port, hop, target, turn, left⟩ := turns_of writes now (fun at' => old.senders.waits at') call
    have seats := now.attended
    rw [← now.occurs.image] at seats
    rw [turn.state.2]
    exact .paired now one old turn.sender left (old.senders.awake turn.sender (taken_waits seats turn.taken turn.sender)) rfl rfl rfl
  · obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .quiet old rfl rfl rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact .quiet old rfl rfl rfl

/-- **The timer of a queue pair.** -/
theorem alarms_steps (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (old : HostStands net input.privateState.rest)
    (call : Alarm.Alarms r.image (Renews (tokenFlow r.image) tickQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res ∨
      Alarm.Alarms r.image (Renews (tokenFlow r.image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSteps net input.privateState.rest res.nextState.privateState.rest := by
  have rests : ∀ {place : Usize} {g} {new : Renewal}, input.privateState.rest.state.generators.val[place.val]? = some g →
      Left g.flow input.privateState.rest.state.roce_selective new → ¬Dormant input.privateState.rest.state.stages.val place.val →
      PairRests net a seq.val input place new res → HostSteps net input.privateState.rest res.nextState.privateState.rest := by
    rintro place g new at' left awake ⟨port, rest, _, rfl, fires⟩
    rw [fires.state]
    exact .paired now one old at' left awake rfl rfl rfl
  rcases call with call | call
  · obtain ⟨place, g, _, new, at', _, _, _, _, left, awake, does⟩ := pair_tick now old call
    exact rests at' left awake does
  · rcases pair_timeout now old call with ⟨place, g, new, at', _, _, _, left, awake, does⟩ | ⟨_, _, _, _, _, _, fires⟩
    · exact rests at' left awake does
    · rw [fires.state]; exact .quiet old rfl rfl rfl

/-- **What the run says of an event at the host `k`**, for the steps of its senders. -/
structure Heeds (r : Setting HeapT M A Y) (a : Raw) (k : HostArm.Kept) : Prop where
  time : a.key.time_ns.val ≤ r.net.stop_time_ns.val
  told : a.kind = .RemoteArrival → Told r.net r.values.content a
  quiet : a.kind = .RemoteArrival → Unheard r.values.content a k
  sized : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → Whole k d
  noticed : a.kind = .PacingTimer → Announced r.net r.image r.values.timed a

/-- **Each step of a host keeps its state**, in a run without Swift. -/
theorem host_steps (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSteps r.net input.privateState.rest res.nextState.privateState.rest := by
  have ready : Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      HostSteps r.net input.privateState.rest res.nextState.privateState.rest := fun call =>
    wakes_steps unwritten now one old (by rw [writing_none rfl]; exact call)
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      HostSteps r.net input.privateState.rest res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact .quiet old rfl rfl rfl
  cases h with
  | HostTxReady => exact ready call
  | SwitchTxReady => exact ready call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [(queued_follows call).rest]; exact injects_steps now (heeds.sized (kind_injective (congrArg Prod.snd call.branch).symm)) old call.does
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inr call)
    · rw [(queued_follows call).rest]; exact expiry_steps old call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [(answered_follows call).rest]
    exact replies_steps now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old call.does
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inl call)
    · rw [(queued_follows call).rest]; exact paces_steps now one joined staffed heeds.time (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **A packet from a link**, in a run with Swift. -/
theorem swift_replies_steps (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (does : swiftReplies content carried .host input a plan timer) :
    HostSteps net input.privateState.rest plan.rest := by
  obtain ⟨packet, _, does⟩ := does
  have data : swiftDataReplies content .host input a plan timer → HostSteps net input.privateState.rest plan.rest := fun does => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  have pairs : pairReplies content carried swiftHears .host input a plan timer → HostSteps net input.privateState.rest plan.rest :=
    fun does => (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inr) does).steps now one old quiet
  have rest : hostReplies false content carried .host input a plan timer → HostSteps net input.privateState.rest plan.rest :=
    replies_steps now one joined all told quiet old
  cases kind : packet.kind <;> rw [kind] at does <;> first | exact data does | exact pairs does | exact rest does

/-- **Each step of a host keeps its state**, in a run with Swift. -/
theorem swift_steps (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSteps r.net input.privateState.rest res.nextState.privateState.rest := by
  cases h with
  | HostTxReady => exact wakes_steps stamped_writes now one old call
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inr call)
    · rw [(queued_follows call).rest]; exact expiry_steps old call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [(answered_follows call).rest]
    exact swift_replies_steps now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old call.does
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inl call)
    · rw [(queued_follows call).rest]
      obtain ⟨own, b, mark, does, rfl⟩ := call.does
      cases does with
      | sender does => exact paces_steps now one joined staffed heeds.time (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old ⟨own, b, mark, does, rfl⟩
      | drain _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact .quiet old rfl rfl rfl
  | SwitchTxReady => exact host_steps (h := .SwitchTxReady) now one joined all staffed heeds old call
  | HostTxComplete => exact host_steps (h := .HostTxComplete) now one joined all staffed heeds old call
  | SwitchTxComplete => exact host_steps (h := .SwitchTxComplete) now one joined all staffed heeds old call
  | HostPacketArrival => exact host_steps (h := .HostPacketArrival) now one joined all staffed heeds old call
  | SwitchRemoteArrival => exact host_steps (h := .SwitchRemoteArrival) now one joined all staffed heeds old call

end

end DispatchProof.OnSpec
