import Proof.Dispatch.OnSpec.BbrDeparture
import Proof.Dispatch.OnSpec.SourceNumbers
import Proof.Dispatch.OnSpec.HostTurn
import Proof.Dispatch.OnSpec.HostControl
import Proof.Dispatch.OnSpec.OtherCalls
import Proof.Dispatch.OnSpec.PairReplies
import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.OnSpec.FalconPlans

/-! # Each step of a host keeps its state

`HostStands` says what holds of the senders, the stages and the receivers of a host between two events. Here is that each call of a host
keeps it, for each of the five kinds of events. A call also never puts a stage back to the state before its start (`HostSteps.fewer`), so
a queue pair that has started once has a valid state for the rest of the run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host} {a : Raw}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {k k' k'' : HostArm.Kept}

/-- What a step of the host `node` does to its timers and to its counter of packets. -/
abbrev HostCounts (net : image.SimulationImage) (node : event.NodeId) (k k' : HostArm.Kept) : Prop :=
  Advances node.val net.nodes.val.length k.state.generators.val k.state.stages.val k.state.next_payload_seq
    k'.state.generators.val k'.state.stages.val k'.state.next_payload_seq

/-- **What a step of a host leaves.** -/
structure HostSteps (net : image.SimulationImage) (node : event.NodeId) (k k' : HostArm.Kept) : Prop where
  stands : HostStands net k'
  /-- A stage that had started before the step has started after it. -/
  fewer : ∀ i, Dormant k'.state.stages.val i → Dormant k.state.stages.val i
  counts : HostCounts net node k k'

/-- **What the plan of a call leaves.** It sends no packet to the host itself. -/
structure PlanSteps (net : image.SimulationImage) (node : event.NodeId) (k : HostArm.Kept) (plan : Plan HostArm.Kept) : Prop extends
    HostSteps net node k plan.rest where
  away : ∀ o ∈ plan.ops, o.kind ≠ .PacketArrival

namespace HostSteps
variable {node : event.NodeId}

theorem trans (one : HostSteps net node k k') (two : HostSteps net node k' k'') : HostSteps net node k k'' :=
  ⟨two.stands, fun i off => one.fewer i (two.fewer i off), one.counts.trans two.counts⟩

/-- A step that writes neither a stage nor a receiver with selective recovery, and sets no timer of a stage. -/
theorem written (old : HostStands net k)
    (senders : SendersStand net.stop_time_ns k'.state.roce_selective k'.state.generators.val k.state.stages.val)
    (stages : k'.state.stages = k.state.stages)
    (receivers : k'.state.roce_selective.map (·.receivers) = k.state.roce_selective.map (·.receivers))
    (grows : k.state.next_payload_seq.val ≤ k'.state.next_payload_seq.val)
    (less : ∀ p, OnTimer k'.state.generators.val k.state.stages.val p → OnTimer k.state.generators.val k.state.stages.val p)
    (paused : k'.state.pfc.map (·.paused_by_controller) = k.state.pfc.map (·.paused_by_controller) := by rfl) : HostSteps net node k k' := by
  refine ⟨⟨stages ▸ senders, stages ▸ old.within, fun state is p mem => ?_, old.gates.same paused⟩, fun i off => stages ▸ off, .still grows (stages ▸ less)⟩
  rw [is] at receivers
  obtain ⟨was, is', same'⟩ := Option.map_eq_some_iff.mp receivers.symm
  exact old.receivers was is' p (by rw [same']; exact mem)

/-- A step that writes none of the three. -/
theorem quiet (old : HostStands net k) (gens : k'.state.generators = k.state.generators) (stages : k'.state.stages = k.state.stages)
    (sel : k'.state.roce_selective = k.state.roce_selective)
    (grows : k.state.next_payload_seq.val ≤ k'.state.next_payload_seq.val)
    (paused : k'.state.pfc.map (·.paused_by_controller) = k.state.pfc.map (·.paused_by_controller) := by rfl) : HostSteps net node k k' :=
  .written old (by rw [sel, gens]; exact old.senders) stages (by rw [sel]) grows (fun _ is => gens ▸ is) paused

/-- A step of TCP senders. -/
theorem others (old : HostStands net k) (path : Path Sourced k.state.generators.val k'.state.generators.val)
    (stages : k'.state.stages = k.state.stages) (sel : k'.state.roce_selective = k.state.roce_selective)
    (grows : k.state.next_payload_seq.val ≤ k'.state.next_payload_seq.val)
    (paused : k'.state.pfc.map (·.paused_by_controller) = k.state.pfc.map (·.paused_by_controller) := by rfl) : HostSteps net node k k' :=
  .written old (by rw [sel]; exact old.senders.others path) stages (by rw [sel]) grows
    (fun _ ⟨i, g, c, at', kind, gate, waits⟩ => ⟨i, g, c, path.constant at' kind, kind, gate, waits⟩) paused

/-- A step of one queue pair whose stage has started. -/
theorem paired (now : OccursAt net slot k) (one : OneSender net) (old : HostStands net k) {place : Usize} {g : image.FlowGeneratorState}
    {new : Renewal} (at' : k.state.generators.val[place.val]? = some g) (left : Left g.flow k.state.roce_selective new)
    (awake : ¬Dormant k.state.stages.val place.val) (gens : k'.state.generators = k.state.generators.set place new.generator)
    (stages : k'.state.stages = k.state.stages) (sel : k'.state.roce_selective = new.selective)
    (grows : k.state.next_payload_seq.val ≤ k'.state.next_payload_seq.val)
    (paused : k'.state.pfc.map (·.paused_by_controller) = k.state.pfc.map (·.paused_by_controller) := by rfl) : HostSteps net node k k' := by
  have gens : k'.state.generators.val = k.state.generators.val.set place.val new.generator := gens ▸ alloc.vec.Vec.set_val_eq ..
  refine .written old ?_ stages (by rw [sel]; exact left.receivers) grows (fun p is => ?_) paused
  · rw [sel, gens]; exact old.senders.pair at' left awake fun there flow => now.single one there at' flow
  · refine (gens ▸ is).set fun c kind => ?_
    rcases left.stands.pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases kind.symm.trans is'

/-- **The end of a flow or new bytes count, and stages start.** -/
theorem fed {time : U64} {side flow step} {t : Tables} {ms : List Begun} {c : Board} {i : stage_index.HostStageSlot}
    (old : HostStands net k) (feeds : Feeds net node time k.state.roce_selective side flow step t ms (tablesOf c))
    (senders : SendersStand net.stop_time_ns k.state.roce_selective t.senders k.state.stages.val) (stages : t.stages = k.state.stages.val)
    (next : t.next = k.state.next_payload_seq) (pairs : t.pairs = k.state.roce_selective)
    (less : ∀ p, OnTimer t.senders k.state.stages.val p → OnTimer k.state.generators.val k.state.stages.val p) :
    HostSteps net node k (k.after i c) := by
  obtain ⟨stands, within, fewer⟩ := feeds.stands (stages ▸ senders) (stages ▸ old.within)
  have counts := feeds.numbered.1
  rw [stages, next] at counts
  obtain ⟨same, controls⟩ := feeds.recovery
  rw [pairs] at same controls
  refine ⟨⟨stands.recorded same.record controls, within, ?_, old.gates⟩, fun j off => stages ▸ fewer j off,
    .trans (.still le_rfl less) counts⟩
  intro state is p mem
  have rows := same.receivers
  change (tablesOf c).pairs = some state at is
  rw [is] at rows
  obtain ⟨was, is', equal⟩ := Option.map_eq_some_iff.mp rows.symm
  exact old.receivers was is' p (by rw [equal]; exact mem)

end HostSteps

/-- **The plan `first`, and the starts after it.** -/
theorem PlanSteps.starts {node : event.NodeId} {time : U64} {side flow step} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board}
    {ms : List Begun} (one : PlanSteps net node k first)
    (feeds : Feeds net node time first.rest.state.roce_selective side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c)) :
    PlanSteps net node k (withStarts first i c ms) :=
  ⟨one.toHostSteps.trans (.fed one.stands feeds one.stands.senders rfl rfl rfl fun _ => id),
    fun o mem => (List.mem_append.mp mem).elim (one.away o) (feeds.numbered.2 o)⟩

section
variable {ready : Option event.PayloadId}

theorem wakes_away {out : Option (image.PacketDescriptor × Bool)} : ∀ o ∈ HostArm.wakes a out, o.kind ≠ .PacketArrival := by
  intro o mem
  unfold HostArm.wakes at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; simp
  · cases mem

theorem issues_away {timer : Option image.TcpTimerState} : ∀ o ∈ TcpSend.issues a timer ready, o.kind ≠ .PacketArrival := by
  cases timer <;> cases ready <;> simp [TcpSend.issues]

/-- The event of the next departure of a sender with BBR is a timer. -/
theorem departure_away {timer : Option image.TcpTimerState} {tick : Option scalar.ChildEmission} (leaves : ∀ c ∈ tick, c.kind = .PacingTimer) :
    ∀ o ∈ TcpSend.issues a timer ready ++ tick.toList, o.kind ≠ .PacketArrival := by
  intro o mem
  rcases List.mem_append.mp mem with mem | mem
  · exact issues_away o mem
  · rw [leaves o (Option.mem_toList.mp mem)]; simp

theorem token_away : ∀ o ∈ ready.toList.map fun p => (⟨a.target, .TxReady, p, a.key.time_ns⟩ : scalar.ChildEmission), o.kind ≠ .PacketArrival := by
  cases ready <;> simp

theorem reaction_away {out : Reaction} : ∀ o ∈ reactionOps a out ready, o.kind ≠ .PacketArrival := by
  have asked : ∀ o ∈ HostArm.asks a.target out.token out.tick out.deadline, o.kind ≠ .PacketArrival := by
    cases out.tick <;> cases out.deadline <;> simp [HostArm.asks]
  exact fun o mem => (List.mem_append.mp mem).elim (asked o) (token_away o)

end

/-- The counter after a call that makes at most one packet. -/
theorem made_grows {T : Type} {out : Option T} {next next' : U64} (made : match out with | none => next' = next | some _ => next'.val = next.val + 1) :
    next.val ≤ next'.val := by
  cases out with
  | none => exact (congrArg UScalar.val made).ge
  | some _ => exact made ▸ Nat.le_succ _

/-- The counter after the answer to a cut packet. -/
theorem trimmed_grows {node : event.NodeId} {count : U64} {st next : image.HostState} {packet : image.PacketDescriptor} {header : image.RoceTrimmedHeader}
    {r : roce_selective.RoceSelectiveReceiverState} {out : Option (image.PacketDescriptor × Bool)} (step : TrimmedReply node count st next packet header r out) :
    st.next_payload_seq.val ≤ next.next_payload_seq.val := by
  obtain ⟨reply, _, made⟩ := step default
  cases reply <;> cases out
  · exact (congrArg UScalar.val made.1).ge
  · exact made.elim
  · exact made.elim
  · obtain ⟨_, _, _, fresh, _⟩ := made
    exact fresh.2.1 ▸ Nat.le_succ _

/-- **Feedback at a queue pair.** -/
theorem PairPlans.steps (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (old : HostStands net input.privateState.rest)
    (quiet : Unheard content a input.privateState.rest) (does : PairPlans net content carried a input plan timer) :
    PlanSteps net a.target input.privateState.rest plan := by
  obtain ⟨packet, place, g, o, port, after, token, first, brings, at', own, does, left, link, rfl, _, rfl, _, how⟩ := does
  have mid : HostSteps net a.target input.privateState.rest { input.privateState.rest with state := { input.privateState.rest.state with
      generators := input.privateState.rest.state.generators.set place o.generator, pfc := port, roce_selective := o.selective } } :=
    .paired now one old at' left (quiet _ brings (answers_feedback does) _ _ at' own (answers_pair does)) rfl rfl rfl le_rfl
      (link.paused.trans does.waiting.2)
  rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, _, rfl⟩
  · exact ⟨mid, reaction_away⟩
  · exact .starts ⟨mid, reaction_away⟩ feeds

/-- **A packet from a link.** -/
theorem replies_steps {HPCC : Bool} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : hostReplies HPCC content carried .host input a plan timer) : PlanSteps net a.target input.privateState.rest plan := by
  have own' := now.occurs.image
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, rfl, _⟩ := does; exact ⟨.quiet old rfl rfl rfl le_rfl, by simp⟩
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    have ⟨index, stages, senders, records, grows, away, gates⟩ : input.privateState.rest.index = some i ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.state.generators = input.privateState.rest.state.generators ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective ∧
        input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val ∧ (∀ o ∈ first.ops, o.kind ≠ .PacketArrival) ∧
        first.rest.state.pfc.map (·.paused_by_controller) = input.privateState.rest.state.pfc.map (·.paused_by_controller) := by
      cases takes with
      | takes _ _ _ index _ _ _ _ _ counts => exact ⟨index, rfl, rfl, rfl, counts.2.2 ▸ Nat.le_succ _, wakes_away, rfl⟩
    have mid : PlanSteps net a.target input.privateState.rest first := ⟨.quiet old senders stages records grows gates, away⟩
    exact .starts mid (arrived.feeds (hosted_after now one joined index senders stages) mid.stands.senders rfl)
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, _, credits, counts, starts, rfl⟩ := does
    obtain ⟨path, stages, index, later, records, grows, away, gates⟩ : Path Sourced input.privateState.rest.state.generators.val
          first.rest.state.generators.val ∧
        first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective ∧
        input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val ∧ (∀ o ∈ first.ops, o.kind ≠ .PacketArrival) ∧
        first.rest.state.pfc.map (·.paused_by_controller) = input.privateState.rest.state.pfc.map (·.paused_by_controller) := by
      cases credits with
      | rests hears _ => exact ⟨Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec), rfl, hears.index, rfl, rfl,
          le_rfl, issues_away, rfl⟩
      | sends hears _ _ _ prepares =>
        have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
          rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
        exact ⟨(Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec)).trans
          (Path.at (mid _) (.tcp (tcp_prepared prepares).choose_spec)), rfl, hears.index, rfl, rfl,
          (Nat.le_add_right _ _).trans (TcpMade.prepared prepares).1.used.ge, issues_away, rfl⟩
    have mid : PlanSteps net a.target input.privateState.rest first := ⟨.others old path stages records grows gates, away⟩
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]; exact mid
    · exact .starts mid (records ▸ ack_feeds now one joined all old credits counts starts last)
  | sackAck =>
    rcases sack_heard now one joined old does with ⟨packet, step, first, ⟨position, nodes, rows, next, o, kept, ready, _, _, _, _, pre, W, _, made, _⟩, how⟩ |
      ⟨packet, step, first, ⟨position, nodes, rows, next, ready, _, _, _, _, place, run, _, made, _⟩, how⟩
    swap
    · obtain ⟨r, o, _, _, _, W, at', gens⟩ := bbr_fed now (fun g is => by
        obtain rfl : rows.gen = g := Option.some.inj (place.position.symm.trans is); exact place.flow) run
      have mid : PlanSteps net a.target input.privateState.rest first := by
        subst made
        refine ⟨.others old ?_ rfl rfl (W.used ▸ Nat.le_add_right _ _), departure_away fun c is => (congrArg (·.kind) (W.departs is).1)⟩
        change Path Sourced _ next.generators.val
        rw [gens]
        exact Path.at at' (Sourced.tcp W.kind)
      rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, rfl⟩
      · exact mid
      · exact .starts mid (by rw [made] at feeds ⊢; exact feeds)
    have mid : PlanSteps net a.target input.privateState.rest first := by
      subst made
      refine ⟨.others old ?_ rfl rfl ((Nat.le_add_right _ _).trans W.advance.ge), issues_away⟩
      change Path Sourced _ next.generators.val
      rw [W.frame]
      exact Path.at pre.position (.tcp (t := o.tcp) (by rw [W.generator]; rfl))
    rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, rfl⟩
    · exact mid
    · exact .starts mid (by rw [made] at feeds ⊢; exact feeds)
  | header =>
    obtain ⟨_, _, _, _, out, next, _, _, _, _, run, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply run
    have grows := trimmed_grows step
    exact ⟨.quiet old rfl rfl rfl grows, wakes_away⟩
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, answer, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, respond, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine .starts ⟨.quiet old rfl rfl rfl (made_grows (out := answer) ?_), wakes_away⟩ (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl)
    have made := answer_made respond
    cases answer with
    | none => exact made
    | some _ => exact made.2
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine ⟨.written old ?_ rfl rfl le_rfl fun p is => ?_, by simp [quietly]⟩
      swap
      · obtain ⟨i, h, c, there, kind, gate, waits⟩ := is
        simp only [quietly, resend, alloc.vec.Vec.set_val_eq] at there
        rcases at_place at' there with ⟨rfl, rfl⟩ | ⟨_, there⟩
        · exact ⟨_, g, c, at', kind, gate, waits⟩
        · exact ⟨i, h, c, there, kind, gate, waits⟩
      have := old.senders.tallied at' (quiet _ brings tallied.feedback.1 _ _ at' (now.occurs.named index found at')) count
      simpa [quietly, resend] using this
    · exact ⟨.quiet old rfl rfl rfl le_rfl, by simp [quietly]⟩
  | roceFeedback => exact (pair_plans now one joined told old quiet .inl does).steps now one old quiet
  | selectiveData =>
    obtain ⟨_, _, _, counted', _, _, r', _, _, _, answer, _, _, _, _, _, _, i, ms, c, _, _, data, look, _, _, arrive,
      respond, _, index, rfl, starts, rfl, _⟩ := does
    obtain ⟨sel, position, some', chosen, _, put⟩ := selective_lent look
    obtain ⟨sel', wrote, changed⟩ := put r' counted' (answer_packed respond).1
    rw [own', wrote] at starts
    rw [wrote]
    have mid : HostStands net { input.privateState.rest with state := { input.privateState.rest.state with
        roce_selective := some sel' } } := by
      refine ⟨?_, old.within, fun state is q mem => ?_, old.gates⟩
      · have := old.senders; rw [some'] at this; exact this.received changed
      · cases Option.some.inj is
        simp only [roce_selective.HostSelectiveRoceState.receivers, changed.rows, Slice.set_val_eq] at mem
        rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact old.receivers sel some' q mem
        · exact (arrive_received (old.receivers sel some' _ (List.mem_of_getElem? chosen.2)) data arrive).2
    refine .starts ⟨⟨⟨mid.senders, mid.within, mid.receivers, mid.gates⟩, fun _ => id, .still ?_ fun _ => id⟩, wakes_away⟩
      (starts.feeds (hosted_after now one joined index rfl rfl) mid.senders rfl)
    have made := (selective_answered respond).2.2
    split at made
    · exact (congrArg UScalar.val made.2.2.1).ge
    · obtain ⟨_, fresh, _⟩ := made; exact fresh.2.1 ▸ Nat.le_succ _
  | selectiveFeedback => exact (pair_plans now one joined told old quiet (.inr ∘ .inl) does).steps now one old quiet
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, step, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, receives, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine .starts ⟨.quiet old rfl rfl rfl (made_grows (out := step.feedback) ?_), wakes_away⟩ (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl)
    have made := (hpcc_received receives).2
    split at made
    · rename_i none'; rw [none']; exact made
    · rename_i some'; rw [some']; exact made.2.1
  | hpccFeedback => exact (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inl) does.2).steps now one old quiet
  | pause =>
    have gates := pause_gates old.gates remote phase does
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does
    exact ⟨⟨⟨old.senders, old.within, old.receivers, gates⟩, fun _ => id, .still le_rfl fun _ => id⟩, token_away⟩
  | credit =>
    have same := credit_gates does
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does
    exact ⟨.quiet old rfl rfl rfl le_rfl same, token_away⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    have feeds := Arrived.feeds (now.hosted one joined has (portIn input)) old.senders rfl ⟨stages, index, causes, counts, starts⟩
    exact ⟨.fed old feeds old.senders rfl rfl rfl fun _ => id, by simpa [startsPlan] using feeds.numbered.2⟩

/-- **A pacing timer of a stage.** -/
theorem paces_steps {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest)
    (one : OneSender net) (joined : Joined net) (staffed : Staffed net)
    (noticed : Announced net image timed a) (old : HostStands net input.privateState.rest) (does : Paces image timed .host input a plan) :
    PlanSteps net a.target input.privateState.rest plan := by
  have ticks : ∀ {message flow b mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a b mark →
      PlanSteps net a.target input.privateState.rest (tickPlan input a none b mark) := by
    intro message flow b mark gate does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, ⟨c', kind⟩, gated, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old gate does
    obtain ⟨_, kind'⟩ := constant_fixed (E.kept ⟨_, kind⟩ input.privateState.rest.state.roce_selective).1 kind
    -- The timer of the stage is over, so the sender waits for no packet.
    have over : ∀ p, ¬Awaits g' p := by
      rintro p ⟨is, _⟩
      cases E <;> simp [StageProof.finished, StageProof.sent] at is
    have step := HostSteps.fed (i := i) old feeds (old.senders.constant at' kind' fun free => absurd free gated) rfl rfl rfl
      fun p is => is.set fun _ _ => over p
    refine ⟨⟨⟨step.stands.senders, step.stands.within, step.stands.receivers, step.stands.gates⟩, step.fewer, step.counts⟩, fun o mem => ?_⟩
    refine (List.mem_append.mp mem).elim (fun mem => ?_) (feeds.numbered.2 o)
    cases E with
    | compute => simp at mem
    | message => obtain rfl := Option.some.inj (Option.mem_toList.mp mem); simp
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact ticks (by simp) does
  | message carries known notice does => exact ticks (fun _ => now.gated one (noticed carries _ known notice)) does

/-- **The timeout of the TCP senders of a host.** -/
theorem expiry_steps (now : OccursAt net slot input.privateState.rest) (old : HostStands net input.privateState.rest) (does : TcpTimeout.Timeouts input a plan) :
    PlanSteps net a.target input.privateState.rest plan := by
  cases does with
  | stale => exact ⟨.quiet old rfl rfl rfl le_rfl, by simp⟩
  | due _ R =>
    refine ⟨.others old ?_ rfl rfl ((Nat.le_add_right _ _).trans (TcpMade.prepared R.prepares).1.used.ge), issues_away⟩
    have := Path.set (R := Sourced) R.sender (.tcp (tcp_prepared R.prepares).choose_spec)
    rw [← R.stores] at this
    exact (Path.expired_loop (fun due => .tcp (tcp_expired due).choose_spec) _ _ R.expires).trans this
  | paced R leaves =>
    obtain ⟨_, _, _, W, at', gens⟩ := R.went now.occurs
    refine ⟨.others old ?_ ?_ ?_ ?_ ?_, departure_away leaves⟩
    · change Path Sourced _ (image.HostState.generators _).val
      rw [gens]
      exact Path.at at' (Sourced.tcp W.kind)
    · rw [W.left.frame]; rfl
    · rw [W.left.frame]; rfl
    · exact W.used ▸ Nat.le_add_right _ _
    · rw [W.left.frame]; rfl
  | repairs _ R =>
    obtain ⟨_, _, _, _, _, _, _, L⟩ := TcpTimeout.lapsed
      (fun g s at' kind => ((TcpCounts.counted_tcp kind).mp (now.occurs.counted g (List.mem_of_getElem? at'))).1.valid.control) R.steps
    have grows := L.used
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := L.frame
    refine ⟨.others old ?_ rfl rfl ((Nat.le_succ _).trans grows.ge), issues_away⟩
    exact gens ▸ Path.set L.sender (.tcp L.kind')

/-- **A departure event of a sender with BBR.** -/
theorem departure_steps {flow : event.FlowId} {req : Option scalar.SupersededTimer} (now : OccursAt net slot input.privateState.rest)
    (old : HostStands net input.privateState.rest) (does : TcpTimeout.Turns flow .Tick input a plan req) :
    PlanSteps net a.target input.privateState.rest plan := by
  obtain ⟨_, _, _, _, _, _, T, leaves, _, _, rfl⟩ := does
  obtain ⟨_, _, _, W, at', gens⟩ := T.went now.occurs
  refine ⟨.others old ?_ ?_ ?_ ?_ ?_, departure_away leaves⟩
  · change Path Sourced _ (image.HostState.generators _).val
    rw [gens]
    exact Path.at at' (Sourced.tcp W.kind)
  · rw [W.left.frame]; rfl
  · rw [W.left.frame]; rfl
  · exact W.used ▸ Nat.le_add_right _ _
  · rw [W.left.frame]; rfl

/-- **The packet has the size of its source**, if this is a constant source without a stage. -/
def Whole (k : HostArm.Kept) (d : image.PacketDescriptor) : Prop := ∀ {i : Nat} {g : image.FlowGeneratorState} {c},
  k.state.generators.val[i]? = some g → g.flow = d.flow → g.kind = .Constant c → Ungated k.state.stages.val i → d.size_bytes = c.packet_size_bytes

/-- **What a step sends to the host itself**: the next packet of a constant source, which has a new number. Such a step sets no timer of a
    stage. -/
def Homeward (net : image.SimulationImage) (a : Raw) (k k' : HostArm.Kept) (children : List DaysExecutor.Event) : Prop :=
  ∀ c ∈ children, c.kind = .packetArrival → c.target = a.target.val ∧
    Numbers a.target.val net.nodes.val.length k.state.next_payload_seq.val k'.state.next_payload_seq.val c.payload ∧
    ∀ p, OnTimer k'.state.generators.val k'.state.stages.val p → OnTimer k.state.generators.val k.state.stages.val p

theorem Homeward.none' {children : List DaysExecutor.Event} (away : ∀ c ∈ children, c.kind ≠ .packetArrival) : Homeward net a k k' children :=
  fun c mem is => absurd is (away c mem)

theorem kind_arrival {k : event.EventKind} (is : EventProof.kind k = .packetArrival) : k = .PacketArrival := by cases k <;> first | rfl | cases is

/-- A new event of a plan has the kind of its operation. -/
theorem emitted {seq : Nat} {ops : List scalar.ChildEmission} {c : DaysExecutor.Event} (mem : c ∈ emits a seq ops) :
    ∃ o ∈ ops, c.kind = EventProof.kind o.kind ∧ c.payload = o.payload.val ∧ c.target = o.target.val := by
  obtain ⟨i, fits, rfl⟩ := List.mem_mapIdx.mp mem
  exact ⟨_, List.getElem_mem fits, rfl, rfl, rfl⟩

theorem emits_away {seq : Nat} {ops : List scalar.ChildEmission} (away : ∀ o ∈ ops, o.kind ≠ .PacketArrival) :
    ∀ c ∈ emits a seq ops, c.kind ≠ .packetArrival := by
  intro c mem is
  obtain ⟨o, inside, kind, _⟩ := emitted mem
  exact away o inside (kind_arrival (kind.symm.trans is))

/-- **A packet at its source.** `fresh` says that it is no packet of a stage. So its source has no stage. -/
theorem injects_steps {brings : Raw → Seen} {marks : Mark} {seq : Nat} (now : OccursAt net slot input.privateState.rest)
    (sized : ∀ t d, brings a = some (t, d) → Whole input.privateState.rest d)
    (fresh : ¬OnTimer input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val a.payload.val)
    (old : HostStands net input.privateState.rest) (does : Injects brings marks carried .host input a plan) :
    HostSteps net a.target input.privateState.rest plan.rest ∧ Homeward net a input.privateState.rest plan.rest (emits a seq plan.ops) := by
  have woken : ∀ o ∈ sourceWake input a, o.kind ≠ .PacketArrival := by
    intro o mem
    unfold sourceWake at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; simp
    · cases mem
  obtain ⟨_, _, b, came, does, rfl⟩ := does
  cases does with
  | preloaded => exact ⟨.quiet old rfl rfl rfl le_rfl, .none' (emits_away woken)⟩
  | @constant position g g' nodes seq' _ generators next found _ at' size step _ stored =>
    rw [now.occurs.image] at step size
    obtain ⟨c, kind, status, _, token⟩ := constant_due step
    obtain ⟨c', kind'⟩ := constant_made step
    have free : Ungated input.privateState.rest.state.stages.val position.val := by
      by_contra gate
      exact fresh ⟨_, g, c, at', kind, gate, status, congrArg UScalar.val token⟩
    have good := constant_emits step kind (sized _ _ came at' (now.occurs.named found.choose_spec.1 found.choose_spec.2 at') kind free)
      (old.senders.constants at' kind free)
    cases kind'.symm.trans good.2.1
    have less : ∀ p, OnTimer generators.val input.privateState.rest.state.stages.val p →
        OnTimer input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val p := by
      rintro p ⟨i, h, c, there, kind, gate, waits⟩
      rw [stored] at there
      rcases at_place at' there with ⟨rfl, _⟩ | ⟨_, there⟩
      · exact absurd free gate
      · exact ⟨i, h, c, there, kind, gate, waits⟩
    have new := (Arrival.minted step).1
    have grows : input.privateState.rest.state.next_payload_seq.val ≤ seq'.val := by
      cases next with
      | none => exact (congrArg UScalar.val (show seq' = _ from new)).ge
      | some p => exact new.1 ▸ Nat.le_succ _
    refine ⟨.written old ?_ rfl rfl grows less, fun e mem is => ?_⟩
    · exact stored ▸ old.senders.constant at' kind' fun _ => good.2.2
    · obtain ⟨o, inside, kind, token, target⟩ := emitted mem
      refine (List.mem_append.mp inside).elim (fun mem => ?_) fun mem => absurd (kind_arrival (kind.symm.trans is)) (woken o mem)
      obtain ⟨⟨p, time⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
      refine ⟨target, ⟨_, le_rfl, (Nat.lt_succ_self _).trans_eq new.1.symm, ?_⟩, less⟩
      rw [token, ← size, Nat.add_comm, Nat.mul_comm]
      exact made new.2.1
  | tcp _ _ _ _ at' first _ _ prepares _ stored =>
    refine ⟨.others old ?_ rfl rfl ((Nat.le_add_right _ _).trans (TcpMade.prepared prepares).1.used.ge), .none' (emits_away issues_away)⟩
    have two := (Path.set (R := Sourced) at' (.tcp (first_tcp first).choose_spec)).trans
      (Path.set (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcp (tcp_prepared prepares).choose_spec))
    rw [List.set_set] at two
    exact stored ▸ two
  | @paced _ position g g1 _ _ charged _ host _ _ _ _ at' first _ mine charges steps leaves =>
    obtain ⟨_, _, _, _, tcp, gen, _, _, _, _, _, W, _, _, gens⟩ :=
      paced_went at' first mine charges steps (now.occurs.counted _ (List.mem_of_getElem? at')) now.occurs.agreed
    refine ⟨.others old ?_ ?_ ?_ (W.used ▸ Nat.le_add_right _ _) ?_, .none' (emits_away (departure_away fun c is => (leaves c is).2))⟩
    · change Path Sourced _ host.generators.val
      rw [gens]
      exact Path.set at' (Sourced.tcp W.kind)
    · rw [W.left.frame]; rfl
    · rw [W.left.frame]; rfl
    · rw [W.left.frame]; rfl
  | @sack _ position g g1 _ _ charged _ _ _ _ _ _ _ at' first _ charges steps =>
    have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    obtain ⟨one', _⟩ := TcpCounts.initial (now.occurs.counted _ (List.mem_of_getElem? at')) first
    obtain ⟨_, k', _, _, _, zs, B⟩ := TcpTimeout.first_window (fun k s at2 kind => by
      obtain rfl := Option.some.inj (at2.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans here)
    have grows := B.used
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := B.frame
    refine ⟨.others old ?_ rfl rfl ((Nat.le_add_right _ _).trans grows.ge), .none' (emits_away issues_away)⟩
    have two := (Path.set (R := Sourced) at' (.tcp (first_tcp first).choose_spec)).trans
      (Path.set (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcp B.kind'))
    rw [← show charged.val = _ from charges, ← gens] at two
    exact two

/-! ## The whole call -/

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id : Nat} {h : model.TransitionHandler} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- **What a call of a host leaves.** -/
structure CallSteps (net : image.SimulationImage) (a : Raw) (k : HostArm.Kept) (res : TransitionResult Rows .host) : Prop extends
    HostSteps net a.target k res.nextState.privateState.rest where
  homeward : Homeward net a k res.nextState.privateState.rest res.children

theorem PlanSteps.call {timer : Option ArmedTimer} {seq : Nat} (one : PlanSteps net a.target input.privateState.rest plan)
    (does : Follows input a mark seq plan res timer) : CallSteps net a input.privateState.rest res := by
  obtain ⟨state, sends, _⟩ := does
  refine ⟨by rw [state]; exact one.toHostSteps, .none' ?_⟩
  rw [sends]; exact emits_away one.away

theorem pair_away {s : ServiceProof.Service} {due dest next : U64} :
    ∀ c ∈ (servicePair s due dest next).map Recorded.wire, c.kind ≠ .packetArrival := by
  intro c mem is
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> cases is

/-- A packet of the queue that leaves changes no controller. -/
theorem spend_paused (k : HostArm.Kept) (packet : Seen) :
    (spend k packet).state.pfc.map (·.paused_by_controller) = k.state.pfc.map (·.paused_by_controller) := by
  change (HostArm.billed packet (rounded packet k.state.pfc)).map _ = _
  cases k.state.pfc with
  | none => rfl
  | some link => simp only [rounded, Option.map_some, HostArm.billed]; split <;> rfl

/-- **A wake-up of the transmitter**: the turn of a sender, or a packet of the queue leaves, or nothing does. -/
theorem wakes_steps {write} (writes : HeaderWrites write) (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (old : HostStands net input.privateState.rest)
    (call : Wakes r.image write (pathsOf r.values.chosen) (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallSteps net a input.privateState.rest res := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · obtain ⟨place, class', link, g, count, token, o, port, hop, target, turn, left⟩ := turns_of writes now (fun at' => old.senders.waits at') call
    have seats := now.attended
    rw [← now.occurs.image] at seats
    obtain ⟨mid, due, dest, next, _, _, sent⟩ := turn.children
    refine ⟨?_, .none' fun c mem => ?_⟩
    · rw [turn.state.2]
      cases left with
      | ordinary other left =>
        exact .paired now one old turn.sender left (old.senders.awake turn.sender (taken_waits seats turn.taken turn.sender) other)
          rfl rfl rfl (turn.issued ▸ Nat.le_succ _) turn.link'.paused
      | falcon _ kind same =>
        exact .others old (.at turn.sender (.falcon kind)) rfl same (turn.issued ▸ Nat.le_succ _) turn.link'.paused
    · rw [sent] at mem
      refine (List.mem_append.mp mem).elim (emits_away ?_ c) (pair_away c)
      cases o.new.tick <;> cases o.new.deadline <;> simp [HostArm.asks]
  · have one := serves_host call
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one one).mp call
    change p.layout = none at one
    simp only [idleFrame, Private.spend, one] at pick
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨.quiet old rfl rfl rfl le_rfl, .none' fun c mem => by cases mem⟩
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
      refine ⟨.quiet old rfl rfl rfl le_rfl (spend_paused _ _), .none' fun c mem is => ?_⟩
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with ahead | pair
      · have := (first x (Option.mem_toList.mp ahead)).kind
        rw [is] at this; cases this
      · exact pair_away _ (List.mem_map_of_mem pair) is

/-- **The timer of a queue pair.** -/
theorem alarms_steps (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (old : HostStands net input.privateState.rest)
    (call : Alarm.Alarms r.image (Renews (tokenFlow r.image) tickQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res ∨
      Alarm.Alarms r.image (Renews (tokenFlow r.image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallSteps net a input.privateState.rest res := by
  have rests : ∀ {place : Usize} {g} {new : Renewal}, input.privateState.rest.state.generators.val[place.val]? = some g →
      Left g.flow input.privateState.rest.state.roce_selective new → ¬Dormant input.privateState.rest.state.stages.val place.val →
      PairRests net a seq.val input place new res → HostSteps net a.target input.privateState.rest res.nextState.privateState.rest := by
    rintro place g new at' left awake ⟨port, rest, link, rfl, fires⟩
    rw [fires.state]
    exact .paired now one old at' left awake rfl rfl rfl le_rfl link.paused
  refine ⟨?_, .none' fun c mem is => ?_⟩
  · rcases call with call | call
    · obtain ⟨place, g, _, new, at', _, _, _, _, left, awake, does⟩ := pair_tick now old call
      exact rests at' left awake does
    · rcases pair_timeout now old call with ⟨place, g, new, at', _, _, _, left, awake, does⟩ | ⟨_, _, _, _, _, _, fires⟩
      · exact rests at' left awake does
      · rw [fires.state]; exact .quiet old rfl rfl rfl le_rfl
  · rcases call with call | call <;> rcases call.children c mem with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans is

/-- **What the run says of an event at the host `k`**, for the steps of its senders. -/
structure Heeds (r : Setting HeapT M A Y) (a : Raw) (k : HostArm.Kept) : Prop where
  time : a.key.time_ns.val ≤ r.net.stop_time_ns.val
  told : a.kind = .RemoteArrival → Told r.net r.values.content a
  quiet : a.kind = .RemoteArrival → Unheard r.values.content a k
  sized : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → Whole k d
  phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)
  fresh : a.kind = .PacketArrival → ¬OnTimer k.state.generators.val k.state.stages.val a.payload.val
  noticed : a.kind = .PacingTimer → Announced r.net r.image r.values.timed a

theorem Heeds.phase' {r : Setting HeapT M A Y} {k : HostArm.Kept} (heeds : Heeds r a k) (remote : a.kind = .RemoteArrival) : a.key.phase.val = 0 := by
  rw [heeds.phase, remote]; rfl

/-- **Each step of a host keeps its state**, in a run without Swift. -/
theorem host_steps (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallSteps r.net a input.privateState.rest res := by
  have ready : Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      CallSteps r.net a input.privateState.rest res := fun call =>
    wakes_steps unwritten now one old (by rw [writing_none]; exact call)
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      CallSteps r.net a input.privateState.rest res := by
    intro complete
    obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := (Completes.one (completes_host complete)).mp complete
    refine ⟨.quiet old rfl rfl rfl le_rfl, .none' fun c mem is => ?_⟩
    change c ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases is
    · cases mem
  cases h with
  | HostTxReady => exact ready call
  | SwitchTxReady => exact ready call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have arrives : a.kind = .PacketArrival := kind_injective (congrArg Prod.snd call.branch).symm
    have steps := injects_steps (seq := seq.val) now (heeds.sized arrives) (heeds.fresh arrives) old call.does
    obtain ⟨state, sends, _⟩ := queued_follows call
    exact ⟨by rw [state]; exact steps.1, by rw [state, sends]; exact steps.2⟩
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inr call)
    · exact (expiry_steps now old call.does).call (queued_follows call)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact (replies_steps now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old call.remote (heeds.phase' call.remote) call.does).call (answered_follows call)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      exact (departure_steps now old does).call follows
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inl call)
    · exact (paces_steps now one joined staffed (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old
        call.does).call (queued_follows call)
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

theorem ack_away {ack token due} :
    ∀ o ∈ ackOps a ack token due, o.kind ≠ .PacketArrival := by
  intro o mem
  refine (List.mem_append.mp mem).elim (wakes_away o) fun mem => ?_
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  simp

theorem falcon_ack_steps {image : SimulationImage Rows} (old : HostStands net input.privateState.rest)
    (does : falconAck image .host input a plan) : PlanSteps net a.target input.privateState.rest plan := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, issued, rfl, rfl⟩, rfl⟩ := does
  exact ⟨.quiet old rfl rfl rfl (issued_grows issued), ack_away⟩

theorem falcon_alarm_steps {image : SimulationImage Rows} (old : HostStands net input.privateState.rest)
    (call : FalconRings image h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallSteps net a input.privateState.rest res := by
  refine ⟨?_, .none' fun c mem is => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _, _, _, _, rfl⟩ := call
    obtain ⟨_, _, _, _, _, o, _, _, _, at', _, kind, _, placed⟩ := step
    cases o with
    | none => obtain ⟨rfl, _⟩ := placed; exact .quiet old rfl rfl rfl le_rfl
    | some new =>
      obtain ⟨_, ⟨_, _, _, _, _, seat, rfl⟩, _, spares, _⟩ := placed
      obtain ⟨_, last⟩ := falcon_changed kind spares.fixed
      exact .others old (.at at' (.falcon last)) rfl rfl le_rfl (reseat_gates seat)
  · rcases call.children c mem with ⟨⟨k | k, _⟩ | ⟨k, _⟩, _⟩ <;> cases k.symm.trans is

theorem falcon_replies_steps {label nodes spray} (now : OccursAt net slot input.privateState.rest)
    (one : OneSender net) (joined : Joined net) (old : HostStands net input.privateState.rest)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (does : falconAnswers content carried label nodes spray .host input a plan timer) :
    PlanSteps net a.target input.privateState.rest plan := by
  rcases does with data | reply
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, _, _, _, _, _, _, issued, index, made, arrived, rfl, _⟩ := data
    rw [now.occurs.image] at arrived
    have mid : PlanSteps net a.target input.privateState.rest first := by
      subst made
      exact ⟨.quiet old rfl rfl rfl (issued_grows issued), ack_away⟩
    exact .starts mid (arrived.feeds (hosted_after now one joined index (by rw [made]; rfl) (by rw [made]; rfl)) mid.stands.senders rfl)
  · obtain ⟨packet, place, i, g, out, ends, after, token, c, ms, first, _, index, finds, at', heard,
        ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := reply
    rw [now.occurs.image] at heard starts
    obtain ⟨flow, ⟨_, kind⟩, sel, link⟩ := falcon_heard_fields time heard
    have mid : PlanSteps net a.target input.privateState.rest first := by
      subst made
      exact ⟨.others old (.at at' (.falcon kind)) rfl sel le_rfl
        ((reseat_gates seat).trans (congrArg _ link)), reaction_away⟩
    have stands := old.senders.others (.set at' (.falcon kind))
    rcases follows_feeds now one joined index finds at' flow (fun _ is => by cases is.symm.trans kind)
        (by rw [made]) (by rw [made]) old.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
    · rw [withStarts_quiet (by rw [made]; exact index) (by rw [made])]
      exact mid
    · apply PlanSteps.starts mid
      have eq : first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by rw [made]; exact sel
      rw [eq]; exact feeds

/-- **A packet from a link**, in a run with Swift. -/
theorem swift_replies_steps {label nodes spray} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (does : swiftReplies content carried (falconAnswers content carried label nodes spray) .host input a plan timer) :
    PlanSteps net a.target input.privateState.rest plan := by
  obtain ⟨packet, _, does⟩ := does
  have data : swiftDataReplies content .host input a plan timer → PlanSteps net a.target input.privateState.rest plan := fun does => by
    obtain ⟨_, _, _, _, _, _, _, _, out, _, _, _, _, _, _, _, _, _, _, _, run, rfl, _⟩ := does
    refine ⟨.quiet old rfl rfl rfl (made_grows (out := out.reply) ?_), fun o mem => (List.mem_append.mp mem).elim (wakes_away o) fun mem => ?_⟩
    · have made := (swift_received run).2.2
      split at made
      · rename_i none'; rw [none']; exact made
      · rename_i some'; rw [some']; exact made.2.1
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); simp
  have pairs : pairReplies content carried swiftHears .host input a plan timer → PlanSteps net a.target input.privateState.rest plan :=
    fun does => (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inr) does).steps now one old quiet
  have rest : hostReplies false content carried .host input a plan timer → PlanSteps net a.target input.privateState.rest plan :=
    replies_steps now one joined all told quiet old remote phase
  have special : falconAnswers content carried label nodes spray .host input a plan timer → PlanSteps net a.target input.privateState.rest plan :=
    falcon_replies_steps now one joined old time
  cases kind : packet.kind <;> rw [kind] at does <;> first | exact data does | exact pairs does | exact rest does | exact special does

/-- **Each step of a host keeps its state**, in a run with Swift. -/
theorem swift_steps (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallSteps r.net a input.privateState.rest res := by
  cases h with
  | HostTxReady => exact wakes_steps stamped_writes now one old call
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · exact falcon_alarm_steps old call
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inr call)
    · exact (expiry_steps now old call.does).call (queued_follows call)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact (swift_replies_steps now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old call.remote (heeds.phase' call.remote) heeds.time call.does).call (answered_follows call)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      exact (departure_steps now old does).call follows
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact falcon_alarm_steps old call
      · exact (falcon_ack_steps old call.does).call (queued_follows call)
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_steps now one old (.inl call)
    · refine PlanSteps.call ?_ (queued_follows call)
      obtain ⟨own, b, mark, does, rfl⟩ := call.does
      cases does with
      | sender does => exact paces_steps now one joined staffed (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old ⟨own, b, mark, does, rfl⟩
      | drain _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
        refine ⟨.quiet old rfl rfl rfl le_rfl, fun o mem => ?_⟩
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); simp
  | SwitchTxReady => exact host_steps (h := .SwitchTxReady) now one joined all staffed heeds old call
  | HostTxComplete => exact host_steps (h := .HostTxComplete) now one joined all staffed heeds old call
  | SwitchTxComplete => exact host_steps (h := .SwitchTxComplete) now one joined all staffed heeds old call
  | HostPacketArrival => exact host_steps (h := .HostPacketArrival) now one joined all staffed heeds old call
  | SwitchRemoteArrival => exact host_steps (h := .SwitchRemoteArrival) now one joined all staffed heeds old call

end

end DispatchProof.OnSpec
