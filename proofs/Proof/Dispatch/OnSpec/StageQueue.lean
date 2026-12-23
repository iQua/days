import Proof.Dispatch.OnSpec.StageCalls

/-! # What joins the queue of a host with stages

A pair whose stage has not started has sent nothing, so no data packet of its flow exists, and no feedback for it. `Tame W` says that
no data and no feedback of a flow in `W` waits in a queue. This file proves that each call of a host keeps it, if `W` holds of no
flow whose sender may send, and of no packet that arrives. `StageWaits` puts the hosts and the switches together, with the flows of
the pairs that sleep as `W`. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Data or feedback of a flow. The other kinds are frames of the link, messages of stages and tokens. -/
def Carrying (k : PacketKind) : Prop := k = .data ∨ k = .feedback

/-- **No data and no feedback of a flow in `W` waits.** -/
def Tame (W : event.FlowId → Prop) (w : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ w → Carrying (kindOf d.kind) → ¬W d.flow

variable {W : event.FlowId → Prop}

theorem Tame.line {time : U64} : ∀ {ds : List image.PacketDescriptor} {l : List Nat × List Seen}, Tame W l.2 → (∀ d ∈ ds, Carrying (kindOf d.kind) → ¬W d.flow) →
    Tame W (line time l ds).2
  | [], _, old, _ => old
  | p :: ds, l, old, new => by
    refine Tame.line (ds := ds) (l := enter time l p) (fun t d mem is => ?_) fun d mem => new d (List.mem_cons_of_mem _ mem)
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq; exact new p List.mem_cons_self is
    · exact old t d mem is

/-- No TCP sender of the list has a flow in `W`. -/
def Tcps (W : event.FlowId → Prop) (l : List image.FlowGeneratorState) : Prop := ∀ (i : Nat) g t, l[i]? = some g → g.kind = .Tcp t → ¬W g.flow

theorem Tcps.set {l : List image.FlowGeneratorState} (old : Tcps W l) (p : Nat) {g' : image.FlowGeneratorState} (new : ∀ t, g'.kind = .Tcp t → ¬W g'.flow) :
    Tcps W (l.set p g') := by
  intro i g t at' kind
  by_cases eq : p = i
  · subst eq
    by_cases inside : p < l.length
    · rw [List.getElem?_set_self inside] at at'; cases at'; exact new t kind
    · rw [List.getElem?_eq_none (by simpa using inside)] at at'; cases at'
  · rw [List.getElem?_set_ne eq] at at'; exact old i g t at' kind

/-! ## The starts -/

variable {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}

/-- A start queues only segments of its own TCP sender, and makes no new TCP sender. -/
theorem Launches.queued {g : image.FlowGeneratorState} {s : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {m : Begun}
    (launch : Launches net node now sel g s next port m port') :
    (port'.queue = line now port.queue m.burst ∧ ∀ d ∈ m.burst, d.flow = g.flow ∧ ∃ t, g.kind = .Tcp t) ∧
      ∀ t, m.sender.kind = .Tcp t → m.sender.flow = g.flow ∧ ∃ t, g.kind = .Tcp t := by
  cases launch with
  | timer => exact ⟨⟨rfl, by simp⟩, fun t is => ⟨rfl, t, is⟩⟩
  | pair => exact ⟨⟨rfl, by simp⟩, fun t is => by cases is⟩
  | selective => exact ⟨⟨rfl, by simp⟩, fun t is => by cases is⟩
  | hpcc => exact ⟨⟨rfl, by simp⟩, fun t is => by cases is⟩
  | window kind _ batch _ queue =>
    refine ⟨⟨queue, fun d mem => ⟨?_, _, kind⟩⟩, fun _ _ => ⟨rfl, _, kind⟩⟩
    have all : ∀ {l : List image.PacketDescriptor} {m}, List.Forall₂ TcpProof.Host.wire l m → ∀ d ∈ l, ∃ x ∈ m, TcpProof.Host.wire d x := by
      intro l m two
      induction two with
      | nil => simp
      | cons h _ ih =>
        intro d mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, List.mem_cons_self, h⟩
        · obtain ⟨x, there, is⟩ := ih d mem; exact ⟨x, List.mem_cons_of_mem _ there, is⟩
    obtain ⟨x, there, is, _⟩ := all batch.data d mem
    have own : ∀ {l owner nodes flow time seq cursor}, x ∈ TcpHost.fresh owner nodes flow time seq cursor l → x.flow = flow := by
      intro l
      induction l with
      | nil => intro _ _ _ _ _ _ mem; simp [TcpHost.fresh] at mem
      | cons n ns ih =>
        intro _ _ _ _ _ _ mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact ih mem
    have flow : x.flow = g.flow.val := own (by simpa [TcpProof.Host.batch, TcpProof.Host.retryOf, TcpHost.burst] using there)
    unfold TcpProof.Host.carries at is
    split at is
    · cases is; exact UScalar.eq_of_val_eq flow
    · cases is

/-- **All starts of one event** make only segments of TCP senders of the host. -/
theorem Launched.bursts {t t' : Tables} {ms : List Begun} (all : Launched net node now sel t ms t') (quiet : Tcps W t.senders) :
    ∀ d ∈ ms.flatMap Begun.burst, ¬W d.flow := by
  induction all with
  | done => simp
  | @more t t' m ms p g s port first sender stage launch rest ih =>
    obtain ⟨⟨_, own⟩, kept⟩ := launch.queued
    intro d mem
    rw [List.flatMap_cons] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨flow, t0, kind⟩ := own d mem
      rw [flow]; exact quiet p g t0 sender kind
    · refine ih (quiet.set p fun t is => ?_) d mem
      obtain ⟨flow, t0, kind⟩ := kept t is
      rw [flow]; exact quiet p g t0 sender kind

/-- They join the queue in this order. -/
theorem Launched.tame {t t' : Tables} {ms : List Begun} (all : Launched net node now sel t ms t') (quiet : Tcps W t.senders)
    (old : Tame W t.port.queue.2) : Tame W t'.port.queue.2 := by
  induction all with
  | done => exact old
  | @more t t' m ms p g s port first sender stage launch rest ih =>
    obtain ⟨⟨queue, own⟩, kept⟩ := launch.queued
    refine ih (quiet.set p fun t is => ?_) ?_
    · obtain ⟨flow, t0, kind⟩ := kept t is
      rw [flow]; exact quiet p g t0 sender kind
    · change Tame W port.queue.2
      rw [queue]
      refine old.line fun d mem _ => ?_
      obtain ⟨flow, t0, kind⟩ := own d mem
      rw [flow]; exact quiet p g t0 sender kind

theorem Feeds.bursts {side flow step} {t t' : Tables} {ms : List Begun} (all : Feeds net node now sel side flow step t ms t') (quiet : Tcps W t.senders) :
    ∀ d ∈ ms.flatMap Begun.burst, ¬W d.flow := by
  obtain ⟨_, _, ⟨_, rfl, _⟩ | starts⟩ := all
  · simp
  · exact starts.bursts quiet

theorem Feeds.tame {side flow step} {t t' : Tables} {ms : List Begun} (all : Feeds net node now sel side flow step t ms t') (quiet : Tcps W t.senders)
    (old : Tame W t.port.queue.2) : Tame W t'.port.queue.2 := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact old
  · exact starts.tame quiet old

/-! ## The table of the senders -/

theorem openings_table {b c : Board} {ms : List Begun} (all : Openings net node now sel b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  induction all with
  | done => rfl
  | more one _ ih => obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := one; exact ih.trans (refresh_table run)

theorem ensues_table {b c : Board} {ms : List Begun} (all : Ensues net node now sel b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  rcases all with ⟨_, _, rfl⟩ | ⟨_, all⟩
  · rfl
  · exact openings_table all

theorem arrived_table {flow progress} {b c : Board} {ms : List Begun} (all : Arrived net node now sel flow progress b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, _, counts, all⟩ := all
  exact (ensues_table all).trans (noted (fixed := plannedOf) (fun _ _ => rfl) counts).2.2.1

theorem ends_table {ack number origin bytes} {b c : Board} (ends : PairEnds net ack number origin bytes b c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, ends⟩ := ends
  split at ends
  · rw [ends]
  · obtain ⟨_, _, _, _, _, run, rfl⟩ := ends
    exact (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1

theorem step_table {packet last} {b c : Board} (step : PairStep net packet last b c) : c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairStep at step
  split at step
  · rw [step]
  · exact ends_table step

theorem follows_table {ended ack} {b c : Board} {ms : List Begun} (all : PairFollows net node now sel ended ack b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairFollows at all
  split at all
  · obtain ⟨_, rfl⟩ := all; rfl
  · obtain ⟨_, ends, starts⟩ := all; exact (ensues_table starts).trans (ends_table ends)

theorem ticks_table {message flow b mark} {k : HostArm.Kept} {port : TcpBurst.Port} {a : Raw} (does : StageTicks message flow k port a b mark) :
    (reindex k.index mark).map (·.index.generators_by_flow) = k.index.map (·.index.generators_by_flow) := by
  obtain ⟨slot, _, _, _, _, _, _, _, _, _, _, _, has, _, _, _, run, _, starts, _, rfl⟩ := does
  rw [has]
  exact congrArg some ((ensues_table starts).trans (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1)

/-! ## The packets that arrive -/

/-- **The flow of a sender that does not sleep is not in `W`.** -/
def Awake (W : event.FlowId → Prop) (s₀ : image.HostState) (k : HostArm.Kept) : Prop :=
  ∀ (i : Nat) g, k.state.generators.val[i]? = some g → ¬Sleeps s₀ k.state.stages.val i → ¬W g.flow

/-- The table by which the host finds its senders. -/
def finder (k : HostArm.Kept) : Option stage_index.KeyedList := k.index.map (·.index.generators_by_flow)

/-- **What a call of a host does to its queue and to its table of senders.** -/
structure Adds (W : event.FlowId → Prop) (k rest : HostArm.Kept) (waiting : List Seen) : Prop where
  tame : Tame W waiting
  table : finder rest = finder k

theorem stored_flow {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} (run : scalar.tcp.store g t = ok g') : g'.flow = g.flow := by
  have all : Sizes.Holds (scalar.tcp.store g t) fun g' => g'.flow = g.flow := by
    unfold scalar.tcp.store
    unwind
    rfl
  exact all _ run

theorem fed_flow {g : image.FlowGeneratorState} {node : event.NodeId} {res : core.result.Result Unit scalar.ExecutionError × image.FlowGeneratorState}
    (run : scalar.apply_generator_feedback g node = ok res) : res.2.flow = g.flow := by
  have all : Sizes.Holds (scalar.apply_generator_feedback g node) fun res => res.2.flow = g.flow := by
    unfold scalar.apply_generator_feedback
    unwind
    all_goals rfl
  exact all _ run

theorem heard_flow {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack} {full : Bool}
    {g g' : image.FlowGeneratorState} {note}
    (run : scalar.tcp.feedback DCTCP node key flow h full g = ok (.Ok note, g')) : g'.flow = g.flow := by
  have all : Sizes.Holds (scalar.tcp.feedback DCTCP node key flow h full g) fun res => ∀ t, res.1 = .Ok t → res.2.flow = g.flow := by
    unfold scalar.tcp.feedback
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact (stored_flow ‹_›).trans (fed_flow ‹_›)
  exact all _ run _ rfl

section
variable {s₀ : image.HostState} {HPCC : Bool} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw}

/-- A TCP sender never sleeps. -/
theorem Awake.tcps (awake : Awake W s₀ input.privateState.rest) (old : Sided net s₀ input.privateState.rest) :
    Tcps W input.privateState.rest.state.generators.val := by
  intro i g t at' kind
  refine awake i g at' fun sleeps => ?_
  obtain ⟨r, is, _⟩ := old.1.asleep i g sleeps at'
  cases kind.symm.trans is

/-- The counts and the starts after the step `first`. -/
theorem Adds.fed {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step}
    (has : input.privateState.rest.index = some i) (tame : Tame W first.waiting) (tcps : Tcps W first.rest.state.generators.val)
    (starts : ms = [] ∧ c = boardAfter input first i ∨
      Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c))
    (table : c.index.generators_by_flow = i.index.generators_by_flow) :
    Adds W input.privateState.rest (withStarts first i c ms).rest (withStarts first i c ms).waiting := by
  refine ⟨?_, by unfold finder; rw [has]; exact congrArg some table⟩
  rcases starts with ⟨_, rfl⟩ | feeds
  · exact tame
  · exact feeds.tame tcps tame

/-- **The queue after a packet that arrives.** Answers are for the flow of the packet, and new segments for the flow of a TCP sender. -/
theorem Adds.replies (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (old : Sided net s₀ input.privateState.rest) (awake : Awake W s₀ input.privateState.rest)
    (came : ∀ packet, Brings content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow) (tame : Tame W input.privateState.waiting)
    (does : hostReplies HPCC content carried .host input a plan timer) : Adds W input.privateState.rest plan.rest plan.waiting := by
  have own' := now.occurs.image
  have tcps := awake.tcps old
  have answer : ∀ {state wake out echoes hops mark ends}, (∀ r, out.map (·.1) = some r → ¬W r.flow) →
      Tame W (settles input a state wake out echoes hops mark ends).waiting := by
    intro state wake out echoes hops mark ends new
    exact Tame.line tame fun d mem _ => new d (Option.mem_toList.mp mem)
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact ⟨tame, rfl⟩
  | dcqcn =>
    obtain ⟨packet, _, _, _, _, _, _, _, _, _, _, out, brings, data, _, _, _, _, _, run, rfl, _⟩ := does
    refine ⟨answer fun r is => ?_, rfl⟩
    have made := (notify_made data run).2
    cases out with
    | none => cases is
    | some p =>
      cases is
      obtain ⟨_, _, _, _, flow⟩ := made
      rw [flow]; exact came packet brings (.inl (by rw [data]; rfl))
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    have table := arrived_table arrived
    rw [own'] at arrived
    cases takes with
    | takes brings data _ index =>
      refine .fed index (answer fun r is => ?_) tcps (.inr (arrived.feeds (hosted_after now one joined index rfl rfl) rfl)) table
      cases is
      exact came packet brings (.inl (by rw [data]; rfl))
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
    have off : ∀ {flow i position g g' note l}, Hears (Brings content) input.privateState.rest a packet header flow i position g g' note l →
        ¬W packet.flow ∧ g'.flow = packet.flow ∧ input.privateState.rest.index = some i := fun H =>
      ⟨came packet H.brought (.inr (by rw [H.kind]; rfl)), (heard_flow H.step).trans (now.occurs.named H.index H.first H.sender), H.index⟩
    obtain ⟨index, waits, senders, stages, index', later⟩ : input.privateState.rest.index = some i ∧ Tame W first.waiting ∧
        Tcps W first.rest.state.generators.val ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧
        first.join.later = [] := by
      cases credits with
      | rests hears _ =>
        obtain ⟨free, flow, index⟩ := off hears
        refine ⟨index, tame, ?_, rfl, index, rfl⟩
        change Tcps W (input.privateState.rest.state.generators.set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        exact tcps.set _ fun _ _ => flow ▸ free
      | sends hears _ _ _ prepares =>
        obtain ⟨free, flow, index⟩ := off hears
        obtain ⟨made, flow'⟩ := TcpMade.prepared prepares
        refine ⟨index, Tame.line tame fun d mem _ => ?_, ?_, rfl, index, rfl⟩
        · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
          rw [(made.each j _ (List.getElem?_eq_getElem inside)).2.1]; exact free
        · change Tcps W ((input.privateState.rest.state.generators.set _ _).set _ _).val
          rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
          exact (tcps.set _ fun _ _ => flow ▸ free).set _ fun _ _ => by rw [flow', flow]; exact free
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index' later)
        simp only [boardAfter, stages]
      rw [quiet]
      exact ⟨waits, by unfold finder; rw [index, index']⟩
    · exact .fed index waits senders (.inr (ack_feeds now one joined all old.2 credits counts starts last))
        ((ensues_table starts).trans (step_table counts))
  | roceData =>
    obtain ⟨packet, header, _, _, _, _, _, _, _, reply, _, _, _, _, _, _, out, i, ms, c, _, brings, data, _, _, _, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (answer fun r is => ?_) tcps (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl)) table
    cases reply with
    | none => cases carries; cases is
    | some reply =>
      obtain ⟨made, run, rfl⟩ := carries
      cases is
      rw [(reply_made run).2.2.2]; exact came packet brings (.inl (by rw [data]; rfl))
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ⟨tame, rfl⟩
  | cnp => obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does; exact ⟨tame, rfl⟩
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, i, g, out, c, ms, first', brings, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    have table := follows_table starts
    rw [own'] at starts
    have K := HostArm.Reacts.fixed step
    have other : ∀ t, out.generator.kind ≠ .Tcp t := fun t is => by cases K.2.symm.trans is
    refine .fed index tame ?_ ((follows_feeds now one joined index found at' K.1 other rfl old.2 rfl starts).imp And.right And.right) table
    change Tcps W (input.privateState.rest.state.generators.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]; exact tcps.set _ fun t is => absurd is (other t)
  | selectiveData =>
    obtain ⟨packet, _, sel, _, _, _, _, _, _, reply, _, _, _, _, _, out, i, ms, c, _, brings, data, _, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (answer fun r is => ?_) tcps (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl)) table
    cases reply with
    | none => cases carries; cases is
    | some reply =>
      obtain ⟨made, run, rfl⟩ := carries
      cases is
      have flow : made.flow = packet.flow := by cases same run; rfl
      rw [flow]; exact came packet brings (.inl (by rw [data]; rfl))
  | selectiveFeedback =>
    obtain ⟨packet, said, position, i, g, out, c, ms, _, brings, spoken, index, found, at', step, rfl, starts, rfl, _⟩ := does
    have table := follows_table starts
    rw [own'] at starts
    have K := SelectiveReacts.keeps (now.occurs.named index found at') step
    have other : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    refine .fed index tame ?_ ((follows_feeds now one joined index found at' K.flow other rfl old.2 rfl starts).imp And.right And.right) table
    change Tcps W (input.privateState.rest.state.generators.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]; exact tcps.set _ fun t is => absurd is (other t)
  | hpccData =>
    obtain ⟨on, packet, _, _, _, _, _, _, _, step, _, _, _, _, _, i, ms, c, _, brings, data, _, _, _, _, _, run, _, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (answer fun r is => ?_) tcps (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl)) table
    have made := (hpcc_received run).2
    cases reply : step.feedback with
    | none => rw [reply] at is; cases is
    | some f =>
      rw [reply] at is made
      cases is
      rw [made.2.2.2.2]; exact came packet brings (.inl (by rw [data]; rfl))
  | hpccFeedback =>
    obtain ⟨on, packet, header, nack, hops, position, i, g, out, c, ms, _, brings, what, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    have table := follows_table starts
    rw [own'] at starts
    obtain ⟨q, K⟩ := step.keeps
    have other : ∀ t, out.generator.kind ≠ .Tcp t := fun t is => by cases K.after.symm.trans is
    refine .fed index tame ?_ ((follows_feeds now one joined index found at' K.flow other rfl old.2 rfl starts).imp And.right And.right) table
    change Tcps W (input.privateState.rest.state.generators.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]; exact tcps.set _ fun t is => absurd is (other t)
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, _, _, resumed, rfl, _⟩ := does
    exact ⟨tame, rfl⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after, _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    exact ⟨tame, rfl⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    have table := (ensues_table starts).trans (noted (fixed := plannedOf) (fun _ _ => rfl) counts).2.2.1
    rw [own'] at starts
    refine ⟨?_, by unfold finder; rw [has]; exact congrArg some table⟩
    exact (Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩).tame tcps tame

/-! ## The other calls -/

theorem constant_plain {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {next next' nodes stop : U64} {o}
    (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : ∀ r, g.kind ≠ .Roce r := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → ∀ r, g.kind ≠ .Roce r := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (intro r is; simp_all)
  exact all _ run _ rfl

theorem timeout_flow {node : event.NodeId} {a : Raw} {g g' : image.FlowGeneratorState} {hit}
    (run : scalar.tcp.timeout g node a = ok (some hit, g')) : hit.1 = g.flow ∧ ∃ t, g.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.timeout g node a) fun res => ∀ hit, res.1 = some hit → hit.1 = g.flow ∧ ∃ t, g.kind = .Tcp t := by
    unfold scalar.tcp.timeout
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨rfl, _, ‹_›⟩)
  exact all _ run _ rfl

/-- The flow whose timer is due is the flow of a TCP sender of the host. -/
theorem expired_flow {node : event.NodeId} {a : Raw} (gs : Slice image.FlowGeneratorState) (i : Usize)
    {hit : event.FlowId × U64 × scalar.TcpTransitionRecord} {gs' : Slice image.FlowGeneratorState}
    (run : scalar.tcp.expire_loop gs node a i = ok (some hit, gs')) :
    ∃ (j : Nat) (g : image.FlowGeneratorState) (t : image.TcpGenerator), gs.val[j]? = some g ∧ g.kind = .Tcp t ∧ hit.1 = g.flow := by
  rw [scalar.tcp.expire_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  · rename_i lt
    have slot : gs.val[i.val]? = some gs.val[i.val] := List.getElem?_eq_getElem lt
    have get : gs.index_mut_usize i = ok (gs.val[i.val], gs.set i) := by
      simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, slot]
    simp only [get, bind_ok, uncurry] at run
    obtain ⟨⟨hit, g'⟩, due, run⟩ := bound run
    cases hit with
    | some hit =>
      simp only [core.option.Option.is_some, Option.isSome] at run
      cases same run
      obtain ⟨flow, t, kind⟩ := timeout_flow due
      exact ⟨_, _, t, slot, kind, flow⟩
    | none =>
      have same' := still_timer due
      subst same'
      have : gs.set i gs.val[i.val] = gs := by rw [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
      simp only [core.option.Option.is_some, Option.isSome] at run
      obtain ⟨j, add, run⟩ := bound run
      have next : j.val = i.val + 1 := by
        obtain ⟨j', add', step⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        cases same (add.symm.trans add'); exact step
      rw [this] at run
      exact expired_flow gs j run
  · cases same run
termination_by gs.val.length - i.val
decreasing_by omega

/-- **The table of the host finds a sender for the flow of each of its senders.** -/
def Covers (k : HostArm.Kept) : Prop :=
  ∀ l, finder k = some l → ∀ (i : Nat) g, k.state.generators.val[i]? = some g → stage_index.KeyedList.first_position l g.flow ≠ ok none

/-- The timers of a host queue only packets of senders that do not sleep. -/
theorem Adds.paces {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀)
    (old : Sided net s₀ input.privateState.rest) (awake : Awake W s₀ input.privateState.rest) (tame : Tame W input.privateState.waiting)
    (does : Paces HPCC image timed .host input a plan) : Adds W input.privateState.rest plan.rest plan.waiting := by
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have tcps := awake.tcps old
  have ticks : ∀ {message flow b mark}, StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Adds W input.privateState.rest (takes input a none b mark).rest (takes input a none b mark).waiting := by
    intro message flow b mark does
    have table := ticks_table does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, constant, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old.2 does
    refine ⟨?_, table⟩
    refine Tame.line tame fun d mem _ => feeds.bursts ?_ d mem
    refine tcps.set _ fun t is => ?_
    obtain ⟨_, is'⟩ := constant
    cases E with
    | compute => cases is'.symm.trans is
    | message => simp [StageProof.sent, is'] at is
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | pair _ _ does =>
    obtain ⟨found, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
    have own := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
    have made := ((PairTick.ticked step).packet d (Option.mem_toList.mp mem)).1
    rw [show d.flow = g.flow from made.trans own.symm]
    refine awake _ g at' fun sleeps => ?_
    obtain ⟨r, kind, still, _, bare⟩ := old.1.sleeper sleeps at'
    subst own
    obtain ⟨back, borrow⟩ := plain _ bare
    obtain rfl := found_same which borrow
    rw [kind] at step
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := bound step
    cases same done
    obtain ⟨_, _, _, _, _, armed, _⟩ := PairTick.go_back_n_ticked step
    exact absurd (still.armed.symm.trans (armed_tick kind armed).tick) (by simp)
  | source _ _ _ does =>
    obtain ⟨source, position, g, o, _, _, _, owner, at', step, rfl, rfl⟩ := does
    refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
    obtain ⟨i, owners, has, read, ⟨f, head⟩, _⟩ := owner
    split at mem
    case isFalse => simp [HostArm.joining] at mem
    simp only [HostArm.joining, Option.toList_some, List.singleton_append, List.mem_singleton] at mem
    rw [mem, ← now.occurs.named has (owner_first read head) at']
    refine awake _ g at' fun sleeps => ?_
    obtain ⟨r, kind, _⟩ := old.1.asleep _ g sleeps at'
    exact sourceless kind step
  | compute _ _ _ _ does => exact ticks does
  | message _ _ _ does => exact ticks does

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host queues only packets of flows that are not in `W`.** -/
theorem Adds.step {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Sided net s₀ input.privateState.rest) (awake : Awake W s₀ input.privateState.rest) (covers : Covers input.privateState.rest)
    (came : h = .HostRemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow)
    (home : h = .HostPacketArrival → ∀ t d, r.brings a = some (t, d) → W d.flow →
      ∃ (i : Nat) (g : image.FlowGeneratorState), input.privateState.rest.state.generators.val[i]? = some g ∧
        Sleeps s₀ input.privateState.rest.state.stages.val i ∧ g.flow = d.flow)
    (tame : Tame W input.privateState.waiting) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  have tcps := awake.tcps old
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨tame, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      exact ⟨fun t d mem => tame t d (List.mem_of_mem_eraseIdx mem), rfl⟩
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact ⟨tame, rfl⟩
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨t, d, b, brought, does, planned⟩ := call.does
    rw [planned]
    -- A packet of a flow in `W` would be of a sender that sleeps, and the index finds this sender.
    have quiet : ∀ {position : Usize} {g}, input.privateState.rest.finds d.flow (some position) →
        input.privateState.rest.state.generators.val[position.val]? = some g → (∀ r, g.kind ≠ .Roce r) → ¬W d.flow := by
      intro position g found at' plain bad
      have own := now.occurs.named found.choose_spec.1 found.choose_spec.2 at'
      rw [← own] at bad
      refine awake _ g at' (fun sleeps => ?_) bad
      obtain ⟨r, kind, _⟩ := old.1.asleep _ g sleeps at'
      exact plain r kind
    refine ⟨Tame.line tame ?_, rfl⟩
    cases does with
    | preloaded alone =>
      intro p mem _ bad
      obtain rfl : p = _ := by simpa using mem
      obtain ⟨i, g, at', _, own⟩ := home rfl t d brought bad
      obtain ⟨x, has, run⟩ := alone
      refine covers _ (by unfold finder; rw [has]; rfl) i g at' ?_
      rw [own]
      change stage_index.HostStageIndex.first_generator x.index d.flow = _ at run
      unfold stage_index.HostStageIndex.first_generator at run
      obtain ⟨f, look, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact look
    | constant found _ at' size step _ stored =>
      intro p mem _
      obtain rfl : p = _ := by simpa using mem
      exact quiet found at' (constant_plain step)
    | tcp found _ at' one' _ _ prepares _ stored =>
      have free := quiet found at' fun r kind => by
        unfold scalar.tcp.initial at one'
        simp [kind] at one'
      intro p mem _
      rcases List.mem_cons.mp mem with rfl | mem
      · exact free
      · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
        rw [((TcpMade.prepared prepares).1.each j _ (List.getElem?_eq_getElem inside)).2.1]; exact free
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨flow, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact ⟨tame, rfl⟩
      | some new => obtain ⟨_, rfl⟩ := how; exact ⟨tame, rfl⟩
    · rw [call.result]
      cases call.does with
      | stale => exact ⟨tame, rfl⟩
      | due R =>
        refine ⟨fun t d mem _ => ?_, rfl⟩
        rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
        · cases eq
          have made := ((TcpMade.prepared R.prepares).1.each 0 _ (by rw [R.one]; rfl)).2.1
          change ¬W (_ : image.PacketDescriptor).flow
          rw [made]
          obtain ⟨j, g0, t0, at0, kind0, flow⟩ := expired_flow _ _ R.expires
          change ¬W _
          rw [flow]; exact tcps j g0 t0 at0 kind0
        · exact tame t d mem ‹_›
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact Adds.replies now one joined all old awake (came rfl) tame call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    exact Adds.paces now one joined staffed first old awake tame call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

end DispatchProof.OnSpec
