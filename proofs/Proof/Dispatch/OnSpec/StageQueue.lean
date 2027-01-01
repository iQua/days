import Proof.Dispatch.OnSpec.HostSteps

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

/-- Data or feedback of a flow, or the header of a cut packet. The other kinds are frames of the link, messages of stages and tokens. -/
def Carrying (k : PacketKind) : Prop := k = .data ∨ k = .feedback ∨ k = .roceTrimmed

/-- **No data and no feedback of a flow in `W` waits**, and no header of a cut packet. -/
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
  | falcon => exact ⟨⟨rfl, by simp⟩, fun _ is => by cases is⟩
  | pair _ stands =>
    exact ⟨⟨rfl, by simp⟩, fun t is => by rcases stands.pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases is.symm.trans is'⟩
  | paced kind _ flow _ _ steps _ queue =>
    refine ⟨⟨queue, fun d mem => ⟨?_, _, kind⟩⟩, fun _ _ => ⟨flow, _, kind⟩⟩
    obtain ⟨_, _, carries⟩ := (BbrCall.start_tables rfl steps).2.2.2.2 d mem
    exact carries.2.1
  | sack _ _ _ began queue => exact ⟨⟨queue, fun d mem => ⟨(began.each mem).1, _, began.kind⟩⟩, fun _ _ => ⟨began.flow, _, began.kind⟩⟩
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
  | @more t t' m ms p g s port _ first sender stage launch _ rest ih =>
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
  | @more t t' m ms p g s port _ first sender stage launch _ rest ih =>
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

/-! ## The senders that are no queue pairs -/

theorem constant_plain {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {next next' nodes stop : U64} {o}
    (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : ¬QueuePair g := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → ¬QueuePair g := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> simp_all)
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

theorem initial_source {node : event.NodeId} {now : U64} {d header} {g g' : image.FlowGeneratorState} {sourced sourced' : U64}
    (run : scalar.tcp.initial node now d header g sourced = ok (.Ok (), g', sourced')) : ¬QueuePair g := by
  have all : Sizes.Holds (scalar.tcp.initial node now d header g sourced) fun res => ∀ t, res.1 = .Ok t → ¬QueuePair g := by
    unfold scalar.tcp.initial
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> simp_all)
  exact all _ run _ rfl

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

/-! ## The calls of a host -/

/-- **No flow in `W` is of a sender that may send**: a queue pair may send if its stage has started, each other sender always. -/
def Awake (W : event.FlowId → Prop) (k : HostArm.Kept) : Prop :=
  ∀ (i : Nat) g, k.state.generators.val[i]? = some g → (QueuePair g → ¬Dormant k.state.stages.val i) → ¬W g.flow

/-- The table by which the host finds its senders. -/
def finder (k : HostArm.Kept) : Option stage_index.KeyedList := k.index.map (·.index.generators_by_flow)

/-- **The table of the host finds a sender for the flow of each of its senders.** -/
def AllFound (k : HostArm.Kept) : Prop :=
  ∀ l, finder k = some l → ∀ (i : Nat) g, k.state.generators.val[i]? = some g → stage_index.KeyedList.first_position l g.flow ≠ ok none

/-- **What a call of a host does to its queue and to its table of senders.** -/
structure Adds (W : event.FlowId → Prop) (k rest : HostArm.Kept) (waiting : List Seen) : Prop where
  tame : Tame W waiting
  table : finder rest = finder k

section
variable {HPCC : Bool} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw}

/-- A sender that is no queue pair may always send. -/
theorem Awake.plain (awake : Awake W input.privateState.rest) {i : Nat} {g} (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (no : ¬QueuePair g) : ¬W g.flow := awake i g at' fun pair => absurd pair no

theorem Awake.tcps (awake : Awake W input.privateState.rest) : Tcps W input.privateState.rest.state.generators.val :=
  fun _ _ _ at' kind => awake.plain at' (by rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is)

/-- The counts and the starts after the step `first`. -/
theorem Adds.fed {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step}
    (has : input.privateState.rest.index = some i) (tame : Tame W first.waiting) (tcps : Tcps W first.rest.state.generators.val)
    (starts : Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c))
    (table : c.index.generators_by_flow = i.index.generators_by_flow) :
    Adds W input.privateState.rest (withStarts first i c ms).rest (withStarts first i c ms).waiting :=
  ⟨starts.tame tcps tame, by unfold finder; rw [has]; exact congrArg some table⟩

/-- **The queue after feedback at a queue pair.** Only the starts add to it. -/
theorem Adds.pairs (awake : Awake W input.privateState.rest) (tame : Tame W input.privateState.waiting)
    (does : PairPlans net content carried a input plan timer) : Adds W input.privateState.rest plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, left, _, rfl, _, rfl, _, how⟩ := does
  rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, index, feeds, table, rfl⟩
  · exact ⟨tame, rfl⟩
  · refine .fed index tame ?_ feeds table
    change Tcps W (input.privateState.rest.state.generators.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    exact awake.tcps.set _ fun t is => by rcases left.stands.pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases is.symm.trans is'

/-- A packet that joins the queue at the end. -/
theorem Tame.answered (tame : Tame W input.privateState.waiting) {state wake out echoes hops mark ends blocks}
    (new : ∀ r, out.map (·.1) = some r → ¬W r.flow) : Tame W (settles input a state wake out echoes hops mark ends blocks).waiting :=
  Tame.line tame fun d mem _ => new d (Option.mem_toList.mp mem)

/-- An acknowledgment at a sender with SACK leaves the table of senders. -/
theorem sack_table (does : sackAckReplies content carried .host input a plan timer) : finder plan.rest = finder input.privateState.rest := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, has, _, _, _, _, rfl, counts, starts, rfl, _⟩ := does
  unfold finder
  rw [has]
  exact congrArg some ((ensues_table starts).trans (step_table counts))

/-- The answer of a TCP receiver is for the flow of its segment. -/
theorem attached_flow {ack answer : image.PacketDescriptor} {found : Option sack.SackBlocks} {blocks : Option image.SackReply}
    (does : Attached ack found answer blocks) : answer.flow = ack.flow := by
  cases does <;> rfl

/-- **The queue after a packet that arrives.** Answers are for the flow of the packet, and new segments for the flow of a TCP sender. -/
theorem Adds.replies (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (told : Told net content a) (quiet : Unheard content a input.privateState.rest)
    (old : HostStands net input.privateState.rest) (awake : Awake W input.privateState.rest)
    (came : ∀ packet, Brings content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow) (tame : Tame W input.privateState.waiting)
    (does : hostReplies HPCC content carried .host input a plan timer) : Adds W input.privateState.rest plan.rest plan.waiting := by
  have own' := now.occurs.image
  have tcps := awake.tcps
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, rfl, _⟩ := does; exact ⟨tame, rfl⟩
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    have table := arrived_table arrived
    rw [own'] at arrived
    cases takes with
    | takes brings data _ index _ _ _ _ _ _ attached =>
      refine .fed index (tame.answered fun r is => ?_) tcps (arrived.feeds (hosted_after now one joined index rfl rfl) old.senders rfl) table
      cases is
      rw [attached_flow attached]
      exact came packet brings (.inl (by rw [data]; rfl))
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, _, credits, counts, starts, rfl⟩ := does
    have off : ∀ {flow i position g g' note l}, TcpHears (Brings content) input.privateState.rest a packet header flow i position g g' note l →
        ¬W packet.flow ∧ g'.flow = packet.flow ∧ input.privateState.rest.index = some i := fun H =>
      ⟨came packet H.brought (.inr (.inl (by rw [H.kind]; rfl))), (heard_flow H.step).trans (now.occurs.named H.index H.first H.sender), H.index⟩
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
    · exact .fed index waits senders (ack_feeds now one joined all old credits counts starts last)
        ((ensues_table starts).trans (step_table counts))
  | sackAck =>
    have table := sack_table does
    rcases sack_heard now one joined old does with
      ⟨packet, step, first, ⟨position, nodes, rows, next, o, kept, ready, brings, role, _, _, pre, W', _, made, _⟩, how⟩ |
      ⟨packet, step, first, ⟨position, nodes, rows, next, ready, brings, role, _, _, place, run, _, made, _⟩, how⟩
    swap
    · have free : ¬W packet.flow := came packet brings (.inr (.inl (by
        cases k : packet.kind <;> rw [k] at role <;> first | rfl | cases role)))
      obtain ⟨r, o, _, _, _, W', at', gens⟩ := bbr_fed now (fun g is => by
        obtain rfl : rows.gen = g := Option.some.inj (place.position.symm.trans is); exact place.flow) run
      have waits : Tame W first.waiting := by
        rw [made]
        refine Tame.line tame fun d mem _ => ?_
        obtain ⟨_, _, _, carries⟩ := W'.made mem
        rw [carries.2.1]; exact free
      have senders : Tcps W first.rest.state.generators.val := by
        rw [made]
        change Tcps W next.generators.val
        rw [gens, alloc.vec.Vec.set_val_eq]
        exact tcps.set _ fun _ _ => (W'.flow.trans W'.rows.flow) ▸ free
      rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, index, feeds, rfl⟩
      · exact ⟨waits, table⟩
      · exact ⟨feeds.tame senders waits, table⟩
    have free : ¬W packet.flow := came packet brings (.inr (.inl (by
      cases k : packet.kind <;> rw [k] at role <;> first | rfl | cases role)))
    have flow : o.gen.flow = packet.flow := by rw [W'.generator]; exact pre.flow
    have waits : Tame W first.waiting := by
      rw [made]
      refine Tame.line tame fun d mem _ => ?_
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨s, at'⟩ : ∃ s, o.ss[j]? = some s := ⟨_, List.getElem?_eq_getElem (W'.length ▸ inside)⟩
      obtain ⟨d, here, carries⟩ := W'.packet j s at'
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
      rw [carries.2.1]; exact free
    have senders : Tcps W first.rest.state.generators.val := by
      rw [made]
      change Tcps W next.generators.val
      rw [W'.frame]
      change Tcps W (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      exact tcps.set _ fun _ _ => flow ▸ free
    rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, index, feeds, rfl⟩
    · exact ⟨waits, table⟩
    · exact ⟨feeds.tame senders waits, table⟩
  | header =>
    obtain ⟨packet, header, _, _, out, next, brings, kind, _, _, run, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply run
    refine ⟨tame.answered fun r is => ?_, rfl⟩
    obtain ⟨⟨_, _⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨reply, _, made⟩ := step default
    cases reply with
    | none => exact made.elim
    | some n =>
      obtain ⟨_, _, own, _⟩ := made
      rw [own]
      exact came packet brings (.inr (.inr (by rw [kind]; rfl)))
  | roceData =>
    obtain ⟨packet, header, _, _, _, _, _, _, _, reply, _, _, _, _, _, _, out, i, ms, c, _, brings, data, _, _, _, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (tame.answered fun r is => ?_) tcps (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl) table
    cases reply with
    | none => cases carries; cases is
    | some reply =>
      obtain ⟨made, run, rfl⟩ := carries
      cases is
      rw [(reply_made run).2.2.2]; exact came packet brings (.inl (by rw [data]; rfl))
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ⟨tame, rfl⟩
  | roceFeedback => exact .pairs awake tame (pair_plans now one joined told old quiet .inl does)
  | selectiveData =>
    obtain ⟨packet, _, _, _, _, _, _, _, _, _, reply, _, _, _, _, _, out, i, ms, c, _, brings, data, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (tame.answered fun r is => ?_) tcps (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl) table
    cases reply with
    | none => cases carries; cases is
    | some reply =>
      obtain ⟨made, run, rfl⟩ := carries
      cases is
      have flow : made.flow = packet.flow := by cases same run; rfl
      rw [flow]; exact came packet brings (.inl (by rw [data]; rfl))
  | selectiveFeedback => exact .pairs awake tame (pair_plans now one joined told old quiet (.inr ∘ .inl) does)
  | hpccData =>
    obtain ⟨on, packet, _, _, _, _, _, _, _, step, _, _, _, _, _, i, ms, c, _, brings, data, _, _, _, _, _, run, _, index, rfl, starts, rfl, _⟩ := does
    have table := arrived_table starts
    rw [own'] at starts
    refine .fed index (tame.answered fun r is => ?_) tcps (starts.feeds (hosted_after now one joined index rfl rfl) old.senders rfl) table
    have made := (hpcc_received run).2
    cases reply : step.feedback with
    | none => rw [reply] at is; cases is
    | some f =>
      rw [reply] at is made
      cases is
      rw [made.2.2.2.2]; exact came packet brings (.inl (by rw [data]; rfl))
  | hpccFeedback => exact .pairs awake tame (pair_plans now one joined told old quiet (.inr ∘ .inr ∘ .inl) does.2)
  | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact ⟨tame, rfl⟩
  | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact ⟨tame, rfl⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    have table := (ensues_table starts).trans (noted (fixed := plannedOf) (fun _ _ => rfl) counts).2.2.1
    rw [own'] at starts
    refine ⟨?_, by unfold finder; rw [has]; exact congrArg some table⟩
    exact (Arrived.feeds (now.hosted one joined has (portIn input)) old.senders rfl ⟨stages, index, causes, counts, starts⟩).tame tcps tame

/-- The timers of a host queue only packets of senders that may send. -/
theorem Adds.paces {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (noticed : Announced net image timed a) (old : HostStands net input.privateState.rest)
    (awake : Awake W input.privateState.rest) (tame : Tame W input.privateState.waiting) (does : Paces image timed .host input a plan) :
    Adds W input.privateState.rest plan.rest plan.waiting := by
  have ticks : ∀ {message flow b mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Adds W input.privateState.rest (tickPlan input a none b mark).rest (tickPlan input a none b mark).waiting := by
    intro message flow b mark gate does
    have table := ticks_table does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, ⟨c', kind⟩, _, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old gate does
    obtain ⟨_, kind'⟩ := constant_fixed (E.kept ⟨_, kind⟩ input.privateState.rest.state.roce_selective).1 kind
    refine ⟨Tame.line tame fun d mem _ => feeds.bursts (awake.tcps.set _ fun t is => ?_) d mem, table⟩
    cases kind'.symm.trans is
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact ticks (by simp) does
  | message carries known notice does => exact ticks (fun _ => now.gated one (noticed carries _ known notice)) does

/-- The timeout of the TCP senders of a host. -/
theorem Adds.expires {plan : Plan HostArm.Kept} (now : OccursAt net slot input.privateState.rest) (tcps : Tcps W input.privateState.rest.state.generators.val) (tame : Tame W input.privateState.waiting)
    (does : TcpTimeout.Timeouts input a plan) : Adds W input.privateState.rest plan.rest plan.waiting := by
  cases does with
  | stale => exact ⟨tame, rfl⟩
  | paced R =>
    obtain ⟨_, _, _, W', at', _⟩ := R.went now.occurs
    refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
    obtain ⟨_, _, _, carries⟩ := W'.made mem
    rw [carries.2.1]
    exact W'.rows.flow ▸ tcps _ _ _ at' W'.rows.kind
  | repairs _ R =>
    refine ⟨fun t d mem _ => ?_, rfl⟩
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq
      obtain ⟨g, g', s, m, s', z, p, L⟩ := TcpTimeout.lapsed
        (fun g s at' kind => ((TcpCounts.counted_tcp kind).mp (now.occurs.counted g (List.mem_of_getElem? at'))).1.valid.control) R.steps
      obtain ⟨_, g0, inside, _, _, own, due, _⟩ := TcpTimeout.found R.expires
      obtain ⟨t0, kind0⟩ : ∃ t, g0.kind = .Tcp t := by
        unfold TcpProof.Host.fires at due
        split at due
        · exact ⟨_, by assumption⟩
        · cases due
      obtain rfl := List.cons.inj (L.one.symm.trans R.one) |>.1
      obtain ⟨j, at0⟩ := List.mem_iff_getElem?.mp inside
      rw [L.carries.2.1]
      rw [← own]; exact tcps j g0 t0 at0 kind0
    · exact tame t d mem ‹_›
  | due _ R =>
    refine ⟨fun t d mem _ => ?_, rfl⟩
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq
      have made := ((TcpMade.prepared R.prepares).1.each 0 _ (by rw [R.one]; rfl)).2.1
      change ¬W (_ : image.PacketDescriptor).flow
      rw [made]
      obtain ⟨j, g0, t0, at0, kind0, flow⟩ := expired_flow _ _ R.expires
      rw [flow]; exact tcps j g0 t0 at0 kind0
    · exact tame t d mem ‹_›

/-- A departure event of a sender with BBR. -/
theorem Adds.departs {plan : Plan HostArm.Kept} {flow : event.FlowId} {req : Option scalar.SupersededTimer} (now : OccursAt net slot input.privateState.rest)
    (tcps : Tcps W input.privateState.rest.state.generators.val) (tame : Tame W input.privateState.waiting)
    (does : TcpTimeout.Turns flow .Tick input a plan req) : Adds W input.privateState.rest plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, _, _, T, _, _, _, rfl⟩ := does
  obtain ⟨_, _, _, W', at', _⟩ := T.went now.occurs
  refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
  obtain ⟨_, _, _, carries⟩ := W'.made mem
  rw [carries.2.1]
  exact W'.rows.flow ▸ tcps _ _ _ at' W'.rows.kind

/-- **A packet at its source.** The host has no pair of its flow whose stage has not started: the table finds the sender of the flow. -/
theorem Adds.injects {brings : Raw → Seen} {marks : Mark} (now : OccursAt net slot input.privateState.rest) (awake : Awake W input.privateState.rest)
    (covers : AllFound input.privateState.rest)
    (home : ∀ t d, brings a = some (t, d) → W d.flow → ∃ (i : Nat) (g : image.FlowGeneratorState),
      input.privateState.rest.state.generators.val[i]? = some g ∧ g.flow = d.flow)
    (tame : Tame W input.privateState.waiting) (does : Injects brings marks carried .host input a plan) :
    Adds W input.privateState.rest plan.rest plan.waiting := by
  obtain ⟨t, d, b, brought, does, rfl⟩ := does
  have quiet : ∀ {position : Usize} {g}, input.privateState.rest.finds d.flow (some position) →
      input.privateState.rest.state.generators.val[position.val]? = some g → ¬QueuePair g → ¬W d.flow := by
    intro position g found at' plain
    rw [← now.occurs.named found.choose_spec.1 found.choose_spec.2 at']
    exact awake.plain at' plain
  refine ⟨Tame.line tame ?_, rfl⟩
  cases does with
  | preloaded alone =>
    intro p mem _ bad
    obtain rfl : p = _ := by simpa using mem
    obtain ⟨i, g, at', own⟩ := home t d brought bad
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
  | tcp found _ _ _ at' one' _ _ prepares _ stored =>
    have free := quiet found at' (initial_source one')
    intro p mem _
    rcases List.mem_cons.mp mem with rfl | mem
    · exact free
    · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      rw [((TcpMade.prepared prepares).1.each j _ (List.getElem?_eq_getElem inside)).2.1]; exact free
  | paced found _ _ at' first _ mine charges steps =>
    have free := quiet found at' (initial_source first)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, W', _⟩ :=
      paced_went at' first mine charges steps (now.occurs.counted _ (List.mem_of_getElem? at')) now.occurs.agreed
    intro p mem _
    rcases List.mem_cons.mp mem with rfl | mem
    · exact free
    · obtain ⟨_, _, _, carries⟩ := W'.made mem
      rw [carries.2.1]; exact free
  | @sack _ position g g1 _ _ charged _ _ _ found _ _ _ at' first _ charges steps =>
    have free := quiet found at' (initial_source first)
    have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    obtain ⟨one', _⟩ := TcpCounts.initial (now.occurs.counted _ (List.mem_of_getElem? at')) first
    obtain ⟨_, _, _, _, _, _, B⟩ := TcpTimeout.first_window (fun k s at2 kind => by
      obtain rfl := Option.some.inj (at2.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    intro p mem _
    rcases List.mem_cons.mp mem with rfl | mem
    · exact free
    · rw [(B.each mem).1]; exact free

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id : Nat} {h : model.TransitionHandler} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- A wake-up of the transmitter adds nothing to the queue, and a turn does not touch it. -/
theorem Adds.wakes {write} {via : Paths} (tame : Tame W input.privateState.waiting)
    (call : Wakes r.image write via (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  rcases call with ⟨_, _, _, _, _, _, d, _, _, _, _, _, call⟩ | ⟨_, call⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call.does
    obtain rfl := call.read
    rw [call.result]; exact ⟨tame, rfl⟩
  · have one := serves_host call
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one one).mp call
    change p.layout = none at one
    simp only [idleFrame, Private.spend, one] at pick
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨tame, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      exact ⟨fun t d mem => tame t d (List.mem_of_mem_eraseIdx mem), rfl⟩

/-- The timer of a queue pair adds nothing to the queue. -/
theorem Adds.alarms {on} (tame : Tame W input.privateState.waiting)
    (call : Alarm.Alarms r.image (Renews (tokenFlow r.image) on) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, out, _, _, _, _, _, how⟩ := renews
  cases out with
  | none => obtain ⟨rfl, _⟩ := how; exact ⟨tame, rfl⟩
  | some new => obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := how; exact ⟨tame, rfl⟩

/-- **Each step of a host queues only packets of flows that are not in `W`**, in a run without Swift. -/
theorem Adds.step (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (awake : Awake W input.privateState.rest) (covers : AllFound input.privateState.rest)
    (came : a.kind = .RemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow)
    (home : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → W d.flow → ∃ (i : Nat) (g : image.FlowGeneratorState),
      input.privateState.rest.state.generators.val[i]? = some g ∧ g.flow = d.flow)
    (tame : Tame W input.privateState.waiting)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
    intro complete
    obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ :=
      (Completes.one (completes_host complete)).mp complete
    exact ⟨tame, rfl⟩
  cases h with
  | HostTxReady => exact .wakes (write := fun _ d => d) tame (by rw [writing_none]; exact call)
  | SwitchTxReady => exact .wakes (write := fun _ d => d) tame (by rw [writing_none]; exact call)
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    exact .injects now awake covers (home (kind_injective (congrArg Prod.snd call.branch).symm)) tame call.does
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms tame call
    · rw [call.result]; exact .expires now awake.tcps tame call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact .replies now one joined all (heeds.told call.remote) (heeds.quiet call.remote) old awake (came call.remote) tame call.does
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, does, follows⟩ := bbr_departs call
      rw [follows.rest, follows.waiting]; exact .departs now awake.tcps tame does
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .alarms tame call
    · rw [call.result]; exact .paces now one joined staffed (heeds.noticed (kind_injective (congrArg Prod.snd call.branch).symm)) old awake tame call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

end DispatchProof.OnSpec
