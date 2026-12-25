import Proof.Dispatch.OnSpec
import Proof.Dispatch.Determinism

/-! # Steps that no row accepts

Each theorem takes a wrong step of a run without Swift and says that no row of `OnSpec` holds for it. `ready_rows`, `timeout_rows`, `pacing_rows` and
`arrival_rows` say which rows an event can have: the kind of the event selects them, and for a packet that arrives, the kind of the packet. The last
part is about steps that change a receiver, a sender or the link in a field that the step may not touch. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {mark : Bool} {seq : U64} {id slot : Nat} {sum : RunSummary}

/-! ## The rows of an event -/

theorem wire_same {a b : Raw} {m n : Bool} (eq : wire a m = wire b n) : a = b ∧ m = n :=
  wire_injective eq

/-- The parts of a step. -/
theorem same_step {k : NodeKind} {id' slot' : Nat} {a' : Raw} {mark' : Bool} {input input' : RoleState Rows k} {res res' : TransitionResult Rows k}
    (eq : (⟨⟨id, k, slot⟩, wire a mark, input, res⟩ : Frame Rows) = ⟨⟨id', k, slot'⟩, wire a' mark', input', res'⟩) :
    id = id' ∧ slot = slot' ∧ a = a' ∧ mark = mark' ∧ input = input' ∧ res = res' := by
  injection eq with node parent state result
  cases node
  obtain ⟨rfl, rfl⟩ := wire_same parent
  exact ⟨rfl, rfl, rfl, rfl, state, result⟩

/-- **The rows of a retransmission timer at a host.** -/
theorem timeout_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .RetransmissionTimeout)
    (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    ¬Ticks r.image a ∧ TcpTimeout a mark seq input res ∨ PairTimeout r.image r.net a seq input res ∨ PairStale r.image a seq input res ∨
      ¬Ticks r.image a ∧ ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why with
    | stale _ unpaired none' _ => exact .inr (.inr (.inr ⟨unpaired, none'⟩))
    | wake kind | sent kind | delivered kind | preloaded kind => cases on.symm.trans kind
  case tcpTimeout unpaired row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inl ⟨unpaired, row⟩
  case pairTimeout row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr (.inl row)
  case pairStale row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr (.inr (.inl row))
  all_goals first
    | (injection eq with node; cases node; done)
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; cases on.symm.trans ‹_›)

/-- **The rows of a pacing timer at a host.** `named` is the packet of the timer. -/
theorem pacing_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .PacingTimer)
    (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    PairTick r.image r.net a seq input res ∨ ¬Ticks r.image a ∧ (DcqcnTick r.net r.values.timed a mark seq input res ∨
      RateTick r.net r.values.timed (tokenFlow r.image a) a mark seq input res ∨ StageTimer r.net r.values.timed a mark seq input res) := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why with
    | wake kind | sent kind | stale kind | delivered kind | preloaded kind => cases on.symm.trans kind
  case pairTick row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inl row
  case dcqcnTick unpaired row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr ⟨unpaired, .inl row⟩
  case rateTick unpaired row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr ⟨unpaired, .inr (.inl row)⟩
  case stageTimer unpaired row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr ⟨unpaired, .inr (.inr row)⟩
  all_goals first
    | (injection eq with node; cases node; done)
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; cases on.symm.trans ‹_›)

/-- **The rows of a wake-up at a host.** -/
theorem ready_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .TxReady)
    (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    HostTurns r (fun _ d => d) a seq input res ∨ HostSends r r.port a seq input res ∨
      takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = none ∧ Dozes input res := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why with
    | wake _ none' dozes => exact .inr (.inr ⟨none', dozes⟩)
    | sent kind | stale kind | delivered kind | preloaded kind => cases on.symm.trans kind
  case hostTurns row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inl row
  case hostSends row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr (.inl row)
  all_goals first
    | (injection eq with node; cases node; done)
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; cases on.symm.trans ‹_›)

/-- The packets that a queue pair can take as a reply. -/
def Replying : image.PacketKind → Prop
  | .RoceAck _ | .RoceNack _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .HpccAck _ | .HpccNack _
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => True
  | _ => False

/-- A reply comes from feedback of the transport of the pair. -/
theorem PairAnswers.replying {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction}
    (does : PairAnswers net packet hops sel link g a o) : Replying packet.kind := by
  cases does with
  | @goBackN _ nack _ _ _ _ _ said => unfold Says at said; rw [said]; cases nack <;> trivial
  | ack said | nack said => rw [said]; trivial
  | @hpcc _ nack _ _ _ _ _ _ _ _ _ _ said => unfold HpccSays at said; rw [said]; cases nack <;> trivial
  | swift word =>
    unfold Into.SwiftSays at word
    split at word <;> first | exact word.elim | (rename_i is _; rw [is]; trivial) | (rename_i is; rw [is]; trivial)

/-- **The rows of a packet that arrives at a host**: the kind of the packet selects them. -/
inductive Arrives (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host) (res : TransitionResult Rows .host)
    (packet : image.PacketDescriptor) : Prop
  | tcpSegment {header} (kind : packet.kind = .TcpData header) (flat : Unstaged r.net) (row : TcpSegment r.net r.values.content a mark seq input res)
  | stagedSegment {header} (kind : packet.kind = .TcpData header) (staged : ¬Unstaged r.net) (row : StagedSegment r.net r.values.content a mark seq input res)
  | tcpAck {header} (kind : packet.kind = .TcpAck header) (row : TcpAck r.values.content a mark seq input res)
  | stagedAck {header} (kind : packet.kind = .TcpAck header) (row : StagedAck r.net r.values.content a mark seq input res)
  | dcqcnData (kind : packet.kind = .Data) (row : DcqcnData r.values.content a mark seq input res)
  | dcqcnCnp {header} (kind : packet.kind = .DcqcnCnp header) (row : DcqcnCnp r.values.content a mark seq input res)
  | roceData {header} (kind : packet.kind = .RoceData header) (row : RoceData r.net r.values.content a mark seq input res ∨
      StagedRoce r.net r.values.content a mark seq input res ∨ SelectiveSegment r.net r.values.content a mark seq input res ∨
      StagedSelectiveSegment r.net r.values.content a mark seq input res)
  | reply (kind : Replying packet.kind) (row : PairReply r.net r.values.content r.values.carried a mark seq input res)
  | hpccData {header} (kind : packet.kind = .HpccData header) (telemetry : r.HPCC = true) (row : HpccSegment r.net r.values.content r.values.carried a mark seq input res)
  | notice (kind : packet.kind = .StageNotify) (row : StageNotice r.net r.values.content a mark seq input res)
  | command {header} (kind : packet.kind = .Pfc header) (row : HostCommanded r.values.content a mark seq input res)
  | refund {header} (kind : packet.kind = .CreditReturn header) (row : HostRefunded r.values.content a mark seq input res)
  | tally (kind : Tallied r.HPCC input.privateState.rest.state.roce_selective.isSome packet.kind) (row : Tally r.HPCC r.values.content a mark seq input res)
  | delivered (kind : PlainKind r.HPCC packet.kind)
      (unwatched : packet.kind = .Data → Unwatched input.privateState.rest.state.dcqcn_receivers packet.flow) (row : Rests r a mark seq input res)

theorem arrival_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} (on : a.kind = .RemoteArrival)
    (brought : Brings r.values.content a packet) (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) : Arrives r a mark seq input res packet := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    have why' := why
    cases why with
    | delivered _ p _ came plain unwatched =>
      obtain rfl := brought.once came
      exact .delivered plain unwatched why'
    | wake kind | sent kind | stale kind | preloaded kind => cases on.symm.trans kind
  case' tcpSegment _ flat row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedSegment _ flat row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' tcpAck _ row => have ⟨p, _, _, _, _, _, ⟨came, kind, _⟩, _⟩ := row
  case' stagedAck _ row => have ⟨p, _, _, _, _, _, _, _, _, ⟨came, kind, _⟩, _⟩ := row
  case' dcqcnData _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' dcqcnCnp _ row => have ⟨p, _, _, _, _, _, _, came, kind, _⟩ := row
  case' roceData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedRoce _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' selectiveData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedSelectiveData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' pairReply _ row => have ⟨_, _, ⟨p, _, _, _, _, _, _, _, came, _, _, does, _⟩, _⟩ := row; have kind := does.replying
  case' hpccData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stageNotice _ row => have ⟨p, _, _, _, came, kind, _⟩ := row
  case' hostCommand _ row => have ⟨p, _, _, _, _, came, kind, _⟩ := row
  case' hostRefund _ row => have ⟨p, _, _, _, _, came, kind, _⟩ := row
  case' tally _ row => have ⟨p, _, came, kind, _⟩ := row
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; obtain rfl := brought.once came
       first
         | exact .tcpSegment kind ‹_› row | exact .stagedSegment kind ‹_› row | exact .tcpAck kind row | exact .stagedAck kind row
         | exact .dcqcnData kind row | exact .dcqcnCnp kind row | exact .roceData kind (by tauto) | exact .reply kind row
         | exact .hpccData kind ‹_› row | exact .notice kind row
         | exact .command kind row | exact .refund kind row | exact .tally kind row)
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; exfalso
       first | (rename_i on' _; cases on.symm.trans on') | (rename_i on' _ _; cases on.symm.trans on'))
    | (injection eq with node; cases node)

/-! ## A host that does nothing -/

/-- The host does nothing at all, and sends the events `children`. -/
def ignore {k : NodeKind} (sum : RunSummary) (input : RoleState Rows k) (children : List DaysExecutor.Event) : TransitionResult Rows k :=
  { nextState := input, children := children, packetReferenceIncrements := [], packetReferenceConsumptions := []
    summaryDelta := sum, observedPackets := [], departures := [], arrivals := [], decisions := [] }

theorem Alarm.timers_later {tick deadline : Option U64} (some' : deadline ≠ none) : Alarm.timers tick deadline ≠ [] := by
  cases deadline with
  | none => exact absurd rfl some'
  | some d => simp [Alarm.timers]

/-- A host that does not change keeps its event counter, so it sent no timer. -/
theorem Fires.quiet {input : RoleState Rows .host} {n : Nat} {rest : HostArm.Kept} {ops token} {res : TransitionResult Rows .host}
    (number : n = input.privateState.cursor) (fires : Fires input a n rest ops token res) (ignored : res.nextState = input) : ops = [] := by
  have := congrArg (fun s => s.privateState.cursor) (fires.state.symm.trans ignored)
  simp only at this
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem bound_ok {E β : Type} {x : Except E Nat} {f : Nat → β} {u : β} (run : (do let i ← x; Except.ok (f i)) = Except.ok u) : ∃ i, f i = u := by
  cases x with
  | error => cases run
  | ok i => exact ⟨i, Except.ok.inj run⟩

/-- After a timeout of Swift nothing is on its way. -/
private theorem swift_backs {c : SwiftSpec.SenderConfig} {s t : SwiftSpec.SenderState} {stop now : Nat}
    (run : SwiftSpec.onTimeout c s stop now = .ok t) : t.nextPsn = s.sndUna ∧ t.sndUna = s.sndUna := by
  unfold SwiftSpec.onTimeout at run
  cases applied : SwiftSpec.applyTimeout c s now with
  | error => rw [applied] at run; cases run
  | ok u =>
    rw [applied] at run
    cases Except.ok.inj run
    unfold SwiftSpec.applyTimeout at applied
    dsimp only at applied
    split_ifs at applied <;> (obtain ⟨_, rfl⟩ := bound_ok applied; exact ⟨rfl, rfl⟩)

/-- **W1. A due timeout of a queue pair cannot be ignored.** The event is the timeout that the pair `g` has set, `g` is of any of the four
    transports, and the host has no other sender of its flow. -/
theorem due_timeout_not_ignored {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
    (on : a.kind = .RetransmissionTimeout) (token : Ticks r.image a) (flow : g.flow.val = tokenFlow r.image a)
    (sole : ∀ g' ∈ input.privateState.rest.state.generators.val, g'.flow = g.flow → g' = g)
    (due : PairLive input.privateState.rest.state.roce_selective g a) (ignored : res.nextState = input) :
    ¬Numbered (OnSpec r) ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have unique {position : Usize} {g'} (at' : input.privateState.rest.state.generators.val[position.val]? = some g')
      (own : g'.flow.val = tokenFlow r.image a) : g' = g := sole g' (List.mem_of_getElem? at') (UScalar.eq_of_val_eq (own.trans flow.symm))
  rintro ⟨seq, number, row⟩
  rcases timeout_rows on row with row | row | row | row
  · exact row.1 token
  · obtain ⟨place, g', new, at', own, _, does, _, _, port, rest, _, rfl, fires⟩ := row
    obtain rfl := unique at' own
    have none' : new.deadline = none := by
      by_contra some'
      exact Alarm.timers_later some' (fires.quiet number ignored)
    -- The step leaves the pair as it was.
    have same' := congrArg (fun s => s.privateState.rest.state) (fires.state.symm.trans ignored)
    have pair : new.generator = g' := by
      have := congrArg (fun s => s.generators.val[place.val]?) same'
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, at', Option.some.injEq] at this
      exact this
    have records : new.selective = input.privateState.rest.state.roce_selective := congrArg (·.roce_selective) same'
    cases does with
    | goBackN _ _ _ timer => cases none'.symm.trans timer
    | hpcc _ _ timer => cases none'.symm.trans timer
    | @selective sent rows _ _ _ _ _ _ kind record record' _ timer step =>
      rw [records, record] at record'
      obtain rfl := Option.some.inj record'
      cases due with
      | goBackN _ no => cases record.symm.trans no
      | hpcc kind' => cases kind.symm.trans kind'
      | swift kind' => cases kind.symm.trans kind'
      | selective kind' record' live =>
        cases kind.symm.trans kind'; cases record.symm.trans record'
        have state := step.step
        rw [← timer, none', LeanGuard.Days.RoceSelective.onTimeout, ite_eq_left live.1] at state
        unfold LeanGuard.Days.RoceSelective.applyTimeout at state
        by_cases last : (SelectiveProof.selectiveSenderState g' sent rows).retryCount ≥ (SelectiveProof.conf sent rows).retryLimit
        · rw [ite_eq_left last] at state
          have spent : true = _ := congrArg (·.1.exhausted) state
          have is' := step.reacts.moved.generator
          rw [pair] at is'
          have : _ = _ := kind.symm.trans (congrArg (·.kind) is')
          cases this
          rw [pair] at spent
          have open' := live.1
          unfold LeanGuard.Days.RoceSelective.liveTimeout at open'
          rw [← spent] at open'
          simp at open'
        · rw [ite_eq_right last] at state
          cases congrArg (·.2.armedDeadlineNs) state
    | swift kind _ _ step =>
      cases due with
      | goBackN kind' => cases kind.symm.trans kind'
      | selective kind' => cases kind.symm.trans kind'
      | hpcc kind' => cases kind.symm.trans kind'
      | swift kind' live =>
        cases kind.symm.trans kind'
        have is' := step.moved.generator
        rw [pair] at is'
        have : _ = _ := kind.symm.trans (congrArg (·.kind) is')
        cases this
        have back := swift_backs step.state
        rw [pair] at back
        unfold SwiftSpec.liveTimeout at live
        simp only [Bool.and_eq_true, decide_eq_true_eq] at live
        have := live.1.2
        unfold SwiftSpec.onItsWay at this
        omega
  · obtain ⟨_, _, at', own, _, late, _⟩ := row
    obtain rfl := unique at' own
    exact late due
  · exact row.1 token

/-- **W3. Data at the notification point of DCQCN cannot be ignored.** -/
theorem dcqcn_data_not_ignored {input : RoleState Rows .host} {packet : image.PacketDescriptor} {rs : Slice image.DcqcnReceiverState} {position : Usize}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet) (kind : packet.kind = .Data)
    (table : input.privateState.rest.state.dcqcn_receivers = some rs)
    (watched : scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position))
    (children : List DaysExecutor.Event) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, ignore sum input children⟩ := by
  intro row
  cases arrival_rows on brought row with
  | dcqcnData _ row =>
    obtain ⟨_, _, _, _, _, _, _, total, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, counters, _⟩, rfl, follows⟩ := row
    have same := congrArg (fun k => k.state.received_packets.val) follows.rest
    have more : total.val = input.privateState.rest.state.received_packets.val + 1 := by
      have := congrArg DcqcnHostSpec.Counters.received counters
      unfold DcqcnHostSpec.Counters.arrive at this
      split at this <;> simpa using this
    simp only [ignore, settles] at same
    omega
  | delivered _ unwatched => have := same (watched.symm.trans (unwatched kind rs table)); simp at this
  | tally tallied => rw [kind] at tallied; exact tallied
  | reply said => rw [kind] at said; exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnCnp is | roceData is | hpccData is | notice is | command is | refund is =>
    cases kind.symm.trans is

/-! ## A packet that never joins the queue

In each state of a run the queue and the descriptors of the waiting packets have the same length. -/

/-- Each packet that joins makes the queue longer. -/
theorem line_length {time : U64} {q : List Nat} {w : List Seen} (even : q.length = w.length) (ps : List image.PacketDescriptor) :
    (line time (q, w) ps).1.length = q.length + ps.length := by
  have := (line_perm (time := time) (ps := ps) (l := (q, w)) even).length_eq
  simpa using this

/-- **P1. The answer to a TCP segment joins the queue.** A step that leaves the queue as it was has no row. The run has no stages; `segment_not_counted` in
    [StagedWrongSteps.lean](StagedWrongSteps.lean) is about a run with stages. -/
theorem tcp_answer_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} {header}
    (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (brought : Brings r.values.content a packet) (kind : packet.kind = .TcpData header)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have longer (d : image.PacketDescriptor) : (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) [d]).1 ≠ input.serviceQueue := fun eq => by
    have := line_length (time := a.key.time_ns) even [d]
    rw [eq] at this; simp at this
  cases arrival_rows on brought row with
  | tcpSegment _ _ row =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, follows⟩ := row
    exact longer _ (follows.queue.symm.trans lost)
  | stagedSegment _ staged => exact staged flat
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; exact tallied
  | reply said => rw [kind] at said; exact said
  | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | command is | refund is =>
    cases kind.symm.trans is

/-- **P2. The segment that a TCP timeout sends again joins the queue.** The host has only TCP senders, and the timer of one of them is due. -/
theorem tcp_retry_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
    (on : a.kind = .RetransmissionTimeout) (tcp : ∀ g ∈ input.privateState.rest.state.generators.val, ∃ s, g.kind = .Tcp s)
    (mem : g ∈ input.privateState.rest.state.generators.val) (due : TcpProof.Host.fires a g = true)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have other {place : Usize} {g' : image.FlowGeneratorState} (at' : input.privateState.rest.state.generators.val[place.val]? = some g')
      (pair : QueuePair g') : False := by
    obtain ⟨s, tcp⟩ := tcp g' (List.mem_of_getElem? at')
    rcases pair with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases tcp.symm.trans is
  intro row
  rcases timeout_rows on row with ⟨_, row⟩ | row | row | row
  · obtain ⟨plan, _, _, _, _, _, _, _, _, _, _, _, p, _, _, _, _, _, _, _, _, _, _, fresh, _, _, _, does, follows⟩ := row
    have same := follows.queue.symm.trans lost
    cases does with
    | stale => cases fresh
    | @due _ _ _ _ _ _ _ _ _ o _ resends wakes =>
      have fits : TcpTimeout.spot o.packet a.key.time_ns input.privateState.waiting ≤ input.serviceQueue.length := even ▸ HostArm.spot_le ..
      have := congrArg List.length same
      simp only [List.length_insertIdx_of_le_length fits] at this
      omega
  · obtain ⟨_, _, _, at', _, live, _⟩ := row
    refine other at' ?_
    cases live with
    | goBackN kind | selective kind => exact .inl ⟨_, kind⟩
    | hpcc kind => exact .inr (.inl ⟨_, kind⟩)
    | swift kind => exact .inr (.inr ⟨_, kind⟩)
  · obtain ⟨_, _, at', _, pair, _⟩ := row; exact other at' pair
  · exact Bool.false_ne_true ((row.2 g mem).symm.trans due)

/-- **P2b. The segments that an acknowledgment releases join the queue.** The step took new packet numbers, so it made packets. This is about the
    row `TcpAck`: at a host with stages an acknowledgment may also start a stage, and its packets take numbers too. -/
theorem released_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (made : res.nextState.privateState.rest.state.next_payload_seq ≠ input.privateState.rest.state.next_payload_seq)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬TcpAck r.values.content a mark seq input res := by
  rintro ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, plan⟩, follows⟩
  rcases plan with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, ps, _, _, _, _, _, batch, _, _, _, _, rfl⟩
  · exact made (by rw [follows.rest]; rfl)
  · have same := congrArg List.length (follows.queue.symm.trans lost)
    change (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) ps.val).1.length = _ at same
    rw [line_length even] at same
    have none' := batch.data.length_eq
    rw [TcpProof.Host.batch_length] at none'
    have used := batch.used
    refine made (UScalar.eq_of_val_eq ?_)
    rw [follows.rest]
    simp only [advances]
    omega

/-- **Q2. A packet that a source sends joins the queue.** -/
theorem sent_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .PacketArrival)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have joins {d c b} (follows : Follows input a mark seq (inject input a d c b) res) : False := by
    have := line_length (time := a.key.time_ns) even (d :: b.fresh)
    have same := follows.queue.symm.trans lost
    change (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) (d :: b.fresh)).1 = _ at same
    rw [same] at this; simp at this
  intro row
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why with
    | preloaded _ _ _ _ _ _ _ follows => exact joins follows
    | wake kind | sent kind | stale kind | delivered kind => cases on.symm.trans kind
  case tcpFirst row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl⟩, follows⟩ := row
    exact joins follows
  case constantSends row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, follows⟩ := row
    exact joins follows
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
       first | (rename_i on' _; cases on.symm.trans on') | (rename_i on' _ _; cases on.symm.trans on'))
    | (injection eq with node; cases node)

/-! ## Another packet than the one of the sender -/

/-- A packet that waits after others have joined was there before, or it is one of them. -/
theorem line_waiting {time : U64} {e : Seen} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen},
    e ∈ (line time l ps).2 → e ∈ l.2 ∨ ∃ p ∈ ps, e = some (some time.val, { p with ecn_marked := false })
  | [], _, mem => .inl mem
  | p :: ps, l, mem => by
    rcases line_waiting (ps := ps) (l := enter time l p) mem with old | ⟨q, inside, eq⟩
    · have := List.eq_or_mem_of_mem_insertIdx old
      rcases this with rfl | old
      exacts [.inr ⟨p, List.mem_cons_self, rfl⟩, .inl old]
    · exact .inr ⟨q, List.mem_cons_of_mem _ inside, eq⟩

/-- The packet that a pair builds has the flow of the pair. -/
theorem PairFrames.flow {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {c : scalar.host.pair.Context}
    {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment} (does : PairFrames c link sel next sourced g o) : o.packet.flow = c.flow := by
  cases does with
  | goBackN _ _ _ step => exact congrArg (·.flow) step.data
  | selective _ _ _ step => exact congrArg (·.flow) step.data
  | hpcc _ _ step => obtain ⟨_, _, _, _, step⟩ := step []; obtain ⟨_, _, data⟩ := step.data; exact congrArg (·.flow) data
  | swift _ _ step => exact congrArg (·.flow) step.data

/-- **P3. A host sends a packet of its queue, or the next one of a sender.** If a wake-up starts a packet that did not wait in the queue, and
    no sender of the host has its flow, the step has no row. -/
theorem strange_packet_not_sent {input : RoleState Rows .host} {res : TransitionResult Rows .host} {time : Option Nat} {p : image.PacketDescriptor}
    (on : a.kind = .TxReady) (idle : input.committedService = []) (busy : res.nextState.committedService ≠ [])
    (starts : res.nextState.privateState.serving = [some (time, p)]) (new : some (time, p) ∉ input.privateState.waiting)
    (other : ∀ g ∈ input.privateState.rest.state.generators.val, p.flow ≠ g.flow) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  rcases ready_rows on row with row | row | ⟨_, dozes⟩
  · obtain ⟨_, _, _, g, _, _, o, _, _, _, turn, _⟩ := row
    rw [turn.state.2] at starts
    simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at starts
    obtain ⟨_, rfl⟩ := starts
    exact other g (List.mem_of_getElem? turn.sender) turn.frame.flow
  · rw [← writing_none (port := r.port) rfl] at row
    obtain ⟨i, stamp, packet, _, _, _, at', _, ⟨_, _, _, _, _, state, _⟩, _⟩ := row
    rw [state, at'] at starts
    simp only [writing, Option.toList_some, List.map_cons, Option.map_some, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at starts
    exact new (starts ▸ List.mem_of_getElem? at')
  · rw [dozes.1] at busy; exact busy idle

/-- **P9. A DCQCN source sends the packet that its timer names.** With any other new packet among the waiting ones, `DcqcnTick` does not hold. -/
theorem dcqcn_not_reheaded {input : RoleState Rows .host} {res : TransitionResult Rows .host} {e : Seen} {u : Content}
    (named : r.values.timed a.payload.val = some u) (mem : e ∈ res.nextState.privateState.waiting) (new : e ∉ input.privateState.waiting)
    (other : e ≠ some (some a.key.time_ns.val, { u.2 with ecn_marked := false })) : ¬DcqcnTick r.net r.values.timed a mark seq input res := by
  rintro ⟨v, position, g, g', s, count, next, sourced, t, own, b, named', _, _, _, _, _, rfl, rfl, follows⟩
  cases named.symm.trans named'
  rw [follows.waiting] at mem
  rcases line_waiting mem with old | ⟨d, inside, rfl⟩
  · exact new old
  · split at inside
    · obtain rfl := List.mem_singleton.mp inside; exact other rfl
    · cases inside

/-- **P11. A RoCE pair with a record of selective recovery never takes a step of Go-back-N**, at its turn, at a tick and at a timeout. -/
theorem recorded_not_go_back_n {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {pair : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} (kind : g.kind = .Roce pair) (recorded : recordFor sel g.flow = some s) :
    (∀ {c link next sourced} {o : Shipment}, PairFrames c link sel next sourced g o →
      ∃ g' r' s' rows ends packet, SelectiveProof.Frames c link g pair s next sourced o.frame g' r' s' o.next o.sourced rows ends packet) ∧
    (∀ {c} {new : Renewal}, PairTicks c sel g new → ∃ r' rows, SelectiveProof.Ticks c g pair s new.tick new.generator r' rows) ∧
    ∀ {stop} {new : Renewal}, PairExpires stop sel g a new →
      ∃ out r' s' priority bound k, SelectiveProof.Expires a.target a g.flow priority false stop g pair s out new.generator r' s' bound k := by
  refine ⟨fun does => ?_, fun does => ?_, fun does => ?_⟩
  · cases does with
    | goBackN _ none' => cases recorded.symm.trans none'
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' => cases kind.symm.trans kind'
    | selective kind' record _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, _, _, _, _, step⟩
  · cases does with
    | goBackN _ none' => cases recorded.symm.trans none'
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' => cases kind.symm.trans kind'
    | selective kind' record _ _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, step⟩
  · cases does with
    | goBackN _ none' => cases recorded.symm.trans none'
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' => cases kind.symm.trans kind'
    | selective kind' record _ _ _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, _, _, _, _, step⟩

/-! ## Service, pauses and credits -/

/-- **P7. A host with credits pays for each packet.** A step that serves a packet and keeps the credits of the link has no row. The packet comes
    from the queue or from a sender, with or without telemetry on the link. -/
theorem credits_not_kept {input : RoleState Rows .host} {res : TransitionResult Rows .host} {link : image.HostPfcState}
    {c : image.CreditEgressState} (on : a.kind = .TxReady) (port : input.privateState.rest.state.pfc = some link)
    (credits : creditOf (some link) = some c)
    (sized : ∀ stamp p, res.nextState.privateState.serving = [some (stamp, p)] → p.size_bytes.val ≠ 0)
    (idle : input.committedService = []) (served : res.nextState.committedService ≠ [])
    (kept : creditOf res.nextState.privateState.rest.state.pfc = some c) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have pays {senders next n port'} (step : LinkStep input.privateState.rest.net senders next (some n) input.privateState.rest.state.pfc port')
      (same : creditOf port' = some c) (some' : n ≠ 0) : False := by
    have paid := step.pays
    unfold LinkPays at paid
    rw [port, credits, same] at paid
    have paid : CreditSpec.charge (CreditProof.balance c) n = some (CreditProof.balance c) := paid.2
    unfold CreditSpec.charge at paid
    split at paid
    · rename_i enough
      have free := congrArg CreditSpec.Balance.free (Option.some.inj paid)
      simp only [CreditProof.balance, CreditSpec.cost] at free enough
      have some'' : c.available_credits.val ≠ 0 := fun none' => by rw [none'] at enough; omega
      have least : ceilDiv n c.unit_bytes.val ≠ 0 := by
        unfold ceilDiv
        split
        · rename_i even
          intro none'
          have := Nat.div_add_mod n c.unit_bytes.val
          rw [even, show n / c.unit_bytes.val = 0 from none'] at this
          exact some' (by simpa using this.symm)
        · exact Nat.succ_ne_zero _
      omega
    · cases paid
  rcases ready_rows on row with row | row | ⟨_, dozes⟩
  · obtain ⟨_, _, _, _, _, _, o, _, _, _, turn, _⟩ := row
    refine pays turn.link' ?_ (sized (some a.key.time_ns.val) o.packet (by rw [turn.state.2]))
    rw [turn.state.2] at kept; exact kept
  · rw [← writing_none (port := r.port) rfl] at row
    obtain ⟨i, stamp, packet, _, _, _, at', step, departs, _⟩ := row
    refine pays step (by rw [departs.rest] at kept; exact kept) (sized stamp packet ?_)
    obtain ⟨_, _, _, _, _, state, _⟩ := departs
    rw [state, at']; rfl
  · rw [dozes.1] at served; exact served idle

/-- A step at a switch is a whole step of its port. -/
theorem switch_row_step {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (row : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩) : SwitchStep r a mark seq input res := by
  generalize eq : (⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row <;> first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; assumption)
    | (injection eq with node; cases node)

/-- **P6. A FIFO port does not serve a packet whose class is paused.** Only this packet waits. -/
theorem paused_not_served {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} {q : image.SwitchQueueState} {time : Option Nat}
    {d : image.PacketDescriptor} (on : a.kind = .TxReady) (alone : input.privateState.rest.queues = [q]) (fifo : q.scheduler = .Fifo)
    (waits : input.privateState.waiting = [some (time, d)]) (paused : SwitchReady.unpaused input.privateState.rest d = false)
    (idle : input.committedService = []) (served : res.nextState.committedService ≠ []) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases switch_row_step row with
  | serves _ i picks =>
    have picks : (SwitchReady.disciplined (HostArm.pathsOf r.values.chosen)).pick input.privateState.rest input.serviceQueue input.privateState.waiting = some i := picks
    simp [SwitchReady.disciplined, alone, SwitchReady.servesHead, fifo, selects, waits, descriptors, paused] at picks
  | dozes _ _ dozes => rw [dozes.1] at served; exact served idle
  | sent kind | arrives kind => cases on.symm.trans kind

/-- **Q1. A port with pause frames counts each packet that it takes.** `incoming` is the link that the packet came over, and `m` is the monitor of this
    link for the class of the packet. -/
theorem taken_not_uncounted {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} {q : image.SwitchQueueState}
    {p : image.PfcQueueState} {time : Option Nat} {d : image.PacketDescriptor} {f : image.FlowDescriptor} {lane : Usize} {small : lane.val < 8}
    {m : LeanGuard.Days.LinkReplay.Monitor} (on : a.kind = .RemoteArrival) (port : Metered r.HPCC input.privateState.rest)
    (alone : input.privateState.rest.queues = [q]) (monitored : pfcOf q.pfc = some p)
    (brought : r.values.content a.payload.val a.target.val = some (time, d)) (data : (∀ header, d.kind ≠ .Pfc header) ∧ ∀ header, d.kind ≠ .CreditReturn header)
    (flow : flowOf input.privateState.rest.net d.flow = some f) (class' : lane.val = PfcControl.Admission.packetClass f d.kind)
    (monitor : meter p (SwitchArrive.enteredOver input.privateState.rest.net (HostArm.pathsOf r.values.chosen d.id) a.target q.egress_link f d.kind) lane small = some m)
    (watches : m.xoff ≠ 0) (sized : d.size_bytes.val ≠ 0) (taken : res.nextState.serviceQueue ≠ input.serviceQueue)
    (uncounted : res.nextState.privateState.rest.queues.map (fun q => pfcOf q.pfc) = [some p]) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  obtain ⟨plain, paused, off⟩ := port
  generalize eq : (⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ : Frame Rows) = g at row
  cases row <;> first
    | (injection eq with node; cases node; done)
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
       try first | (rename_i on' _ _ _; cases on.symm.trans on'; done) | (rename_i on' _ _; cases on.symm.trans on'; done))
  case switchTakes => exact Bool.false_ne_true ((‹Plain r.HPCC _› : Plain r.HPCC input.privateState.rest).2.1.symm.trans paused)
  case creditTakes => exact Bool.false_ne_true (plain.symm.trans (‹Funded r.HPCC _› : Funded r.HPCC input.privateState.rest).1)
  case recordedTakes => exact Bool.false_ne_true (off.symm.trans ‹_›)
  case switchCommand =>
    have row : Commanded r.values.content a input res := by assumption
    obtain ⟨_, _, _, _, header, _, _, _, _, came, is, _⟩ := row
    cases brought.symm.trans came; exact data.1 header is
  case switchRefund =>
    have row : Refunded r.values.content a input res := by assumption
    obtain ⟨_, _, _, _, _, _, header, _, _, _, _, _, came, is, _⟩ := row
    cases brought.symm.trans came; exact data.2 header is
  case switchIdle =>
    have why : SwitchRests a input := by assumption
    cases why with | wake kind | sent kind => cases on.symm.trans kind
  case meteredTakes =>
    have row : MeteredTakes (pathsOf r.values.chosen) r.values.content a mark input res := by assumption
    obtain ⟨q', p0, _, _, f', v, bytes, arrived, lane', small', signals, u, policy, p', one, which, came, known, _, _, _, value, counts', gauged, _, rest⟩ := row
    cases alone.symm.trans one
    cases monitored.symm.trans which
    cases brought.symm.trans came
    cases flow.symm.trans known
    obtain rfl : lane = lane' := UScalar.eq_of_val_eq (class'.trans value.symm)
    split at rest
    swap
    · obtain ⟨_, _, same, _⟩ := rest; exact taken same
    rename_i stays
    obtain ⟨_, _, _, _, _, _, _, _, state⟩ := rest
    rw [state] at uncounted
    have same : p' = p := by
      have : pfcOf (SwitchReady.withPfc q.pfc p') = some p := by simpa using uncounted
      rcases control : q.pfc with _ | (_ | _ | _ | _ | _) <;> rw [control] at this <;> simpa [SwitchReady.withPfc, pfcOf] using this
    subst same
    have after := gauged.1.output.state
    have after : some m = u.state := monitor.symm.trans after
    rw [monitor] at counts'
    unfold PfcControl.Threshold.arrive at counts'
    split at counts'
    · cases counts'; rcases stays with no | no <;> cases no
    rcases decision : PfcControl.Threshold.decision _ with _ | action <;> rw [decision] at counts' <;> simp only [Except.map] at counts'
    · cases counts'
    cases counts'
    have kept' : action ≠ .drop := by rintro rfl; rcases stays with no | no <;> cases no
    simp only [watches, kept', or_self, ite_false, PfcControl.Threshold.change, Option.some.injEq] at after
    have := congrArg LeanGuard.Days.LinkReplay.Monitor.occupancy after
    simp only [counts] at this
    omega

/-! ## What a step may not lose -/

/-- A packet leaves the flow, the message length, the packet size, the window and the answer size of each receiver with selective recovery. -/
theorem Received.keeps {q q' : roce_selective.RoceSelectiveReceiverState} {packet header arrival} (h : Received q packet header arrival q') :
    (q'.flow, q'.total_bytes, q'.mtu_bytes, q'.reorder_packets, q'.ack_size_bytes) = (q.flow, q.total_bytes, q.mtu_bytes, q.reorder_packets, q.ack_size_bytes) := by
  have := h.1
  generalize q'.expected_ord = one, q'.expected_psn = two, q'.high_ord = three, q'.received = four at this
  subst this; rfl

/-- **R1. A receiver with selective recovery keeps its configuration.** If a RoCE data packet arrives and afterwards a receiver of the
    host has another flow, message length, packet size, window or answer size, the step has no row, with or without stages. -/
theorem receiver_not_reconfigured {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} {header}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet) (kind : packet.kind = .RoceData header)
    {sel sel' : roce_selective.HostSelectiveRoceState} (table : input.privateState.rest.state.roce_selective = some sel)
    (table' : res.nextState.privateState.rest.state.roce_selective = some sel') {i : Nat} {q q' : roce_selective.RoceSelectiveReceiverState}
    (before : sel.receivers.val[i]? = some q) (after : sel'.receivers.val[i]? = some q')
    (other : (q'.flow, q'.total_bytes, q'.mtu_bytes, q'.reorder_packets, q'.ack_size_bytes) ≠
      (q.flow, q.total_bytes, q.mtu_bytes, q.reorder_packets, q.ack_size_bytes)) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have still (same : res.nextState.privateState.rest.state.roce_selective = input.privateState.rest.state.roce_selective) : False := by
    rw [table', table] at same
    cases same; cases before.symm.trans after; exact other rfl
  have moved {t t' : roce_selective.RoceSelectiveReceiverState} {position : Usize} {arrival} (at' : sel.receivers.val[position.val]? = some t)
      (received : Received t packet header arrival t')
      (same : res.nextState.privateState.rest.state.roce_selective = some { sel with receivers := sel.receivers.set position t' }) : False := by
    rw [table'] at same
    cases same
    rw [Slice.set_val_eq] at after
    by_cases here : position.val = i
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at after
      cases after; cases before.symm.trans at'; exact other received.keeps
    · rw [List.getElem?_set_ne here] at after
      cases before.symm.trans after; exact other rfl
  cases arrival_rows on brought row with
  | roceData _ row =>
    rcases row with row | row | row | row
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, follows⟩ := row
      exact still (by rw [follows.rest]; rfl)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _, follows⟩ := row
      exact still (by rw [follows.rest]; rfl)
    · obtain ⟨p, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, has, at', _, _, _, received, _, _, rfl, rfl, follows⟩ := row
      obtain rfl := brought.once came
      cases kind.symm.trans is; cases table.symm.trans has
      exact moved at' received (by rw [follows.rest]; rfl)
    · obtain ⟨p, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, has, at', _, _, _, received, _, _, rfl, _, _, follows⟩ := row
      obtain rfl := brought.once came
      cases kind.symm.trans is; cases table.symm.trans has
      exact moved at' received (by rw [follows.rest]; rfl)
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; simp_all [Tallied]
  | reply said => rw [kind] at said; exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | hpccData is | notice is | command is | refund is =>
    cases kind.symm.trans is

/-- **R2. A credit return keeps the telemetry of HPCC.** If a credit return arrives at a host with HPCC and credits and the link of the host
    has other telemetry afterwards, or none, the step has no row. -/
theorem telemetry_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} {header}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet) (kind : packet.kind = .CreditReturn header)
    {link : image.HostPfcState} {credit : image.CreditEgressState} {kept : hpcc.HostHpccState}
    (port : input.privateState.rest.state.pfc = some link) (telemetry : link.extra = some (.CreditHpcc credit kept))
    (lost : ∀ link' credit', res.nextState.privateState.rest.state.pfc = some link' → link'.extra ≠ some (.CreditHpcc credit' kept)) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases arrival_rows on brought row with
  | refund _ row =>
    obtain ⟨_, _, link1, old, free, _, _, port', _, _, _, _, follows⟩ := row
    cases port.symm.trans port'
    refine lost (withBalance link { old with available_credits := free }) { old with available_credits := free } ?_ ?_
    · rw [follows.rest]
    · simp only [withBalance, telemetry]
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; simp_all [Tallied]
  | reply said => rw [kind] at said; exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | command is =>
    cases kind.symm.trans is

/-- **R3. A pause frame or a credit return changes no sender.** If one arrives and the senders of the host are others afterwards, the step has
    no row. The host only asks its card, and the next sender builds its packet at its turn. -/
theorem senders_not_changed {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet)
    (kind : (∃ header, packet.kind = .Pfc header) ∨ ∃ header, packet.kind = .CreditReturn header)
    (other : res.nextState.privateState.rest.state.generators ≠ input.privateState.rest.state.generators) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have no {k : image.PacketKind} (is : packet.kind = k) (one : ∀ header, k ≠ .Pfc header) (two : ∀ header, k ≠ .CreditReturn header) : False := by
    rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩
    exacts [one h (is.symm.trans at'), two h (is.symm.trans at')]
  cases arrival_rows on brought row with
  | command _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, follows⟩ := row; exact other (by rw [follows.rest])
  | refund _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, follows⟩ := row; exact other (by rw [follows.rest])
  | delivered plain => rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩ <;> rw [at'] at plain <;> exact plain
  | tally tallied => rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩ <;> rw [at'] at tallied <;> simp_all [Tallied]
  | reply said => rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩ <;> rw [at'] at said <;> exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is =>
    exact no is (by simp) (by simp)

/-- **R5. The end of a pause wakes the card.** If a resume frame opens a class of an idle host, and the card would then take somebody, the step
    sends a wake-up. A step after which no wake-up is on its way has no row. -/
theorem pause_end_not_ignored {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} {header : image.PfcHeader}
    {link : image.HostPfcState} {mask : LeanGuard.Days.Semantics.Pfc.PauseMask} (on : a.kind = .RemoteArrival)
    (brought : Brings r.values.content a packet) (kind : packet.kind = .Pfc header) (port : input.privateState.rest.state.pfc = some link)
    (sets : PfcControl.Reception.Holds holders link.paused_by_controller mask) (opens : PfcControl.released ⟨mask, [], none, false, 0⟩ (frameAt a header) = true)
    (someone : ∀ sets : SwitchArm.Paused, PfcControl.Reception.Holds holders sets ((frameAt a header).maskAfter mask) →
      tokenAt input { input.privateState.rest with state := { input.privateState.rest.state with
        pfc := some { link with paused_by_controller := sets } } } ≠ none)
    (asleep : res.nextState.privateState.wake = false) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases arrival_rows on brought row with
  | command _ row =>
    obtain ⟨_, header', link', asks, sets', came, is, port', commands, token, named, follows⟩ := row
    cases came.once brought
    cases kind.symm.trans is; cases port.symm.trans port'
    obtain ⟨holds, asked⟩ := commands mask sets
    rw [asked, opens, ite_eq_left rfl] at named
    have some' : token.isSome = true := by
      cases token with
      | some _ => rfl
      | none => exact absurd named.symm (someone sets' holds)
    rw [follows.wake] at asleep
    simp [some'] at asleep
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; exact tallied
  | reply said => rw [kind] at said; exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | refund is =>
    cases kind.symm.trans is

private theorem fixed_go_back_n {g g' : image.FlowGeneratorState} {x x' : image.RoceGenerator} (kind : g.kind = .Roce x)
    (moved : RoceProof.Moved g x g' x') : fixedOf g' = fixedOf g := by
  rw [moved.generator]; unfold fixedOf; rw [kind, moved.sender]

private theorem fixed_selective {g g' : image.FlowGeneratorState} {x x' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
    (kind : g.kind = .Roce x) (moved : SelectiveProof.Moved g x s g' x' s') : fixedOf g' = fixedOf g := by
  rw [moved.generator]; unfold fixedOf; rw [kind, moved.sender]

private theorem fixed_hpcc {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} (kind : g.kind = .Hpcc q)
    (moved : HpccProof.Moved g q g' q') : fixedOf g' = fixedOf g := by
  rw [moved.generator]; unfold fixedOf; rw [kind, moved.sender]

private theorem fixed_swift {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} (kind : g.kind = .Swift q)
    (moved : SwiftProof.Moved g q g' q') : fixedOf g' = fixedOf g := by
  rw [moved.generator]; unfold fixedOf; rw [kind, moved.sender]

/-- A reply leaves the flow, the timer token and the size of the pair. -/
theorem PairAnswers.fixed {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction}
    (does : PairAnswers net packet hops sel link g a o) : fixedOf o.generator = fixedOf g := by
  cases does with
  | @goBackN _ _ _ _ n _ _ _ kind _ _ step => exact fixed_go_back_n (g := RoceProof.note g n) kind step.moved
  | @ack _ _ _ _ _ _ n _ _ _ _ kind _ _ step => exact fixed_selective (g := RoceProof.note g n) kind step.reacts.moved
  | @nack _ _ _ _ _ _ n _ _ _ _ kind _ _ step => exact fixed_selective (g := RoceProof.note g n) kind step.reacts.moved
  | @hpcc _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ kind _ step => exact fixed_hpcc (g := RoceProof.note g n) kind step.moved
  | swift _ kind step => exact fixed_swift kind step.moved

/-- At a host without stages an event starts none. -/
theorem Feeds.idle {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {side} {flow : event.FlowId} {step : StageSpec.Progress}
    {t t' : Tables} {ms : List Begun} (feeds : Feeds net node now sel side flow step t ms t') (bare : ¬Staged t.stages) : t'.senders = t.senders := by
  obtain ⟨stages, counted, starts⟩ := feeds
  rcases starts with ⟨_, _, rfl⟩ | starts
  · rfl
  · cases starts with
    | done => rfl
    | more _ _ stage => exact absurd (Staged.planned counted.planned ⟨_, List.mem_of_getElem? stage⟩) bare

/-- **R4. A reply does not rename a sender.** If feedback for a queue pair arrives at a host without stages, and a sender of the host has another flow,
    timer token or size afterwards, the step has no row. -/
theorem reply_not_renamed {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (bare : ¬Staged input.privateState.rest.state.stages.val)
    (other : res.nextState.privateState.rest.state.generators.val.map fixedOf ≠ input.privateState.rest.state.generators.val.map fixedOf) :
    ¬PairReply r.net r.values.content r.values.carried a mark seq input res := by
  rintro ⟨plan, timer, ⟨_, place, g, o, _, _, _, first, _, at', _, does, _, _, rfl, _, rfl, _, ends⟩, follows⟩
  have moved : (input.privateState.rest.state.generators.set place o.generator).val.map fixedOf = input.privateState.rest.state.generators.val.map fixedOf := by
    rw [alloc.vec.Vec.set_val_eq]; exact set_fixed at' does.fixed
  rw [follows.rest] at other
  rcases ends with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, _, rfl⟩
  · exact other moved
  · have same' : c.senders.val = _ := feeds.idle (by exact bare)
    exact other ((congrArg (·.map fixedOf) same').trans moved)

end DispatchProof.OnSpec
