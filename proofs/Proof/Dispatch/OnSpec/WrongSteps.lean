import Proof.Dispatch.OnSpec
import Proof.Dispatch.Determinism
import Proof.Dispatch.OnSpec.PortInversions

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
    ¬PairTimed r.image r.values.loaded a ∧ TcpTimeout a mark seq input res ∨ PairTimeout r.image r.net a seq input res ∨ PairStale r.image a seq input res ∨
      ¬PairTimed r.image r.values.loaded a ∧ ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false := by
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

/-- **The rows of a pacing timer at a host.** -/
theorem pacing_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .PacingTimer)
    (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    PairTick r.image r.net a seq input res ∨ ¬Ticks r.image a ∧ StageTimer r.net r.values.timed a mark seq input res ∨
      TimedBy r.image r.values.loaded .TcpPacingTimer a ∧ BbrDeparts r.image a mark seq input res := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why with
    | wake kind | sent kind | stale kind | delivered kind | preloaded kind => cases on.symm.trans kind
  case pairTick row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inl row
  case stageTimer unpaired row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr (.inl ⟨unpaired, row⟩)
  case bbrDeparts owned row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    exact .inr (.inr ⟨owned, row⟩)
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
  | .RoceAck _ | .RoceNack _ | .RoceNsccAck _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .HpccAck _ | .HpccNack _
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => True
  | _ => False

/-- A reply comes from feedback of the transport of the pair. -/
theorem PairAnswers.replying {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {g : image.FlowGeneratorState} {o : Reaction}
    (does : PairAnswers net packet hops sel link g a o) : Replying packet.kind := by
  cases does with
  | @goBackN _ nack _ _ _ _ _ said => unfold Says at said; rw [said]; cases nack <;> trivial
  | ack said | nack said => rw [said]; trivial
  | @nscc said _ _ _ _ _ _ _ _ spoken => rw [spoken]; cases said <;> trivial
  | @hpcc _ nack _ _ _ _ _ _ _ _ _ _ said => unfold HpccSays at said; rw [said]; cases nack <;> trivial
  | swift word =>
    unfold Into.SwiftSays at word
    split at word <;> first | exact word.elim | (rename_i is _; rw [is]; trivial)

/-- **The rows of a packet that arrives at a host**: the kind of the packet selects them. -/
inductive Arrives (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host) (res : TransitionResult Rows .host)
    (packet : image.PacketDescriptor) : Prop
  | tcpSegment {header} (kind : packet.kind = .TcpData header) (flat : Unstaged r.net) (row : TcpSegment r.net r.values.content a mark seq input res)
  | stagedSegment {header} (kind : packet.kind = .TcpData header) (staged : ¬Unstaged r.net) (row : StagedSegment r.net r.values.content a mark seq input res)
  | tcpAck {header} (kind : packet.kind = .TcpAck header) (row : TcpAck r.values.content a mark seq input res)
  | stagedAck {header} (kind : packet.kind = .TcpAck header) (row : StagedAck r.net r.values.content a mark seq input res)
  | sackAck {header} (kind : packet.kind = .TcpAck header) (row : SackAcked r.net r.values.content r.values.carried a mark seq input res)
  | sackBlocks {header} (kind : packet.kind = .TcpSackAck header) (row : SackAcked r.net r.values.content r.values.carried a mark seq input res)
  | bbrAck {header} (kind : packet.kind = .TcpAck header) (row : BbrAcked r.net r.values.content r.values.carried a mark seq input res)
  | bbrBlocks {header} (kind : packet.kind = .TcpSackAck header) (row : BbrAcked r.net r.values.content r.values.carried a mark seq input res)
  | trimmedSegment {header} (kind : packet.kind = .RoceTrimmed header) (row : TrimmedSegment r.net r.values.content a mark seq input res)
  | roceData {header} (kind : packet.kind = .RoceData header) (row : RoceData r.net r.values.content a mark seq input res ∨
      StagedRoce r.net r.values.content a mark seq input res ∨ SelectiveSegment r.net r.values.content a mark seq input res ∨
      StagedSelectiveSegment r.net r.values.content a mark seq input res)
  | reply (kind : Replying packet.kind) (row : PairReply r.net r.values.content r.values.carried a mark seq input res)
  | hpccData {header} (kind : packet.kind = .HpccData header) (telemetry : r.HPCC = true) (row : HpccSegment r.net r.values.content r.values.carried a mark seq input res)
  | notice (kind : packet.kind = .StageNotify) (row : StageNotice r.net r.values.content a mark seq input res)
  | command {header} (kind : packet.kind = .Pfc header) (row : HostCommanded r.values.content a mark seq input res)
  | refund {header} (kind : packet.kind = .CreditReturn header) (row : HostRefunded r.values.content a mark seq input res)
  | tally (kind : Tallied r.HPCC input.privateState.rest.state.roce_selective.isSome
      (sacked input.privateState.rest.state.tcp_receivers packet.flow true) packet.kind) (row : Tally r.HPCC r.values.content a mark seq input res)
  | delivered (kind : PlainKind r.HPCC packet.kind) (row : Rests r a mark seq input res)

theorem arrival_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} (on : a.kind = .RemoteArrival)
    (brought : Brings r.values.content a packet) (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) : Arrives r a mark seq input res packet := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    have why' := why
    cases why with
    | delivered _ p _ came plain =>
      obtain rfl := brought.once came
      exact .delivered plain why'
    | wake kind | sent kind | stale kind | preloaded kind => cases on.symm.trans kind
  case sackAcked row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    have ⟨p, _, _, _, ⟨_, _, _, _, _, _, _, came, _, _, _, inputs, _⟩, _⟩ := row
    obtain rfl := brought.once came
    rcases inputs.branch.2 with ⟨_, kind⟩ | ⟨_, kind⟩
    exacts [.sackAck kind row, .sackBlocks kind row]
  case bbrAcked row =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    have ⟨p, _, _, _, ⟨_, _, _, _, _, came, role, _⟩, _⟩ := row
    obtain rfl := brought.once came
    cases kind : packet.kind <;> rw [kind] at role <;> first | exact .bbrAck kind row | exact .bbrBlocks kind row | cases role
  case' trimmedSegment _ row => have ⟨p, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' tcpSegment _ flat row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedSegment _ flat row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' tcpAck _ row => have ⟨p, _, _, _, _, _, ⟨came, kind, _⟩, _⟩ := row
  case' stagedAck _ row => have ⟨p, _, _, _, _, _, _, _, _, ⟨came, kind, _⟩, _⟩ := row
  case' roceData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedRoce _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' selectiveData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedSelectiveData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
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
         | exact .roceData kind (by tauto) | exact .trimmedSegment kind row | exact .reply kind row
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
    transports, and the host has no other sender of its flow. `token`: the event has a token of a pair, and not the packet of a sender with BBR. -/
theorem due_timeout_not_ignored {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
    (on : a.kind = .RetransmissionTimeout) (token : PairTimed r.image r.values.loaded a) (flow : g.flow.val = tokenFlow r.image a)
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
    | @nscc sent rows _ _ _ _ _ _ kind record _ call write _ timer =>
      have record' := write.record
      rw [records, record] at record'
      cases Option.some.inj record'
      cases due with
      | goBackN _ no => cases record.symm.trans no
      | hpcc kind' => cases kind.symm.trans kind'
      | swift kind' => cases kind.symm.trans kind'
      | selective kind' record' live =>
        cases kind.symm.trans kind'; cases record.symm.trans record'
        have on' : roce_selective.live_selective_timeout sent rows a.payload a.key.time_ns = ok true := by
          rw [SelectiveProof.live_selective_timeout_refines (g := g')]
          simp [live.1, live.2]
        obtain ⟨_, _, _, _, _, spent | armed⟩ := selective_timeout_rows on' call
        · have open' := live.1
          simp [LeanGuard.Days.RoceSelective.liveTimeout, SelectiveProof.selectiveSenderState, spent] at open'
        · exact armed (timer.symm.trans none')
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, follows⟩ := row
    exact longer _ (follows.queue.symm.trans lost)
  | stagedSegment _ staged => exact staged flat
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; exact tallied
  | reply said => rw [kind] at said; exact said
  | tcpAck is | stagedAck is | sackAck is | sackBlocks is | bbrAck is | bbrBlocks is | trimmedSegment is | roceData is | hpccData is | notice is | command is | refund is =>
    cases kind.symm.trans is

/-- **An in-window header elicits a NACK for that attempt.** Dropping it, changing its reason or
    losing the original timestamp, retransmission flag or CE echo has no row. -/
theorem header_nack_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {packet : image.PacketDescriptor} {header : image.RoceTrimmedHeader} {sel : roce_selective.HostSelectiveRoceState}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet) (kind : packet.kind = .RoceTrimmed header)
    (active : input.privateState.rest.state.roce_selective = some sel)
    (inside : ∀ t ∈ sel.receivers.val, t.flow = packet.flow →
      let ord := header.psn.val / t.mtu_bytes.val
      ord < t.expected_ord.val + t.reorder_packets.val ∧ t.expected_ord.val ≤ ord + t.reorder_packets.val)
    (lost : ¬∃ d h, some (some a.key.time_ns.val, d) ∈ res.nextState.privateState.waiting ∧
      d.flow = packet.flow ∧ d.kind = .RoceSelectiveNack h ∧ h.acknowledgment = header.psn ∧
      h.echoed_sent_time_ns = header.sent_time_ns ∧ h.ce_echo = packet.ecn_marked ∧ h.retransmission = header.retransmission ∧
      h.reason = if header.last_hop then .TrimmedLastHop else .Trimmed) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases arrival_rows on brought row with
  | trimmedSegment _ row =>
    obtain ⟨_, h, _, _, t, _, _, out, _, _, came, tag, table, at', flow, _, _, reply, rfl, _, follows⟩ := row
    obtain rfl := brought.once came
    cases tag.symm.trans kind
    cases active.symm.trans table
    obtain ⟨near, far⟩ := inside t (List.mem_of_getElem? at') flow
    obtain ⟨reply', spec, sent⟩ := reply none
    simp only [TrimSpec.onTrimmed, TrimProof.arrivalOf, SelectiveProof.receiverState, not_le.mpr near, not_lt.mpr far,
      decide_false, Bool.or_self, Bool.false_eq_true, ite_false] at spec
    split at spec
    · cases spec
    cases spec
    rcases out with _ | ⟨d, wake⟩
    · exact sent
    obtain ⟨n, names, shape, _⟩ := sent
    refine lost ⟨{ d with ecn_marked := false }, n, ?_, ?_, ?_, UScalar.eq_of_val_eq names.1.psn,
      names.2.2.1, names.1.ce, names.1.retransmission, ?_⟩
    · rw [follows.waiting]
      exact (List.mem_insertIdx (spot_le d a.key.time_ns input.privateState.waiting)).mpr (.inl rfl)
    · rw [shape]
    · rw [shape]
    · rw [names.1.reason]
      by_cases last : header.last_hop = true <;> simp [last]
  | reply tag | tally tag | delivered tag => rw [kind] at tag; exact tag
  | _ tag => cases kind.symm.trans tag

/-- **A SACK sender must record new blocks.** Suppose that the carried ranges change the scoreboard
    according to `onAck` and the flow stays open, and that the sender is none with BBR. A host that keeps its old scoreboards has no row. -/
theorem sack_blocks_not_ignored {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {packet : image.PacketDescriptor} {header : image.TcpSackAckHeader} {table : image.SackHost} {blocks : image.SackReply}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet) (kind : packet.kind = .TcpSackAck header)
    (active : sacked input.privateState.rest.state.tcp_receivers packet.flow true = true)
    (mode : input.privateState.rest.state.tcp_receivers = .WithSack table)
    (free : ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) packet.flow)
    (carried : (r.values.carried a.payload.val a.target.val).2 = some blocks)
    (changes : ∀ g ∈ input.privateState.rest.state.generators.val, g.flow = packet.flow → ∀ s, g.kind = .Tcp s →
      ∀ b, (packet.flow, b) ∈ table.senders.entries →
      let ack : SackSpec.Ack := ⟨header.acknowledgment.val, (blocks.ranges.val.take header.block_count.val).map SackProof.pair,
        header.echoed_sent_time_ns.val, packet.ecn_marked, 0⟩
      let after := ((SackProof.senderOf s b (Sack.deadline s)).onAck ack a.key.time_ns.val).1
      after.una < s.total_bytes.val ∧ after.sacked ≠ SackProof.Ring.view b.ranges)
    (unchanged : scores res.nextState.privateState.rest.state.tcp_receivers = scores input.privateState.rest.state.tcp_receivers) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases arrival_rows on brought row with
  | sackBlocks _ row =>
    obtain ⟨_, step, _, _, hears, result⟩ := row
    obtain ⟨position, nodes, rows, next, o, _, _, came, _, _, _, pre, written, _, rfl, _⟩ := hears
    obtain rfl := brought.once came
    have table' := pre.mode
    simp only [withReply, mode, carried, Option.map_some, Option.toList_some, image.TcpReceivers.WithSack.injEq] at table'
    have entries : table.senders.entries = rows.before ++ (packet.flow, rows.board) :: rows.after := by
      have e := pre.entries
      rw [← table'] at e
      exact e
    have diff := changes rows.gen (List.mem_of_getElem? pre.position) pre.flow _ pre.kind rows.board
      (by rw [entries]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_, ack, decoded, did, _, _, completed⟩ := written.rule
    rcases decoded with ⟨tag, _⟩ | ⟨h, reply, tag, read, _, _, edge, echo, ce, count, ranges⟩
    · cases kind.symm.trans tag
    cases tag.symm.trans kind
    rw [← table'] at read
    simp [Sack.readOption] at read
    subst reply
    simp only [SackProof.ackOf, SackProof.blocksOf, edge, echo, ce, count, ranges] at did
    dsimp only at diff
    rw [did] at diff
    have open' : o.tcp.highest_ack ≠ o.tcp.total_bytes := by
      rw [written.total]
      exact fun eq => (Nat.ne_of_lt diff.1) (congrArg UScalar.val eq)
    have none' : step.completed = none := by rw [completed]; simp [Sack.completion, open']
    rcases result with ⟨_, follows⟩ | ⟨ended, _⟩
    · rw [follows.rest, mode] at unchanged
      change scores (withoutOptions next.tcp_receivers) = some ⟨table.senders, table.bbr⟩ at unchanged
      rw [scores_withoutOptions, written.frame] at unchanged
      have same : rows.before ++ (packet.flow, o.board) :: rows.after = table.senders.entries := by
        rw [← show rows.gen.flow = packet.flow from pre.flow]
        exact congrArg (·.senders.entries) (Option.some.inj unchanged)
      rw [entries] at same
      have equal := (List.cons.inj (List.append_cancel_left same)).1
      exact diff.2 (congrArg (fun b : sack.SackSender => SackProof.Ring.view b.ranges) (Prod.mk.inj equal).2)
    · exact ended none'
  | bbrBlocks _ row =>
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, came, _, _, on, _⟩, _⟩ := row
    obtain rfl := brought.once came
    exact free on
  | tally tag => rw [kind, Tallied, active] at tag; cases tag
  | reply tag | delivered tag => rw [kind] at tag; exact tag
  | _ tag => cases kind.symm.trans tag

/-- **P2. The segment that a TCP timeout sends again joins the queue.** The host has only TCP senders, and none with BBR,
    which waits when its pacing rate allows no packet yet. The timer of one of them is due. -/
theorem tcp_retry_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
    (on : a.kind = .RetransmissionTimeout) (tcp : ∀ g ∈ input.privateState.rest.state.generators.val, ∃ s, g.kind = .Tcp s)
    (mem : g ∈ input.privateState.rest.state.generators.val) (due : TcpProof.Host.fires a g = true)
    (free : ∀ flow, ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) flow)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have other {place : Usize} {g' : image.FlowGeneratorState} (at' : input.privateState.rest.state.generators.val[place.val]? = some g')
      (pair : QueuePair g') : False := by
    obtain ⟨s, tcp⟩ := tcp g' (List.mem_of_getElem? at')
    rcases pair with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases tcp.symm.trans is
  intro row
  rcases timeout_rows on row with ⟨_, row⟩ | row | row | row
  · have longer := row.queued free even
    rw [lost] at longer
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
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl⟩, follows⟩ := row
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

/-- The packet that a pair builds has the flow of the pair. -/
theorem PairFrames.flow {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {c : scalar.host.pair.Context}
    {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment} (does : PairFrames c link sel next sourced g o) : o.packet.flow = c.flow := by
  cases does with
  | goBackN _ _ _ step => exact congrArg (·.flow) step.data
  | selective _ _ _ step => exact congrArg (·.flow) step.data
  | nscc _ _ _ _ call =>
    obtain ⟨_, _, made, _⟩ := Sizes.selective_frame call
    exact congrArg image.PacketDescriptor.flow (same made).symm
  | hpcc _ _ step => obtain ⟨_, _, _, _, step⟩ := step []; obtain ⟨_, _, data⟩ := step.data; exact congrArg (·.flow) data
  | swift _ _ step => exact congrArg (·.flow) step.data
  | falcon _ flow => exact flow

/-- **P3. A host sends a packet of its queue, or the next one of a sender.** If a wake-up starts a packet that did not wait in the queue (allowing for the departure stamp), and
    no sender of the host has its flow, the step has no row. -/
theorem strange_packet_not_sent {input : RoleState Rows .host} {res : TransitionResult Rows .host} {time : Option Nat} {p : image.PacketDescriptor}
    (on : a.kind = .TxReady) (idle : input.committedService = []) (busy : res.nextState.committedService ≠ [])
    (starts : res.nextState.privateState.serving = [some (time, p)])
    (new : ∀ d, nsccWrite (selectiveOn r.net) a.key.time_ns d = p → some (time, d) ∉ input.privateState.waiting)
    (other : ∀ g ∈ input.privateState.rest.state.generators.val, p.flow ≠ g.flow) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  rcases ready_rows on row with row | row | ⟨_, dozes⟩
  · obtain ⟨_, _, _, g, _, _, o, _, _, _, turn, _⟩ := row
    rw [turn.state.2] at starts
    simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at starts
    obtain ⟨_, rfl⟩ := starts
    exact other g (List.mem_of_getElem? turn.sender) turn.frame.flow
  · rw [← writing_none (port := r.port)] at row
    obtain ⟨i, stamp, packet, _, _, _, at', _, ⟨_, _, _, _, _, state, _⟩, _⟩ := row
    rw [state, at'] at starts
    change [some (stamp, nsccWrite (selectiveOn r.net) a.key.time_ns packet)] = [some (time, p)] at starts
    simp only [List.cons.injEq, Option.some.injEq, and_true] at starts
    cases Prod.mk.inj starts with
    | intro time' sent => subst time; exact new packet sent (List.mem_of_getElem? at')
  · rw [dozes.1] at busy; exact busy idle

/-- For every other packet kind, the test for a new packet is exactly
    non-membership in the input queue, even in a mixed run. -/
theorem strange_packet_not_sent_plain {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {time : Option Nat} {p : image.PacketDescriptor}
    (plain : nsccAck (selectiveOn r.net) p.kind = false)
    (on : a.kind = .TxReady) (idle : input.committedService = []) (busy : res.nextState.committedService ≠ [])
    (starts : res.nextState.privateState.serving = [some (time, p)]) (new : some (time, p) ∉ input.privateState.waiting)
    (other : ∀ g ∈ input.privateState.rest.state.generators.val, p.flow ≠ g.flow) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  refine strange_packet_not_sent on idle busy starts ?_ other
  rintro d rfl
  have off : nsccAck (selectiveOn r.net) d.kind = false := by
    cases k : d.kind <;> try rfl
    simp only [nsccWrite, k, nsccKind] at plain
    split at plain
    · split at plain <;> exact plain
    · exact plain
  rwa [nscc_untouched off] at new

/-- **P11. A RoCE pair with a record of selective recovery never takes a step of Go-back-N**, at its turn, at a tick and at a timeout. -/
theorem recorded_not_go_back_n {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {pair : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} (kind : g.kind = .Roce pair) (recorded : recordFor sel g.flow = some s) :
    match controlFor sel g.flow with
    | none =>
      (∀ {c link next sourced} {o : Shipment}, PairFrames c link sel next sourced g o →
        ∃ g' r' s' rows ends packet, SelectiveProof.Frames c link g pair s next sourced o.frame g' r' s' o.next o.sourced rows ends packet) ∧
      (∀ {c} {new : Renewal}, PairTicks c sel g new → ∃ r' rows, SelectiveProof.Ticks c g pair s new.tick new.generator r' rows) ∧
      ∀ {stop} {new : Renewal}, PairExpires stop sel g a new →
        ∃ out r' s' priority bound k, SelectiveProof.Expires a.target a g.flow priority false stop g pair s out new.generator r' s' bound k
    | some n =>
      (∀ {c link next sourced} {o : Shipment}, PairFrames c link sel next sourced g o →
        ∃ r' s' n' rows, scalar.host.pair.selective_frame c g pair s (some n) next sourced link ⟨none, none⟩ =
          ok (.Ok o.frame, o.new.generator, r', s', some n', o.next, o.sourced, rows)) ∧
      (∀ {c} {new : Renewal}, PairTicks c sel g new →
        ∃ r' rows, scalar.host.pair.selective_tick c g pair s (some n) ⟨none, none⟩ =
          ok (.Ok new.tick, new.generator, r', some n, rows)) ∧
      ∀ {stop} {new : Renewal}, PairExpires stop sel g a new →
        ∃ out r' s' n' priority, scalar.selective.timeout g pair s (some n) a.target a g.flow priority stop false =
          ok (.Ok (some out), new.generator, r', s', some n') := by
  split <;> rename_i table <;> refine ⟨fun does => ?_, fun does => ?_, fun does => ?_⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other | falcon other => cases kind.symm.trans other
    | nscc _ _ control => cases table.symm.trans control
    | selective kind' record _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, _, _, _, _, step⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other => cases kind.symm.trans other
    | nscc _ _ control => cases table.symm.trans control
    | selective kind' record _ _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, step⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other => cases kind.symm.trans other
    | nscc _ _ control => cases table.symm.trans control
    | selective kind' record _ _ _ step =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record
      exact ⟨_, _, _, _, _, _, step⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other | falcon other => cases kind.symm.trans other
    | selective _ _ _ _ plain => cases table.symm.trans plain
    | nscc kind' record control _ call =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record; cases table.symm.trans control
      exact ⟨_, _, _, _, call⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other => cases kind.symm.trans other
    | selective _ _ _ _ _ plain => cases table.symm.trans plain
    | nscc kind' record control _ call =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record; cases table.symm.trans control
      exact ⟨_, _, call⟩
  · cases does with
    | goBackN _ no => cases recorded.symm.trans no
    | hpcc other | swift other => cases kind.symm.trans other
    | selective _ _ _ _ _ _ plain => cases table.symm.trans plain
    | nscc kind' record control call =>
      cases kind.symm.trans kind'; cases recorded.symm.trans record; cases table.symm.trans control
      exact ⟨_, _, _, _, _, call⟩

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
  · rw [← writing_none (port := r.port)] at row
    obtain ⟨i, stamp, packet, _, _, _, at', step, departs, _⟩ := row
    refine pays step (by rw [departs.rest] at kept; exact kept) (sized stamp (nsccWrite (selectiveOn r.net) a.key.time_ns packet) ?_)
    obtain ⟨_, _, _, _, _, state, _⟩ := departs
    rw [state, at']; rfl
  · rw [dozes.1] at served; exact served idle

/-- A step at a switch is a whole step of its port. -/
theorem switch_row_step {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (row : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩) : SwitchStep r a mark seq input res := by
  generalize eq : (⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row <;> first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; first | assumption | exact .ports (by assumption) (by assumption))
    | (injection eq with node; cases node)

section Ports

variable {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {ps next : List PortRow} {p p' : PortRow} {q : image.SwitchQueueState}

/-- The physical uplink of the queue cannot be heavier than either
    sampled neighbour or the one in memory. Both readings are made
    before admission, including the packet already in service. -/
theorem heavier_uplink_not_taken {b : AdaptiveProof.Arrival} {selected other : U32} {high low : U64}
    (many : input.privateState.rest.queues.length ≠ 1) (on : a.kind = .RemoteArrival)
    (link : Adaptive.Junction r a input b selected)
    (asked : other.val = b.hops[(AdaptiveArm.draws b).1]! ∨ other.val = b.hops[(AdaptiveArm.draws b).2]! ∨
      b.st.memory = some other)
    (actual : b.measure selected = ok (.Ok high)) (alternative : b.measure other = ok (.Ok low))
    (heavier : low.val < high.val) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  obtain ⟨⟨i, j, _, _, poll⟩, _⟩ := link.compared (((switch_row_step row).grouped many).routing on)
  have compared : AdaptiveArm.Asked b i j other := by
    rcases asked with left | right | remembered
    · exact .inl (UScalar.eq_of_val_eq (left.trans poll.first))
    · exact .inr (.inl (UScalar.eq_of_val_eq (right.trans poll.second)))
    · exact .inr (.inr remembered)
  have least := poll.least compared
  rw [poll.reads _ poll.selected _ actual, poll.reads _ compared _ alternative] at least
  exact Nat.not_lt_of_ge least heavier

/-- The post-admission memory names the physical neighbour of the
    selected port even when the admission policy dropped the packet. -/
theorem wrong_memory_rejected {b : AdaptiveProof.Arrival} {selected : U32}
    (many : input.privateState.rest.queues.length ≠ 1) (on : a.kind = .RemoteArrival)
    (link : Adaptive.Junction r a input b selected)
    (wrong : Adaptive.remembered r a b.node.state_slot.val ≠ some selected) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ :=
  fun row => wrong (link.compared (((switch_row_step row).grouped many).routing on)).2

/-- A packet in the busy slot after a wake must be the winner of the
    local discipline when the header FIFO is empty. -/
theorem out_of_order_not_started {payload : Nat}
    (many : input.privateState.rest.queues.length ≠ 1) (wake : a.kind = .TxReady)
    (layout : input.privateState.layout = some ps) (found : ps[r.values.slot a]? = some p)
    (queue : (input.privateState.rest.focus (r.values.slot a)).queues = [q])
    (data : SwitchArm.headers (input.privateState.rest.focus (r.values.slot a)) = 0)
    (after : res.nextState.privateState.layout = some next) (read : next[r.values.slot a]? = some p')
    (service : p'.busy = some payload)
    (wrong : ∀ state, ¬Chosen q (fun _ => true)
      (waitingAt ps (r.values.slot a) p input.privateState.waiting) payload state) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have spec := ((switch_row_step row).grouped many).at_layout layout
  obtain ⟨state, chosen⟩ := (spec.ready wake).served found queue data after read service
  exact wrong state chosen

/-- Changing even one neighbour's queue, service, byte or scheduler
    state, marks or saved packet copies is not a row. -/
theorem neighbour_not_changed {k : Nat}
    (many : input.privateState.rest.queues.length ≠ 1) (layout : input.privateState.layout = some ps)
    (after : res.nextState.privateState.layout = some next)
    (away : (if a.kind = .TxComplete then Private.slot ps a.payload.val else r.values.slot a) ≠ k)
    (wrong : next[k]? ≠ ps[k]? ∨
      res.nextState.privateState.rest.focus k ≠ { input.privateState.rest.focus k with
        arrived := res.nextState.privateState.rest.arrived, dropped := res.nextState.privateState.rest.dropped } ∨
      ∃ p, ps[k]? = some p ∧ ∃ packet ∈ p.queue ++ p.busy.toList, ¬CopiesAgree input res.nextState packet) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  obtain ⟨_, eq, _, others⟩ := (((switch_row_step row).grouped many).at_layout layout).others
  cases after.symm.trans eq
  obtain ⟨same, fields, copies⟩ := others k away
  rcases wrong with changed | changed | ⟨p, at', packet, mem, changed⟩
  · exact changed same
  · exact changed fields
  · exact changed (copies p at' packet mem)

end Ports

open SwitchArrive in
/-- **A cut joins the high FIFO as a header.** The id keeps its position alongside the descriptor.
    The port installs the new high queue and leaves the data byte counter alone. -/
theorem trimmed_not_misqueued {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {q : image.SwitchQueueState} {time : Option Nat} {p : image.PacketDescriptor} {header : image.RoceDataHeader}
    {v : alloc.vec.Vec U64} {bytes size : U64} {port : trim.TrimQueueState}
    (on : a.kind = .RemoteArrival) (one : input.privateState.rest.queues = [q])
    (credit : SwitchReady.onCredit input.privateState.rest = false) (pause : SwitchReady.paused input.privateState.rest = false)
    (came : r.values.content a.payload.val a.target.val = some (time, p)) (kind : p.kind = .RoceData header)
    (depth : input.privateState.rest.bytes = some v) (held : v.val[0]? = some bytes)
    (cut : Admission input.privateState.rest q bytes (behind input.privateState.rest input.privateState.waiting).length
      p a mark (.high port (some size)))
    (wrong : let kept := input.privateState.rest
      let h := QueueRecord.cutHeader header (lastHop kept.net q.egress_link p)
      let short := { p with size_bytes := size, kind := .RoceTrimmed h, ecn_marked := false }
      res.nextState.serviceQueue ≠ input.serviceQueue.insertIdx (SwitchArm.headers kept) a.payload.val ∨
      res.nextState.privateState.waiting ≠ input.privateState.waiting.insertIdx (SwitchArm.headers kept) (some (time, short)) ∨
      res.nextState.privateState.rest.queues ≠ [{ q with pfc := withPort q.pfc port }] ∨
      res.nextState.privateState.rest.bytes ≠ kept.bytes) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases switch_row_step row with
  | ports many => exact many (by rw [one]; rfl)
  | arrives _ l does state =>
    simp only [landings, came, Option.map_some, kind, queueing, credit, pause, Bool.false_eq_true, ite_false,
      arrival, arrivalAt, one, depth, held] at does
    cases count : U64.checked_add input.privateState.rest.arrived 1#u64 with
    | none => rw [count] at does; cases does
    | some n =>
      simp only [count, cut.1] at does
      have short : reshaped input.privateState.rest.net q.egress_link p (some size) =
          { p with size_bytes := size, kind := .RoceTrimmed (QueueRecord.cutHeader header
            (lastHop input.privateState.rest.net q.egress_link p)) } := by simp [reshaped, kind]
      rw [short] at does
      cases does
      rw [state] at wrong
      rcases wrong with bad | bad | bad | bad
      · exact bad rfl
      · exact bad rfl
      · exact bad rfl
      · exact bad depth.symm
  | serves kind | dozes kind | sent kind => cases on.symm.trans kind

/-- **A departure mark reaches both children.** When the departure policy marks the selected packet,
    the step cannot send either its completion or its remote arrival without CE. -/
theorem departure_mark_not_lost {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {q : image.SwitchQueueState} {i : Nat} {time : Option Nat} {p : image.PacketDescriptor}
    (on : a.kind = .TxReady) (one : input.privateState.rest.queues = [q]) (valid : QueueRole.Admitted q.drop_mark)
    (pick : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = some i)
    (waits : input.privateState.waiting[i]? = some (some (time, p)))
    (marks : departureMark input.privateState.rest.net a.target q p
      ((r.port.start .switch input.privateState.rest input.privateState.waiting i a).bytes.bind (·.val[0]?)) = true)
    (lost : ¬∃ done ∈ res.children, ∃ child ∈ res.children, done.kind = .txComplete ∧ child.kind = .remoteArrival ∧
      input.serviceQueue[i]? = some child.payload ∧ done.payload = child.payload ∧ done.ecnMarked = true ∧ child.ecnMarked = true) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases switch_row_step row with
  | ports many => exact many (by rw [one]; rfl)
  | serves _ j chooses departs wireMarks =>
    cases pick.symm.trans chooses
    obtain ⟨_, _, there, done, finished, child, sent, endKind, arrival, at', _, payload, same, marked⟩ := wireMarks
    cases waits.symm.trans there
    have ce := marked q one valid
    obtain ⟨_, _, _, _, _, state, _⟩ := departs
    rw [state] at ce
    change child.ecnMarked = (_ || departureMark _ _ _ _
      ((r.port.start .switch input.privateState.rest input.privateState.waiting i a).bytes.bind (·.val[0]?))) at ce
    rw [marks, Bool.or_true] at ce
    exact lost ⟨done, finished, child, sent, endKind, arrival, at', payload, same.trans ce, ce⟩
  | dozes _ none' => cases pick.symm.trans none'
  | sent kind | arrives kind => cases on.symm.trans kind

/-- **P6. A FIFO port does not serve a packet whose class is paused.** Only this packet waits. -/
theorem paused_not_served {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} {q : image.SwitchQueueState} {time : Option Nat}
    {d : image.PacketDescriptor} (on : a.kind = .TxReady) (alone : input.privateState.rest.queues = [q]) (fifo : q.scheduler = .Fifo)
    (waits : input.privateState.waiting = [some (time, d)]) (paused : SwitchReady.unpaused input.privateState.rest d = false)
    (idle : input.committedService = []) (served : res.nextState.committedService ≠ []) :
    ¬OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  intro row
  cases switch_row_step row with
  | ports many => exact many (by rw [alone]; rfl)
  | serves _ i picks =>
    have picks : (SwitchReady.disciplined (HostArm.pathsOf r.values.chosen)).pick input.privateState.rest input.serviceQueue input.privateState.waiting = some i := picks
    simp [SwitchReady.disciplined, alone, SwitchReady.servesHead, fifo, selects, waits, descriptors, paused] at picks
    -- Only the high FIFO could bypass the pause. Such a port cannot also have a PFC controller.
    obtain ⟨p, which⟩ : ∃ p, pfcOf q.pfc = some p := by
      cases h : pfcOf q.pfc with
      | none => simp [SwitchReady.unpaused, alone, h] at paused
      | some p => exact ⟨p, rfl⟩
    have reject (controls : ∀ q, input.privateState.rest.queues = [q] → SwitchArm.Compatible q.pfc) : False :=
      picks.1 (by simp [SwitchArm.headers, alone, SwitchReady.high_pause (controls q alone) which])
    generalize eq : wire a mark = e at row
    cases row <;> obtain ⟨rfl, rfl⟩ := wire_same eq
    case switchPorts => exact (‹input.privateState.rest.queues.length ≠ 1›) (by rw [alone]; rfl)
    case switchIdle => exact reject (by assumption)
    case stampedSends => exact reject (by assumption)
    case switchSends =>
      have off := (‹Plain r.HPCC _› : Plain r.HPCC input.privateState.rest).2.1
      simp [SwitchReady.paused, alone, which] at off
    case creditSends =>
      have paid := (‹Funded r.HPCC _› : Funded r.HPCC input.privateState.rest).1
      simp only [SwitchReady.onCredit, alone, Option.isSome_iff_exists] at paid
      obtain ⟨_, credit⟩ := paid
      cases which.symm.trans (SwitchReady.credit_alone credit)
    case meteredSends =>
      have sends : MeteredSends (pathsOf r.values.chosen) a input res := by assumption
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, one, _, chosen, _⟩ := sends
      cases alone.symm.trans one
      simp [Chosen, fifo, waits, descriptors, paused] at chosen
    all_goals cases on.symm.trans ‹_ = _›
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
  generalize eq : wire a mark = e at row
  cases row <;> obtain ⟨rfl, rfl⟩ := wire_same eq
  case switchPorts => exact (‹input.privateState.rest.queues.length ≠ 1›) (by rw [alone]; rfl)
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
      rcases control : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rw [control] at this <;> simpa [SwitchReady.withPfc, pfcOf] using this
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
  all_goals cases on.symm.trans ‹_ = _›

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
  have still (same : res.nextState.privateState.rest.state.roce_selective.map (·.receivers) =
      input.privateState.rest.state.roce_selective.map (·.receivers)) : False := by
    rw [table', table] at same
    rw [show sel'.receivers = sel.receivers from Option.some.inj same] at after
    cases before.symm.trans after; exact other rfl
  have moved {t t' : roce_selective.RoceSelectiveReceiverState} {position : Usize} {arrival} (at' : sel.receivers.val[position.val]? = some t)
      (received : Received t packet header arrival t')
      (same : res.nextState.privateState.rest.state.roce_selective.map (·.receivers) = some (sel.receivers.set position t')) : False := by
    rw [table'] at same
    rw [show sel'.receivers = sel.receivers.set position t' from Option.some.inj same, Slice.set_val_eq] at after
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
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, feeds, follows⟩ := row
      exact still (by rw [follows.rest]; exact feeds.recovery.1.receivers)
    · obtain ⟨p, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, has, at', _, _, _, received, updated, _, _, rfl, rfl, follows⟩ := row
      obtain rfl := brought.once came
      cases kind.symm.trans is; cases table.symm.trans has
      exact moved at' received (by
        rw [follows.rest]
        exact congrArg (fun h : roce_selective.SelectiveRows => some h.receivers) updated.rows)
    · obtain ⟨p, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, has, at', _, _, _, received, updated, _, _, rfl, _, feeds, follows⟩ := row
      obtain rfl := brought.once came
      cases kind.symm.trans is; cases table.symm.trans has
      exact moved at' received (by
        rw [follows.rest]
        exact feeds.recovery.1.receivers.trans (congrArg (fun h : roce_selective.SelectiveRows => some h.receivers) updated.rows))
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; simp_all [Tallied]
  | reply said => rw [kind] at said; exact said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | sackAck is | sackBlocks is | bbrAck is | bbrBlocks is | trimmedSegment is | hpccData is | notice is | command is | refund is =>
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
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | sackAck is | sackBlocks is | bbrAck is | bbrBlocks is | trimmedSegment is | roceData is | hpccData is | notice is | command is =>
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
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | sackAck is | sackBlocks is | bbrAck is | bbrBlocks is | trimmedSegment is | roceData is | hpccData is | notice is =>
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
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | sackAck is | sackBlocks is | bbrAck is | bbrBlocks is | trimmedSegment is | roceData is | hpccData is | notice is | refund is =>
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
  | nscc spoken _ kind _ _ call =>
    obtain ⟨_, _, fed⟩ := SelectiveSaid.parts spoken call
    simp only [fixedOf, kind, fed.kind, fed.settles.flow, fed.steps.token, fed.steps.mtu, fed.steps.total]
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
