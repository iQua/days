import Proof.Dispatch.OnSpec
import Proof.Dispatch.Port

/-! # Steps that no row accepts

Each theorem takes a wrong step of a run without Swift and says that no row of `OnSpec` holds for it. `host_rows`, `arrival_rows` and
`switch_rows` say which rows an event can have: the kind of the event selects them, and for a packet that arrives, the kind of the packet. The last
part is about steps that change a receiver, a sender or the link in a field that the step may not touch. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {mark : Bool} {seq : U64} {id slot : Nat} {sum : RunSummary}

/-! ## The rows of an event -/

private theorem wire_same {a b : Raw} {m n : Bool} (eq : wire a m = wire b n) : a = b ∧ m = n :=
  ⟨Tcp.wire_injective (congrArg (fun e : DaysExecutor.Event => { e with ecnMarked := false }) eq), congrArg DaysExecutor.Event.ecnMarked eq⟩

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
    TcpTimeout a mark seq input res ∨ RoceTimeout r.net a seq input res ∨ Expired r.image a input ∨ SelectiveTimeout r.net a seq input res ∨
      SelectiveExpired r.image a input ∨ HpccTimeout r.net a seq input res ∨ HpccExpired r.image a input ∨
      ¬Ticks r.image a ∧ ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why <;> first | (exfalso; simp_all; done) | (rename_i unpaired none' _; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨unpaired, none'⟩)))))))
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
       first
         | (exfalso; rename_i on' _; cases on.symm.trans on'; done)
         | (exfalso; rename_i on' _ _; cases on.symm.trans on'; done)
         | exact .inl (by assumption) | exact .inr (.inl (by assumption)) | exact .inr (.inr (.inl (by assumption))) | exact .inr (.inr (.inr (.inl (by assumption))))
         | exact .inr (.inr (.inr (.inr (.inl (by assumption))))) | exact .inr (.inr (.inr (.inr (.inr (.inl (by assumption)))))) | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by assumption))))))))
    | (injection eq with node; cases node)

/-- **The rows of a wake-up at a host.** -/
theorem ready_rows {input : RoleState Rows .host} {res : TransitionResult Rows .host} (on : a.kind = .TxReady)
    (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    HostSends r r.port a seq input res ∨ r.HPCC = false ∧ HostPays r r.port a seq input res ∨ r.HPCC = true ∧ RecordedPays r a seq input res ∨
      serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc input.privateState.waiting = none ∧ Dozes input res := by
  generalize eq : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) = f at row
  cases row
  case hostIdle why =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases why <;> first | (exfalso; simp_all; done) | (rename_i none' dozes; exact .inr (.inr (.inr ⟨none', dozes⟩)))
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
       first
         | (exfalso; rename_i on' _; cases on.symm.trans on'; done)
         | (exfalso; rename_i on' _ _; cases on.symm.trans on')
         | exact .inl (by assumption)
         | exact .inr (.inl ⟨by assumption, by assumption⟩) | exact .inr (.inr (.inl ⟨by assumption, by assumption⟩)))
    | (injection eq with node; cases node)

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
  | roceAck {header nack} (kind : Says packet.kind header nack) (row : RoceAck r.net r.values.content a mark seq input res ∨
      StagedRoceAck r.net r.values.content a mark seq input res)
  | selectiveReply {said : SelectiveSaid} (kind : packet.kind = said.kind) (row : Unstaged r.net ∧ SelectiveReply r.net r.values.content a mark seq input res ∨
      ¬Unstaged r.net ∧ StagedSelectiveReply r.net r.values.content a mark seq input res)
  | hpccData {header} (kind : packet.kind = .HpccData header) (telemetry : r.HPCC = true) (row : HpccSegment r.net r.values.content r.values.carried a mark seq input res)
  | hpccAck {header nack} (kind : HpccSays packet.kind header nack) (telemetry : r.HPCC = true)
      (row : StagedHpccAck r.net r.values.content r.values.carried a mark seq input res)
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
  case' roceAck _ _ row => have ⟨p, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedRoceAck _ _ row => have ⟨p, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' selectiveReply _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stagedSelectiveReply _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' hpccData _ _ row => have ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' hpccAck _ _ row => have ⟨p, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' stageNotice _ row => have ⟨p, _, _, _, came, kind, _⟩ := row
  case' hostCommand _ row => have ⟨p, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' hostRefund _ row => have ⟨p, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := row
  case' tally _ row => have ⟨p, _, came, kind, _⟩ := row
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq; obtain rfl := brought.once came
       first
         | exact .tcpSegment kind ‹_› row | exact .stagedSegment kind ‹_› row | exact .tcpAck kind row | exact .stagedAck kind row
         | exact .dcqcnData kind row | exact .dcqcnCnp kind row | exact .roceData kind (by tauto) | exact .roceAck kind (by tauto)
         | exact .selectiveReply kind (by tauto) | exact .hpccData kind ‹_› row | exact .hpccAck kind ‹_› row | exact .notice kind row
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

/-- A host that does nothing keeps its event counter, so it sent no timer. -/
theorem Fires.quiet {input : RoleState Rows .host} {n : Nat} {rest : HostArm.Kept} {ops} {children : List DaysExecutor.Event}
    (number : n = input.privateState.cursor) (fires : Fires input a n rest ops (ignore sum input children)) : ops = [] := by
  have := congrArg (fun s => s.privateState.cursor) fires.state
  simp only [ignore] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **W1. A due timeout of a RoCE pair cannot be ignored.** The host has one sender, a Go-back-N pair whose timer is due. -/
theorem due_timeout_not_ignored {input : RoleState Rows .host} {g : image.FlowGeneratorState} {pair : image.RoceGenerator}
    (on : a.kind = .RetransmissionTimeout) (token : Ticks r.image a) (alone : input.privateState.rest.state.generators.val = [g])
    (kind : g.kind = .Roce pair) (bare : Bare input.privateState.rest.state.roce_selective g.flow) (due : RoceProof.expires g pair a = true)
    (children : List DaysExecutor.Event) :
    ¬Numbered (OnSpec r) ⟨⟨id, .host, slot⟩, wire a mark, input, ignore sum input children⟩ := by
  have unique {position : Usize} {g'} (at' : input.privateState.rest.state.generators.val[position.val]? = some g') : g' = g := by
    have := List.mem_of_getElem? at'; rw [alone] at this; simpa using this
  have unrecorded {s} (look : recordFor input.privateState.rest.state.roce_selective g.flow = some s) : False := by
    obtain ⟨back, found⟩ := bare
    unfold recordFor at look; rw [found] at look; simp at look
  rintro ⟨seq, number, row⟩
  rcases timeout_rows on row with row | row | row | row | row | row | row | row
  · obtain ⟨_, position, g', _, _, _, _, _, _, _, _, _, _, _, _, at', _, tcp, _⟩ := row
    cases unique at'; cases kind.symm.trans tcp
  · obtain ⟨_, _, _, _, _, new, _, _, _, _, _, _, ⟨_, _, _, _, _, _, deadline, _⟩, _, fires⟩ := row
    exact Alarm.timers_later (by rw [deadline]; simp) (fires.quiet number)
  · obtain ⟨_, g', _, at', _, roce, _, late⟩ := row
    cases unique at'; cases kind.symm.trans roce
    rw [due] at late; cases late
  · obtain ⟨_, g', _, _, _, _, _, _, at', _, look, _⟩ := row
    cases unique at'; exact unrecorded look
  · obtain ⟨_, g', _, _, at', _, _, look, _⟩ := row
    cases unique at'; exact unrecorded look
  · obtain ⟨_, g', _, _, _, at', hpcc, _⟩ := row
    cases unique at'; cases kind.symm.trans hpcc
  · obtain ⟨_, g', _, at', _, hpcc, _⟩ := row
    cases unique at'; cases kind.symm.trans hpcc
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
  | roceAck said => unfold Says at said; rw [kind] at said; split at said <;> cases said
  | hpccAck said => unfold HpccSays at said; rw [kind] at said; split at said <;> cases said
  | selectiveReply said => rename_i s _; rw [kind] at said; cases s <;> cases said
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
  | roceAck said => unfold Says at said; rw [kind] at said; split at said <;> cases said
  | hpccAck said => unfold HpccSays at said; rw [kind] at said; split at said <;> cases said
  | selectiveReply said => rename_i s _; rw [kind] at said; cases s <;> cases said
  | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | command is | refund is =>
    cases kind.symm.trans is

/-- **P2. The segment that a TCP timeout sends again joins the queue.** The host has only TCP senders, and the timer of one of them is due. -/
theorem tcp_retry_not_lost {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
    (on : a.kind = .RetransmissionTimeout) (tcp : ∀ g ∈ input.privateState.rest.state.generators.val, ∃ s, g.kind = .Tcp s)
    (mem : g ∈ input.privateState.rest.state.generators.val) (due : TcpProof.Host.fires a g = true)
    (even : input.serviceQueue.length = input.privateState.waiting.length) (lost : res.nextState.serviceQueue = input.serviceQueue) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have other {position : Usize} {g' : image.FlowGeneratorState} (at' : input.privateState.rest.state.generators.val[position.val]? = some g')
      {k} (is : g'.kind = k) (no : ∀ s, k ≠ .Tcp s) : False := by
    obtain ⟨s, tcp⟩ := tcp g' (List.mem_of_getElem? at')
    exact no s (is.symm.trans tcp)
  intro row
  rcases timeout_rows on row with row | row | row | row | row | row | row | row
  · obtain ⟨plan, _, _, _, _, _, _, _, _, _, _, _, p, _, _, _, _, _, _, _, _, _, _, fresh, _, _, _, does, follows⟩ := row
    have same := follows.queue.symm.trans lost
    cases does with
    | stale => cases fresh
    | @due _ _ _ _ _ _ _ _ _ o _ resends wakes =>
      have fits : TcpTimeout.spot o.packet a.key.time_ns input.privateState.waiting ≤ input.serviceQueue.length := even ▸ HostArm.spot_le ..
      have := congrArg List.length same
      simp only [List.length_insertIdx_of_le_length fits] at this
      omega
  · obtain ⟨_, _, _, _, _, _, _, at', _, is, _⟩ := row; exact other at' is (by simp)
  · obtain ⟨_, _, _, at', _, is, _⟩ := row; exact other at' is (by simp)
  · obtain ⟨_, _, _, _, _, _, _, _, at', is, _⟩ := row; exact other at' is (by simp)
  · obtain ⟨_, _, _, _, at', _, is, _⟩ := row; exact other at' is (by simp)
  · obtain ⟨_, _, _, _, _, at', is, _⟩ := row; exact other at' is (by simp)
  · obtain ⟨_, _, _, at', _, is, _⟩ := row; exact other at' is (by simp)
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

/-! ## A pacing timer that sends another packet -/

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

/-- **P3. A Go-back-N sender queues data of its own flow only.** With any other new packet among the waiting ones, `RoceTick` does not hold. -/
theorem tick_not_reheaded {input : RoleState Rows .host} {res : TransitionResult Rows .host} {e : Seen}
    (mem : e ∈ res.nextState.privateState.waiting) (new : e ∉ input.privateState.waiting)
    (other : ∀ g ∈ input.privateState.rest.state.generators.val, ∀ p : image.PacketDescriptor, ∀ header,
      e = some (some a.key.time_ns.val, p) → p.kind = .RoceData header → p.flow ≠ g.flow) :
    ¬RoceTick r.HPCC r.net a mark seq input res := by
  rintro ⟨flow, position, g, g', p, p', count, next, sourced, step, pfc, b, at', own, _, _, _, spec, _, rfl, follows⟩
  rw [follows.waiting] at mem
  rcases line_waiting mem with old | ⟨d, inside, rfl⟩
  · exact new old
  have data : step.data = some d := by
    cases is : step.data with
    | none => rw [is] at inside; cases inside
    | some x => rw [is] at inside; rw [List.mem_singleton.mp inside]
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl, _⟩ | ⟨_, _, paced, _, _, _, _, emits⟩⟩ := spec
  · rw [scalar.host.pair.PARKED] at data; cases data
  split at emits
  · rw [emits] at data; cases data
  · rw [emits] at data; cases data
    exact other g (List.mem_of_getElem? at') _ _ rfl rfl own.symm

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

/-- **P11. The rows of Go-back-N are for pairs without a record of selective recovery.** -/
theorem recorded_not_go_back_n {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (recorded : ∀ g ∈ input.privateState.rest.state.generators.val, recordFor input.privateState.rest.state.roce_selective g.flow ≠ none) :
    ¬RoceTimeout r.net a seq input res ∧ ¬RoceTick r.HPCC r.net a mark seq input res := by
  have bare {g} {position : Usize} (at' : input.privateState.rest.state.generators.val[position.val]? = some g)
      (bare : Bare input.privateState.rest.state.roce_selective g.flow) : False := by
    obtain ⟨back, found⟩ := bare
    refine recorded g (List.mem_of_getElem? at') ?_
    unfold recordFor; rw [found]; simp
  constructor
  · rintro ⟨_, _, _, _, _, _, _, at', _, _, none', _⟩; exact bare at' none'
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, at', _, _, none', _⟩; exact bare at' none'

/-! ## Service, pauses and credits -/

/-- **P7. A host with credits pays for each packet.** A step that serves a packet and keeps the credits of the link has no row. -/
theorem credits_not_kept {input : RoleState Rows .host} {res : TransitionResult Rows .host} {link : image.HostPfcState}
    {c : image.CreditEgressState} (on : a.kind = .TxReady) (off : r.HPCC = false) (port : input.privateState.rest.state.pfc = some link)
    (credits : link.extra = some (.Credit c)) (unit : c.unit_bytes.val ≠ 0) (sized : ∀ stamp p, some (stamp, p) ∈ input.privateState.waiting → p.size_bytes.val ≠ 0)
    (idle : input.committedService = []) (served : res.nextState.committedService ≠ [])
    (kept : res.nextState.privateState.rest.state.pfc = input.privateState.rest.state.pfc) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  rcases ready_rows on row with ⟨free, _⟩ | ⟨_, row⟩ | ⟨telemetry, _⟩ | ⟨_, dozes⟩
  · unfold Creditless at free
    simp [port, gate, credits] at free
  · obtain ⟨link', c0, c', stamp, packet, port', credits', first, _, paid, departs⟩ := row
    cases port.symm.trans port'
    cases credits.symm.trans credits'
    rw [departs.rest, port] at kept
    have same : c' = c := by simpa [credits] using congrArg (Option.map fun l : image.HostPfcState => l.extra) kept
    subst same
    have positive := sized stamp packet (List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans first))
    unfold CreditSpec.charge at paid
    split at paid
    · rename_i enough
      have free := congrArg CreditSpec.Balance.free (Option.some.inj paid)
      simp only [CreditProof.balance, CreditSpec.cost] at free enough
      have some' : c'.available_credits.val ≠ 0 := fun none' => by rw [none'] at enough; omega
      have least : ceilDiv packet.size_bytes.val c'.unit_bytes.val ≠ 0 := by
        unfold ceilDiv
        split
        · rename_i even
          intro none'
          have := Nat.div_add_mod packet.size_bytes.val c'.unit_bytes.val
          rw [even, show packet.size_bytes.val / c'.unit_bytes.val = 0 from none'] at this
          exact positive (by simpa using this.symm)
        · exact Nat.succ_ne_zero _
      omega
    · cases paid
  · rw [off] at telemetry; cases telemetry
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
  | roceAck said => unfold Says at said; rw [kind] at said; split at said <;> cases said
  | hpccAck said => unfold HpccSays at said; rw [kind] at said; split at said <;> cases said
  | selectiveReply said => rename_i s _; rw [kind] at said; cases s <;> cases said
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
    obtain ⟨_, _, link1, old, free, left, _, _, _, _, _, _, port', _, _, _, _, _, _, _, follows⟩ := row
    cases port.symm.trans port'
    refine lost { withBalance link { old with available_credits := free } with pause_parked := left } { old with available_credits := free } ?_ ?_
    · rw [follows.rest]
    · simp only [withBalance, telemetry]
  | delivered plain => rw [kind] at plain; exact plain
  | tally tallied => rw [kind] at tallied; simp_all [Tallied]
  | roceAck said => unfold Says at said; rw [kind] at said; split at said <;> cases said
  | hpccAck said => unfold HpccSays at said; rw [kind] at said; split at said <;> cases said
  | selectiveReply said => rename_i s _; rw [kind] at said; cases s <;> cases said
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | command is =>
    cases kind.symm.trans is

/-- The restarts keep the flow, the token and the size of each sender. -/
theorem Restarts.keeps {stop : U64} {sel} {ps : List Usize} {l m : List image.FlowGeneratorState} {ts} (all : Restarts stop sel a ps l m ts) :
    m.map fixedOf = l.map fixedOf := by
  induction all with
  | done => rfl
  | @more p _ l _ g _ g' _ at' one _ ih =>
    rw [ih, List.map_set, one.1]
    exact List.ext_getElem? fun i => by
      by_cases here : p.val = i
      · subst here
        rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at').1), List.getElem?_map, at']; rfl
      · rw [List.getElem?_set_ne here]

/-- **R3. A restart does not rename a sender.** If a pause frame, a resume frame or a credit return arrives and a sender of the host has
    another flow, timer token or size afterwards, the step has no row. -/
theorem restart_not_renamed {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor}
    (on : a.kind = .RemoteArrival) (brought : Brings r.values.content a packet)
    (kind : (∃ header, packet.kind = .Pfc header) ∨ ∃ header, packet.kind = .CreditReturn header)
    (other : res.nextState.privateState.rest.state.generators.val.map fixedOf ≠ input.privateState.rest.state.generators.val.map fixedOf) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have no {k : image.PacketKind} (is : packet.kind = k) (one : ∀ header, k ≠ .Pfc header) (two : ∀ header, k ≠ .CreditReturn header) : False := by
    rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩
    exacts [one h (is.symm.trans at'), two h (is.symm.trans at')]
  cases arrival_rows on brought row with
  | command _ row =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, follows⟩ := row
    exact other (by rw [follows.rest]; exact Restarts.keeps starts)
  | refund _ row =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, follows⟩ := row
    exact other (by rw [follows.rest]; exact Restarts.keeps starts)
  | delivered plain => rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩ <;> rw [at'] at plain <;> exact plain
  | tally tallied => rcases kind with ⟨h, at'⟩ | ⟨h, at'⟩ <;> rw [at'] at tallied <;> simp_all [Tallied]
  | roceAck said => unfold Says at said; split at said <;> first | exact no ‹_› (by simp) (by simp) | cases said
  | hpccAck said => unfold HpccSays at said; split at said <;> first | exact no ‹_› (by simp) (by simp) | cases said
  | selectiveReply said => rename_i s _; cases s <;> exact no said (by simp [SelectiveSaid.kind]) (by simp [SelectiveSaid.kind])
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is =>
    exact no is (by simp) (by simp)

/-- **R4. An acknowledgment does not rename a sender with selective recovery.** The host has one sender, a pair with a selective record. If
    an ACK or a NACK arrives and the sender has another flow, timer token or size afterwards, the step has no row. The run has no stages. -/
theorem reply_not_renamed {input : RoleState Rows .host} {res : TransitionResult Rows .host} {packet : image.PacketDescriptor} {said : SelectiveSaid}
    {g g' : image.FlowGeneratorState} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (brought : Brings r.values.content a packet)
    (kind : packet.kind = said.kind) (alone : input.privateState.rest.state.generators.val = [g])
    (recovers : input.privateState.rest.state.roce_selective.isSome = true)
    (after : res.nextState.privateState.rest.state.generators.val = [g']) (other : fixedOf g' ≠ fixedOf g) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  have one {l : Slice image.FlowGeneratorState} {position : Usize} {g1 g2 : image.FlowGeneratorState} (is : l.val = [g])
      (at' : l.val[position.val]? = some g1) (new : (l.set position g2).val = [g']) : g1 = g ∧ g2 = g' := by
    rw [Slice.set_val_eq, is] at new
    rw [is] at at'
    match h : position.val, at', new with
    | 0, at', new => simp_all
    | n + 1, at', new => simp at at'
  cases arrival_rows on brought row with
  | selectiveReply _ row =>
    rcases row with row | row
    · obtain ⟨-, _, _, _, position, g1, _, _, _, _, out, _, _, _, at', _, _, _, _, ⟨same, _⟩, _, _, rfl, follows⟩ := row
      obtain ⟨one', two⟩ := one alone at' ((congrArg (fun k => k.state.generators.val) follows.rest).symm.trans after)
      exact other (one' ▸ two ▸ same)
    · exact row.1 flat
  | delivered plain => rw [kind] at plain; cases said <;> exact plain
  | tally tallied => rw [kind, recovers] at tallied; cases said <;> cases tallied
  | roceAck said' => unfold Says at said'; rw [kind] at said'; split at said' <;> cases said <;> cases said'
  | hpccAck said' => unfold HpccSays at said'; rw [kind] at said'; split at said' <;> cases said <;> cases said'
  | tcpSegment is | stagedSegment is | tcpAck is | stagedAck is | dcqcnData is | dcqcnCnp is | roceData is | hpccData is | notice is | command is | refund is =>
    cases said <;> cases kind.symm.trans is

end DispatchProof.OnSpec
