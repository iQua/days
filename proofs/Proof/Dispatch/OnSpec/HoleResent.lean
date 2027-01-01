import Proof.Dispatch.OnSpec.SwiftRun
import Proof.Dispatch.OnSpec.WrongSteps

/-! # Recovery below the recovery point

Ordinary TCP resends the first missing segment on a partial acknowledgment (RFC 6582 section 3.2, step 3).
With SACK the sender may already have resent that segment. Its scoreboard determines the batch for this
acknowledgment (RFC 6675 section 5). `HoleResent` checks the host queue in both cases. A sender with BBR waits until its pacing rate
allows the packet, so `HoleResent` leaves it out. The step of its specification says what it does (`BbrAcked`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm HostArm Assembly
open TcpSpec TcpHost

/-- The packet `p` is a TCP segment of `flow` that is sent again at `now`, from byte `k`. -/
def SentAgain (flow : event.FlowId) (now : U64) (k : Nat) (p : image.PacketDescriptor) : Prop :=
  ∃ h, p.kind = .TcpData h ∧ p.flow = flow ∧ h.sequence.val = k ∧ h.sent_time_ns = now ∧ h.retransmission = true

/-- At a SACK sender the scoreboard determines which holes are due. The whole batch selected by
    the specification joins the queue in order, with its sequence numbers, sizes and retry bits. -/
def SackRecovery (input : RoleState Rows .host) (a : Raw) (packet : image.PacketDescriptor)
    (h : image.TcpAckHeader) (s : image.TcpGenerator) (waiting : List Seen) : Prop :=
  ∃ boards board, ∃ (nodes : U64) (ps : List image.PacketDescriptor),
    scores input.privateState.rest.state.tcp_receivers = some boards ∧
    (∃ before after, boards.senders.entries = before ++ (packet.flow, board) :: after ∧ ∀ row ∈ before, row.1 ≠ packet.flow) ∧
    SackProof.Rep s board (Sack.deadline s) ∧
    let src : scalar.tcp.Source := ⟨a.target, nodes, packet.flow, a.key.time_ns⟩
    let ack := SackProof.ackOf ⟨h.acknowledgment, h.echoed_sent_time_ns, packet.ecn_marked, Sack.emptyBlocks⟩
    let ss := ((SackProof.senderOf s board (Sack.deadline s)).onAck ack a.key.time_ns.val).2
    waiting = (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) ps).2 ∧
    ps.length = ss.length ∧
    ∀ i seg, ss[i]? = some seg → ∃ p, ps[i]? = some p ∧
      Sack.Carries src (a.target.val + nodes.val * (input.privateState.rest.state.next_payload_seq.val + i)) seg p ∧
      some (some a.key.time_ns.val, p) ∈ waiting

/-- **A partial acknowledgment below the recovery point triggers the sender's recovery rule.**
    Ordinary TCP resends the first missing byte. With SACK this byte may already have been
    retransmitted. The host queues the batch chosen by the scoreboard in this case. The sender is none with BBR. -/
def HoleResent (content : Nat → Nat → Option Content) (f : Frame Rows) : Prop :=
  ∀ {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {g : image.FlowGeneratorState} {s : image.TcpGenerator},
    f = ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ → a.kind = .RemoteArrival → Brings content a packet → packet.kind = .TcpAck header →
    g ∈ input.privateState.rest.state.generators.val → g.flow = packet.flow → g.kind = .Tcp s →
    ∀ (_new : s.highest_ack.val < header.acknowledgment.val)
      (_below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover)
      (_free : ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) packet.flow),
    (∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧
      some (some a.key.time_ns.val, p) ∈ res.nextState.privateState.waiting) ∨
    SackRecovery input a packet header s res.nextState.privateState.waiting

/-- **Without a scoreboard the next hole is always resent** on a partial acknowledgment. -/
theorem HoleResent.plain {content : Nat → Nat → Option Content} {f : Frame Rows} (holds : HoleResent content f)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    (eq : f = ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) (on : a.kind = .RemoteArrival)
    (came : Brings content a packet) (kind : packet.kind = .TcpAck header)
    (mem : g ∈ input.privateState.rest.state.generators.val) (flow : g.flow = packet.flow) (tcp : g.kind = .Tcp s)
    (new : s.highest_ack.val < header.acknowledgment.val) (below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover)
    (off : sacked input.privateState.rest.state.tcp_receivers packet.flow true = false)
    (free : ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) packet.flow) :
    ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧
      some (some a.key.time_ns.val, p) ∈ res.nextState.privateState.waiting := by
  rcases holds eq on came kind mem flow tcp new below free with asked | ⟨_, _, _, _, table, ⟨_, _, entry, _⟩, _⟩
  · exact asked
  · exact absurd (sacked_sender.mpr ⟨_, _, table, by rw [entry]; exact List.mem_append_right _ List.mem_cons_self⟩)
      (by rw [off]; decide)

/-- All packets of a line are in it, with what the queue shows of them. -/
theorem line_shows {time : U64} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen} {v : Seen},
    v ∈ l.2 ∨ (∃ p ∈ ps, v = some (some time.val, { p with ecn_marked := false })) → v ∈ (line time l ps).2
  | [], l, v, h => by simpa [line] using h
  | p :: ps, l, v, h => by
    refine line_shows (ps := ps) (l := enter time l p) ?_
    have there : ∀ {w}, w ∈ (enter time l p).2 ↔ w = some (some time.val, { p with ecn_marked := false }) ∨ w ∈ l.2 :=
      fun {_} => List.mem_insertIdx (spot_le p time l.2)
    rcases h with old | ⟨q, mem, rfl⟩
    · exact .inl (there.mpr (.inr old))
    · rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (there.mpr (.inl rfl))
      · exact .inr ⟨q, later, rfl⟩

/-- **The segment that a sender asks for is the first of its batch.** -/
theorem batch_sends {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c m k n : U64} {fill : Bool} {ps : TcpProof.Host.Packets}
    (b : TcpProof.Host.BatchResult x s cursor count (some (k, n)) fill t c m ps) :
    ∃ p ∈ ps.val, SentAgain x.flow x.now k.val p ∧ p.ecn_marked = false := by
  have data := b.data
  simp only [TcpProof.Host.batch, TcpProof.Host.retryOf, Option.map_some, TcpHost.burst] at data
  obtain ⟨p, rest, ⟨carried, unmarked⟩, _, eq⟩ := List.forall₂_cons_right_iff.mp data
  refine ⟨p, by rw [eq]; exact List.mem_cons_self, ?_, unmarked⟩
  unfold TcpProof.Host.carries at carried
  split at carried
  case h_2 => cases carried
  case h_1 h kind =>
    simp only [TcpProof.Host.data, Option.some.injEq, Data.mk.injEq] at carried
    obtain ⟨_, flow, _, start, sent, again⟩ := carried
    exact ⟨h, kind, UScalar.eq_of_val_eq flow, start, UScalar.eq_of_val_eq sent, again⟩

variable {input : RoleState Rows .host} {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {note : scalar.tcp.Feedback}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw} {content : Nat → Nat → Option Content}
  {net : image.SimulationImage} {slot : Nat}

/-- **The hole below the recovery point is sent again** by a step that is the one of the specification (`AckSpec`). -/
theorem hole_queued (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (row : AckSpec (Brings content) input a packet header note plan timer) {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    (mem : g ∈ input.privateState.rest.state.generators.val) (flow : g.flow = packet.flow) (kind : g.kind = .Tcp s)
    (new : s.highest_ack.val < header.acknowledgment.val) (below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover) :
    lastAck note header = none ∧
    ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧ some (some a.key.time_ns.val, p) ∈ plan.waiting := by
  obtain ⟨-, -, route, position, g₀, g', s₀, t, act, n, l, -, at', flow', heeded, -, -, does⟩ := row
  -- The sender of the row is the only one of the flow.
  obtain ⟨j, there⟩ := List.getElem?_of_mem mem
  obtain rfl := now.single one there at' (flow.trans flow'.symm)
  obtain rfl := Option.some.inj (there.symm.trans at')
  obtain rfl : s = s₀ := by have := kind.symm.trans heeded.kind; injection this
  have valid := (((TcpCounts.counted_tcp kind).mp (now.occurs.counted g mem)).1).valid
  have asks : act.retry.map UScalar.val = some header.acknowledgment.val :=
    heeded.step.retry.trans (TcpProof.Host.hole_asked (h := HostArm.heard route.dctcp packet header) valid new below)
  obtain ⟨k, retry, number⟩ := Option.map_eq_some_iff.mp asks
  -- The acknowledgment does not end the flow.
  have open' : lastAck note header = none := by
    have ends : note.stage_completed = false := by
      have input' := heeded.step.row
      have sent := below.trans_le (valid.control.2.2.trans valid.sent)
      have total := heeded.step.frame.total
      obtain ⟨_, _, _, _, advance⟩ := TcpProof.Host.onAck_new (h := HostArm.heard route.dctcp packet header) (now := a.key.time_ns) new (below.le.trans valid.control.2.2)
      rw [advance, show (HostArm.heard route.dctcp packet header).acknowledgment = header.acknowledgment from rfl] at input'
      obtain ⟨w, eq, is⟩ := Option.map_eq_some_iff.mp input'
      rw [heeded.told]
      simp only [TcpProof.Host.report, eq, Bool.true_and]
      cases w <;> simp only [TcpProof.Host.input, reduceCtorEq, Input.progress.injEq] at is <;>
        · simp only [TcpProof.Host.through, Option.any_some, decide_eq_false_iff_not, ge_iff_le, UScalar.le_equiv, total]
          omega
    unfold lastAck
    rw [ends]; rfl
  refine ⟨open', ?_⟩
  have some' : act.input.isSome := by
    have input' := heeded.step.row
    cases eq : act.input with
    | some _ => rfl
    | none =>
      rw [eq] at input'
      have asks := heeded.step.retry
      rw [← input', retry] at asks
      cases asks
  have request : note.request = some ⟨act.retry, act.fill && !TcpProof.Admit.scheduled g.next_emission.status, TcpProof.Admit.scheduled g.next_emission.status⟩ := by
    rw [heeded.told]
    simp [TcpProof.Host.report, TcpProof.Host.request, some', retry]
  rcases does with ⟨quiet, _⟩ | ⟨r, choice, nodes, emitted, next, sourced, u, tm, ps, sent, ready, asked, picks, _, batch, _, _, _, _, rfl⟩
  · cases quiet.symm.trans request
  obtain rfl := Option.some.inj (asked.symm.trans request)
  rw [retry] at picks
  obtain ⟨⟨k', n'⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp picks
  obtain ⟨p, inside, again, unmarked⟩ := batch_sends batch
  refine ⟨p, number ▸ again, line_shows (.inr ⟨p, inside, ?_⟩)⟩
  rw [← unmarked]

private theorem onAck_edge {s : SackSpec.Sender} (sound : s.Sound) (ack : SackSpec.Ack) (now : Nat) :
    (s.onAck ack now).1.una = max s.una (min ack.edge s.nxt) := by
  rw [SackSpec.Sender.onAck_eq sound]
  simp only [SackSpec.Sender.setTimer, SackSpec.Sender.answer_una, (SackSpec.Sender.noted_sound sound ack now).2.1]

/-- **A partial ACK at a SACK sender queues exactly the segments selected by the scoreboard.**
    It cannot complete a stage, since the new cumulative edge is below the end of the flow. -/
theorem sack_queued {carried : Carried} {mark : Bool} {seq : Nat} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (row : SackAcked net content carried a mark seq input res)
    (brought : Brings content a packet) (kind : packet.kind = .TcpAck header) {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    (mem : g ∈ input.privateState.rest.state.generators.val) (flow : g.flow = packet.flow) (tcp : g.kind = .Tcp s)
    (new : s.highest_ack.val < header.acknowledgment.val) (below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover) :
    SackRecovery input a packet header s res.nextState.privateState.waiting := by
  obtain ⟨p, step, first, timer, hears, result⟩ := row
  obtain ⟨position, nodes, rows, next, o, kept, ready, came, _, _, _, pre, written, _, rfl, _⟩ := hears
  obtain rfl := brought.once came
  have at' : input.privateState.rest.state.generators.val[position.val]? = some rows.gen := pre.position
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  obtain rfl := now.single one there at' (flow.trans pre.flow.symm)
  obtain rfl := Option.some.inj (there.symm.trans at')
  obtain rfl : s = rows.tcp := by have := tcp.symm.trans pre.kind; injection this
  have valid := ((TcpCounts.counted_tcp tcp).mp (now.occurs.counted _ mem)).1.valid
  obtain ⟨h, ack, decoded, did, _, _, completed⟩ := written.rule
  rcases decoded with ⟨tag, _, rfl⟩ | ⟨_, _, tag, _⟩
  · have same : h = header := by have := tag.symm.trans kind; injection this
    subst h
    have edge := onAck_edge pre.valid.sound (SackProof.ackOf
      ⟨header.acknowledgment, header.echoed_sent_time_ns, packet.ecn_marked, Sack.emptyBlocks⟩) a.key.time_ns.val
    rw [did] at edge
    change o.tcp.highest_ack.val = max rows.tcp.highest_ack.val (min header.acknowledgment.val rows.tcp.next_sequence.val) at edge
    have ongoing : o.tcp.highest_ack ≠ o.tcp.total_bytes := by
      rw [written.total]
      intro eq
      have high := congrArg UScalar.val eq
      have sent := below.trans_le valid.control.2.2
      have total := valid.sent
      omega
    have open' : step.completed = none := by rw [completed]; simp [Sack.completion, ongoing]
    rcases result with ⟨_, follows⟩ | ⟨ended, _⟩
    · have table : scores input.privateState.rest.state.tcp_receivers = some ⟨rows.table.senders, rows.table.bbr⟩ := by
        have mode := pre.mode
        rw [← show scores (withReply input.privateState.rest.state packet.id (carried a.payload.val a.target.val).2).tcp_receivers =
            scores input.privateState.rest.state.tcp_receivers by
              unfold withReply; cases input.privateState.rest.state.tcp_receivers <;> rfl, mode]
        rfl
      refine ⟨_, rows.board, nodes, step.plan.packets.val, table, ⟨_, _, pre.entries, pre.first⟩, pre.valid, ?_⟩
      dsimp only
      rw [did]
      refine ⟨follows.waiting, written.length, ?_⟩
      intro i seg present
      obtain ⟨p, at', data⟩ := written.packet i seg present
      refine ⟨p, at', data, ?_⟩
      rw [follows.waiting]
      exact line_shows (.inr ⟨p, List.mem_of_getElem? at', by rw [← data.2.2.1]⟩)
    · exact absurd open' ended
  · cases kind.symm.trans tag

/-- **A step of the specification follows the recovery rule of its sender.** `one` comes from the validator, and `now` from the run (`occurs_in`). -/
theorem row_resends {HeapT M A Y : Type} {r : Setting HeapT M A Y} {seq : U64} {f : Frame Rows} (row : OnSpec r seq f)
    (one : OneSender r.net) (now : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      f = ⟨⟨id, .host, slot⟩, e, input, res⟩ → OccursAt r.net slot input.privateState.rest) :
    HoleResent r.values.content f := by
  rintro id slot a mark input res packet header g s rfl on brought kind mem flow tcp new below free
  have now := now rfl
  have ends {packet' header' note plan timer} (spec : AckSpec (Brings r.values.content) input a packet' header' note plan timer) :
      lastAck note header' = none ∧
      ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧ some (some a.key.time_ns.val, p) ∈ plan.waiting := by
    obtain rfl := brought.once spec.1
    obtain rfl : header = header' := by have := kind.symm.trans spec.2.1; injection this
    exact hole_queued now one spec mem flow tcp new below
  cases arrival_rows on brought row with
  | tcpAck _ row =>
    obtain ⟨_, _, _, _, _, _, spec, follows⟩ := row
    obtain ⟨_, p, again, there⟩ := ends spec
    exact .inl ⟨p, again, follows.waiting ▸ there⟩
  | sackAck _ row => exact .inr (sack_queued now one row brought kind mem flow tcp new below)
  | bbrAck _ row =>
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, came, _, _, on, _⟩, _⟩ := row
    obtain rfl := brought.once came
    exact absurd on free
  | stagedAck _ row =>
    obtain ⟨_, _, _, _, _, _, _, _, last, spec, _⟩ := row
    exact absurd (ends spec).1 last
  | reply told _ => rw [kind] at told; exact told.elim
  | tally told _ => rw [kind] at told; simp [HostArm.Tallied] at told
  | delivered told _ => rw [kind] at told; exact told.elim
  | _ is => cases kind.symm.trans is

/-- The same for a run with Swift. The rows of Swift take no TCP acknowledgment. -/
theorem swift_row_resends {HeapT M A Y : Type} {r : Setting HeapT M A Y} {seq : U64} {f : Frame Rows} (row : SwiftOnSpec r seq f)
    (one : OneSender r.net) (now : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      f = ⟨⟨id, .host, slot⟩, e, input, res⟩ → OccursAt r.net slot input.privateState.rest) :
    HoleResent r.values.content f := by
  cases row with
  | common _ row => exact row_resends row one now
  | falcon event _ =>
    rintro id slot a mark input res packet header g s eq remote brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    rcases event with ⟨_, q, came, tagged⟩ | ⟨on, _⟩ | ⟨on, _⟩
    · obtain rfl := brought.once came
      rw [kind] at tagged
      cases tagged
    · cases remote.symm.trans on
    · cases remote.symm.trans on
  | switch => rintro id slot a mark input res packet header g s eq; cases eq
  | segment _ row =>
    rintro id slot a mark input res packet header g s eq - brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, told, _⟩ := row
    obtain rfl := brought.once came
    cases kind.symm.trans told
  | reply _ row =>
    rintro id slot a mark input res packet header g s eq - brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, came, _, _, does, _⟩, _⟩ := row
    obtain rfl := brought.once came
    have told := does.replying
    rw [kind] at told
    exact told.elim
  | turns on _ | sends on _ | rests on _ | drained on _ _ | tcpTimeout on _ _ | unwaited on _ _ _ =>
    rintro id slot a mark input res packet header g s eq arrives
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases on.symm.trans arrives

/-- The state of a host before one of its steps is a state of the run. -/
theorem occurs_in {HeapT M A Y : Type} {r : Setting HeapT M A Y} {c : Containers HeapT M A} {d : Driver A Rust Y} {q last : Queue HeapT M}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} {B}
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) {f : Frame Rows} (mem : f ∈ frames)
    {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (eq : f = ⟨⟨id, .host, slot⟩, e, input, res⟩) : OccursAt r.net slot input.privateState.rest := by
  obtain ⟨member, _⟩ := run.loop.called f mem
  obtain ⟨_, _, sync, _, same⟩ := run.shown f mem
  subst eq
  simp only at member same
  rw [same]
  exact occurs sync member

end DispatchProof.OnSpec
