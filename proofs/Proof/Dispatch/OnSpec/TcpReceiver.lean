import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.Untold
import Proof.Dispatch.TcpArrival
import Proof.Tcp.Admit
import Proof.Dispatch.Frames
import Proof.Dispatch.StartArms

/-! # The receivers of TCP in a whole run

The validator checks that a TCP receiver holds ranges of the bytes of its flow. Only an arriving segment writes a
receiver, and the specification keeps the ranges (`host_hears`, `listens`). So each segment of the run is a step of the
receiver of the specification (`tcp_data`), with or without stages. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **Each receiver without SACK holds ranges of the bytes of its flow**, in the form of the specification, and each receiver with SACK
    holds a state of the specification of SACK (`Ranged`). -/
structure Listens (net : image.SimulationImage) (receivers : image.TcpReceivers) : Prop where
  plain : ∀ r ∈ (tcpRows receivers).val, sacked receivers r.flow false = false → ∃ n, Transfer net r.flow n ∧
    TcpStream.ReceiverAdmitted n r.next_expected_sequence.val (TcpProof.heldOf r.out_of_order)
  ranged : Ranged net receivers

/-- Only the rows and the map of the receivers count. -/
theorem Listens.congr {net : image.SimulationImage} {t t' : image.TcpReceivers} (same : receiverSide t' = receiverSide t) (old : Listens net t) :
    Listens net t' := by
  cases t with
  | Plain rows => cases t' with
    | Plain rows' => obtain rfl := image.TcpReceivers.Plain.inj same; exact old
    | WithSack => cases same
  | WithSack rows => cases t' with
    | Plain => cases same
    | WithSack rows' =>
      have same := image.TcpReceivers.WithSack.inj same
      simp only [image.SackHost.mk.injEq, true_and, and_true] at same
      obtain ⟨rows_eq, receivers_eq⟩ := same
      refine ⟨fun r mem off => old.plain r (by change r ∈ rows.rows.val; rw [← rows_eq]; exact mem)
        ((sacked_alike (by rw [receivers_eq]) _).symm.trans off), fun q is => ?_⟩
      cases is
      rw [rows_eq, receivers_eq]
      exact old.ranged _ rfl

/-- The receivers of a host. A switch has none. -/
def Listeners (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, st => Listens net st.privateState.rest.state.tcp_receivers
  | ⟨_, .switch, _⟩, _ => True

/-- **What a receiver does with a segment, and what it answers.** `r` is its row before the segment, `r'` the row after it, and `table'` the
    table after it. `advance` counts the bytes that extend its prefix, and `answer` and `blocks` are the acknowledgment.

    * Without SACK, `Reception` merges the segment, and the answer is the cumulative acknowledgment, with its CE echo under DCTCP.
    * With SACK, the receiver takes the segment as `SackSpec.Receiver.receive` says, and the answer is `SackSpec.Receiver.reply`. -/
inductive Takes (dctcp : Bool) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (id : event.PayloadId) (n : Nat)
    (table : image.TcpReceivers) (position : Usize) (r r' : image.TcpReceiverState) :
    image.TcpReceivers → Nat → image.PacketDescriptor → Option image.SackReply → Prop
  | plain {advance : Nat} (off : sacked table packet.flow false = false)
      (reception : TcpProof.Host.Reception r r' header.sequence.val packet.size_bytes.val n advance)
      (reply : let answer := acknowledgment dctcp packet header.sent_time_ns r' id
        let spec := TcpSpec.Dctcp.reply id.val r.ack_size_bytes.val r'.next_expected_sequence.val (TcpProof.Host.data packet header) packet.ecn_marked
        TcpProof.Host.replyOf answer = some spec.1 ∧ answer.ecn_marked = (dctcp && spec.2)) :
      Takes dctcp packet header id n table position r r' (rerowed ((tcpRows table).set position r') table) advance
        (acknowledgment dctcp packet header.sent_time_ns r' id) none
  | sack {table' : image.TcpReceivers} {s : SackSpec.Receiver} {answer : image.PacketDescriptor} {blocks : Option image.SackReply}
      (on : sacked table packet.flow false = true)
      (merged : Merged table table' position r r' packet.flow header.sequence.val (header.sequence.val + packet.size_bytes.val) n s)
      (reply : ackOf answer blocks = some ((s.receive header.sequence.val (header.sequence.val + packet.size_bytes.val)).reply
        r.ack_size_bytes.val header.sent_time_ns.val (dctcp && packet.ecn_marked)))
      (label : answer.id = id ∧ answer.flow = packet.flow) :
      Takes dctcp packet header id n table position r r' table'
        ((s.receive header.sequence.val (header.sequence.val + packet.size_bytes.val)).frontier - s.frontier) answer blocks

/-- **The whole step of a segment at a receiver**: the table is `table'` afterwards, the three counters are `total`, `next` and `sourced`,
    and `answer` joins the queue with its `blocks`. An idle transmitter wakes up. Nothing else changes. -/
def replied (input : RoleState Rows .host) (a : Raw) (table' : image.TcpReceivers) (answer : image.PacketDescriptor)
    (blocks : Option image.SackReply) (echoes : Bool) (total next sourced : U64) : Plan HostArm.Kept :=
  settles input a { input.privateState.rest.state with
      tcp_receivers := table', received_packets := total, sourced_packets := sourced, next_payload_seq := next }
    (input.privateState.wake || input.committedService.isEmpty) (some (answer, input.committedService.isEmpty && !input.privateState.wake)) echoes
    (ends := some .Delivered) (blocks := blocks)

/-- **A segment at a TCP receiver.** The receiver takes the segment and answers it (`Takes`). The answer joins the queue at once
    (`replied`), and no sender changes. `index` is the look-up table of the stages, which is not a part of the protocol: in each state of a
    run it agrees with the stages of the host (`Still.indexed`). -/
def TcpSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (flow : image.FlowDescriptor) (position : Usize)
    (r r' : image.TcpReceiverState) (id : event.PayloadId) (n advance : Nat) (table' : image.TcpReceivers) (answer : image.PacketDescriptor)
    (blocks : Option image.SackReply) (total next sourced : U64) (index : Option stage_index.HostStageSlot),
    let first := replied input a table' answer blocks flow.dctcp total next sourced
    Brings content a packet ∧ packet.kind = .TcpData header ∧ scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    (tcpRows st.tcp_receivers).val[position.val]? = some r ∧ r.flow = packet.flow ∧ Transfer net packet.flow n ∧
    Takes flow.dctcp packet header id n st.tcp_receivers position r r' table' advance answer blocks ∧
    id.val = a.target.val + net.nodes.val.length * st.next_payload_seq.val ∧
    total.val = st.received_packets.val + 1 ∧ next.val = st.next_payload_seq.val + 1 ∧ sourced.val = st.sourced_packets.val + 1 ∧
    Follows input a mark seq { first with rest := { first.rest with index := index } } res

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {slot : Nat} {input : RoleState Rows .host}

/-- The index gives the receiver of the flow of the packet. -/
theorem receiver_is (now : OccursAt net slot input.privateState.rest) {flow : event.FlowId} {i : stage_index.HostStageSlot} {position : Usize}
    {r : image.TcpReceiverState} (first : stage_index.HostStageIndex.first_receiver i.index flow = ok (some position, i.index))
    (index : input.privateState.rest.index = some i)
    (here : (tcpRows input.privateState.rest.state.tcp_receivers).val[position.val]? = some r) : r.flow = flow := by
  obtain ⟨x, s, still, host, state, at', _⟩ := now
  exact receiver_named still host (at'.symm.trans index) first (by
    rw [state] at here; exact (congrArg (fun rows : Slice image.TcpReceiverState => rows.val[position.val]?) (tcpRows_withoutOptions s.tcp_receivers)).symm.trans here)

/-- A segment that arrives ends inside its flow. -/
theorem segment_inside (told : Told net content a) {packet : image.PacketDescriptor} {header : image.TcpDataHeader} (kind : packet.kind = .TcpData header)
    (brought : Brings content a packet) : ∀ n, Transfer net packet.flow n → header.sequence.val + packet.size_bytes.val ≤ n := by
  rintro n ⟨s, inS, g, inG, flow, t, tcp, rfl⟩
  have edge : ((factsOf packet).original net).edge = some (header.sequence.val + packet.size_bytes.val) := by
    rw [Facts.intact (by change kindOf packet.kind ≠ _; rw [kind]; exact nofun)]
    change edgeOf packet = _; unfold edgeOf; rw [kind]
  have ends : Edged net ((factsOf packet).original net).flow (header.sequence.val + packet.size_bytes.val) :=
    (told packet brought).elim (fun given => given.2 _ edge) (fun fits => fits.1 _ edge)
  exact (ends s inS g inG (flow.trans (Facts.original_flow net (factsOf packet)).symm)).2 t tcp

/-- **Each segment at a TCP receiver is a step of its specification**, with or without SACK. -/
theorem Listens.takes (now : OccursAt net slot input.privateState.rest) (told : Told net content a)
    (all : Listens net input.privateState.rest.state.tcp_receivers) {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    {i : stage_index.HostStageSlot} {advance : U64} {first : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (does : Acknowledges (Brings content) input a packet header i advance first timer) :
    ∃ (flow : image.FlowDescriptor) (position : Usize) (r r' : image.TcpReceiverState) (id : event.PayloadId) (n : Nat)
      (table' : image.TcpReceivers) (answer : image.PacketDescriptor) (blocks : Option image.SackReply) (total next sourced : U64),
      Brings content a packet ∧ packet.kind = .TcpData header ∧ scalar.image_flow net packet.flow = ok (.Ok flow) ∧
      (tcpRows input.privateState.rest.state.tcp_receivers).val[position.val]? = some r ∧ r.flow = packet.flow ∧ Transfer net packet.flow n ∧
      Takes flow.dctcp packet header id n input.privateState.rest.state.tcp_receivers position r r' table' advance.val answer blocks ∧
      id.val = a.target.val + net.nodes.val.length * input.privateState.rest.state.next_payload_seq.val ∧
      total.val = input.privateState.rest.state.received_packets.val + 1 ∧ next.val = input.privateState.rest.state.next_payload_seq.val + 1 ∧
      sourced.val = input.privateState.rest.state.sourced_packets.val + 1 ∧
      first = replied input a table' answer blocks flow.dctcp total next sourced ∧ timer = none := by
  have image' := now.occurs.image
  cases on : sacked input.privateState.rest.state.tcp_receivers packet.flow false with
  | false =>
    obtain ⟨flow, brought, kind, route, position, r, r', id, n, ⟨named, transfer⟩, at', _, reception, label, _, reply, marked, _, none', total, next, sourced,
      counts, news, sources, rfl⟩ := does.refines on (bytes := fun r n => r.flow = packet.flow ∧ Transfer net packet.flow n)
        fun {position r} brought kind index first here => by
          have named := receiver_is now first index here
          obtain ⟨n, transfer, admitted⟩ := all.plain r (List.mem_of_getElem? here) (by rw [named]; exact on)
          rw [named] at transfer
          exact ⟨n, ⟨named, transfer⟩, segment_inside told kind brought n transfer, admitted⟩
    rw [image'] at route label
    exact ⟨flow, position, r, r', id, n, _, _, _, total, next, sourced, brought, kind, route, at', named, transfer, .plain on reception ⟨reply, marked⟩,
      label, counts, news, sources, rfl, none'⟩
  | true =>
    cases does with
    | @takes flow _ position r r' _ nodes count total cursor id table found reply blocks brought kind route index first receiver
        receives many minted counts attached =>
    have named := receiver_is now first index receiver
    obtain ⟨n, s, b, transfer, merged, moved, rfl, told', count'⟩ :=
      receives.merged named receiver all.ranged (fun n transfer => segment_inside told kind brought n transfer) on
    obtain ⟨_, _, _, _, _, _, _, _, after, kept, _⟩ := _root_.id merged
    obtain ⟨answer, id', flow'⟩ := attached.replies after.edge told' count'
    have label := EventProof.from_node_sequence_refines a.target nodes input.privateState.rest.state.next_payload_seq
    dsimp only at label
    have value : id.val = a.target.val + net.nodes.val.length * input.privateState.rest.state.next_payload_seq.val := by
      split at label
      · obtain ⟨p, made, value⟩ := label
        have := same (made.symm.trans minted)
        rw [← Option.some.inj this, value, many, image']
      · exact absurd (same (label.symm.trans minted)) (by simp)
    rw [image'] at route
    refine ⟨flow, position, r, r', id, n, table, reply, blocks, count, cursor, total, brought, kind, route, receiver, named, transfer, ?_, value,
      counts.1, counts.2.2, counts.2.1, rfl, rfl⟩
    rw [moved]
    exact .sack on merged (by rw [answer, show r'.ack_size_bytes = r.ack_size_bytes by rw [kept]]) ⟨id', flow'⟩

/-- **The step keeps the receivers of the host.** -/
theorem Takes.listens {dctcp : Bool} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {id : event.PayloadId} {n advance : Nat}
    {table table' : image.TcpReceivers} {position : Usize} {r r' : image.TcpReceiverState} {answer : image.PacketDescriptor}
    {blocks : Option image.SackReply} (takes : Takes dctcp packet header id n table position r r' table' advance answer blocks)
    (named : r.flow = packet.flow) (at' : (tcpRows table).val[position.val]? = some r) (transfer : Transfer net packet.flow n) (old : Listens net table) :
    Listens net table' := by
  cases takes with
  | plain off reception _ =>
    refine ⟨fun r1 mem alone => ?_, old.ranged.rerowed named reception.1 at' off⟩
    have rows : (tcpRows (rerowed ((tcpRows table).set position r') table)).val = (tcpRows table).val.set position.val r' := by
      cases table <;> simp [rerowed, tcpRows]
    have alone : sacked table r1.flow false = false := by cases table <;> exact alone
    rw [rows] at mem
    rcases List.mem_or_eq_of_mem_set mem with was | rfl
    · exact old.plain r1 was alone
    · exact ⟨n, by rw [reception.1, named]; exact transfer, reception.2.2.2.1⟩
  | sack on merged _ _ =>
    refine ⟨fun r1 mem alone => ?_, merged.ranged named at' transfer old.ranged⟩
    rw [merged.sacked] at alone
    obtain ⟨rows, _, _, _, _, rfl, _, _, _, kept, rfl⟩ := merged
    have mem : r1 ∈ (rows.rows.set position r').val := mem
    rw [Slice.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with was | rfl
    · exact old.plain r1 was alone
    · rw [kept] at alone
      rw [show ({ r with next_expected_sequence := r1.next_expected_sequence } : image.TcpReceiverState).flow = packet.flow from named, on] at alone
      cases alone

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Only a segment writes a TCP receiver.** -/
theorem host_hears {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    receiverSide res.nextState.privateState.rest.state.tcp_receivers = receiverSide input.privateState.rest.state.tcp_receivers ∨
      a.kind = .RemoteArrival ∧ ∃ packet header i advance first timer, Acknowledges (Brings r.values.content) input a packet header i advance first timer ∧
        receiverSide res.nextState.privateState.rest.state.tcp_receivers = receiverSide first.rest.state.tcp_receivers := by
  rcases host_untold call with same' | ⟨remote, kind, plan, timer, rfl | rfl | rfl, does, eq⟩
  · exact .inl same'.1
  · obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    exact .inr ⟨remote, _, _, _, _, _, _, takes, by rw [eq]; exact receiverSide_rescored ..⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact .inl (by rw [eq]; exact receiverSide_rescored ..)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact .inl (by rw [eq]; exact receiverSide_rescored ..)

/-- **Each call keeps the receivers of TCP.** -/
theorem host_listens {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Listens r.net input.privateState.rest.state.tcp_receivers) : Listens r.net res.nextState.privateState.rest.state.tcp_receivers := by
  rcases host_hears call with kept | ⟨kind, _, _, _, _, _, _, takes, wrote⟩
  · exact old.congr kept
  · obtain ⟨_, _, _, _, _, _, table', _, _, _, _, _, _, _, _, at', named, transfer, step, _, _, _, _, rfl, _⟩ := Listens.takes now (told kind) old takes
    exact (step.listens named at' transfer old).congr wrote

/-- The first host states of a run hold the receivers of the image. -/
theorem heard {im : image.SimulationImage} (checked : Start.Bound im) : ∀ s ∈ im.host_states.val, Listens im s.tcp_receivers := by
  intro s inS
  refine ⟨fun r inR _ => ?_, checked.ranged s inS⟩
  obtain ⟨h, inH, g, inG, flow, t, kind, run⟩ := checked.heard s inS r inR
  obtain ⟨_, run', iff⟩ := TcpProof.Admit.receive_ranges_spec r.next_expected_sequence t.total_bytes r.out_of_order.deref
  cases same (run.symm.trans run')
  exact ⟨_, ⟨h, inH, g, inG, flow, t, kind, rfl⟩, by simpa [TcpProof.heldOf, alloc.vec.Vec.deref] using iff.mp rfl⟩

/-- **The receivers of TCP hold ranges of their flows in every state of a run.** -/
theorem listens {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (checked : Start.Bound im) (own : r.net = im) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Listeners im f.node f.input := by
  subst own
  refine (run.loop.always (Listeners r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      obtain ⟨s₀, first, copy⟩ := (List.forall₂_iff_get.mp start.hosts).2 |> fun all => by
        have inside := (List.getElem?_eq_some_iff.mp host).1
        have inside' : slot < r.net.host_states.val.length := by rw [(List.forall₂_iff_get.mp start.hosts).1]; exact inside
        have := all slot inside' inside
        simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp host).2] at this
        exact (⟨_, List.getElem_mem inside', this⟩ : ∃ s₀, s₀ ∈ r.net.host_states.val ∧ Start.HostCopy s₀ h)
      change Listens r.net (before.localState ⟨id, .host, slot⟩).privateState.rest.state.tcp_receivers
      refine (heard checked s₀ first).congr ?_
      rw [state, copy.1]
      exact receiverSide_withoutOptions _
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called pending eq
    subst parent
    cases role with
    | switch => trivial
    | host =>
      have now : OccursAt r.net slot input.privateState.rest := by subst eq; exact occurs sync member
      exact host_listens now (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) called old

/-- **Each TCP segment of a run is a step of the specification.** -/
theorem tcp_segment {seq : Nat} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (told : Told net content a)
    (all : Listens net input.privateState.rest.state.tcp_receivers)
    (does : tcpDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) (alone : ¬Staged input.privateState.rest.state.stages.val) :
    TcpSegment net content a mark seq input res := by
  obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
  obtain ⟨flow, position, r, r', id, n, table', answer, blocks, total, next, sourced, brought, kind, route, at', named, transfer, step, label, more, cursor,
    charged, rfl, rfl⟩ := Listens.takes now told all takes
  obtain ⟨rfl, index, rfl⟩ := unstaged_arrived (by exact alone) rfl arrived
  rw [withStarts_indexed rfl] at follows
  exact ⟨packet, header, flow, position, r, r', id, n, _, table', answer, blocks, total, next, sourced, _, brought, kind, route, at', named, transfer, step,
    label, more, cursor, charged, follows⟩

end DispatchProof.OnSpec
