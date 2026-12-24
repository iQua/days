import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.State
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

/-- The TCP sender of `flow` has `n` bytes to send. -/
def Transfer (net : image.SimulationImage) (flow : event.FlowId) (n : Nat) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ t, g.kind = .Tcp t ∧ n = t.total_bytes.val

/-- **Each receiver holds ranges of the bytes of its flow**, in the form of the specification. -/
def Listens (net : image.SimulationImage) (receivers : image.TcpReceivers) : Prop :=
  ∀ r ∈ receivers.val, ∃ n, Transfer net r.flow n ∧
    TcpStream.ReceiverAdmitted n r.next_expected_sequence.val (TcpProof.heldOf r.out_of_order)

/-- The receivers of a host. A switch has none. -/
def Listeners (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, st => Listens net st.privateState.rest.state.tcp_receivers
  | ⟨_, .switch, _⟩, _ => True

/-- **A segment at a TCP receiver.** `Reception` merges the segment, and the answer is the acknowledgment of the
    specification, with its CE echo under DCTCP. It joins the queue at once (`answers`), and no sender changes. `index` is the look-up table of the
    stages, which is not a part of the protocol: in each state of a run it agrees with the stages of the host (`Still.indexed`). -/
def TcpSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (flow : image.FlowDescriptor) (position : Usize)
    (r r' : image.TcpReceiverState) (id : event.PayloadId) (n advance : Nat) (total next sourced : U64)
    (index : Option stage_index.HostStageSlot),
    let answer := acknowledgment flow.dctcp packet header.sent_time_ns r' id
    let first := answers input a position r' answer flow.dctcp total next sourced
    Brings content a packet ∧ packet.kind = .TcpData header ∧ scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    st.tcp_receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ Transfer net packet.flow n ∧
    TcpProof.Host.Reception r r' header.sequence.val packet.size_bytes.val n advance ∧
    id.val = a.target.val + net.nodes.val.length * st.next_payload_seq.val ∧
    total.val = st.received_packets.val + 1 ∧ next.val = st.next_payload_seq.val + 1 ∧ sourced.val = st.sourced_packets.val + 1 ∧
    (let spec := TcpSpec.Dctcp.reply id.val r.ack_size_bytes.val r'.next_expected_sequence.val (TcpProof.Host.data packet header) packet.ecn_marked
     TcpProof.Host.replyOf answer = some spec.1 ∧ answer.ecn_marked = (flow.dctcp && spec.2)) ∧
    Follows input a mark seq { first with rest := { first.rest with index := index } } res

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {slot : Nat} {input : RoleState Rows .host}

/-- The receiver that takes the segment is ready for the step of the specification. -/
theorem Listens.ready (now : OccursAt net slot input.privateState.rest) (told : Told net content a)
    (all : Listens net input.privateState.rest.state.tcp_receivers) {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    {i : stage_index.HostStageSlot} {position : Usize} {r : image.TcpReceiverState}
    (brought : Brings content a packet) (kind : packet.kind = .TcpData header) (index : input.privateState.rest.index = some i)
    (first : stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index))
    (here : input.privateState.rest.state.tcp_receivers.val[position.val]? = some r) :
    ∃ n, (r.flow = packet.flow ∧ Transfer net packet.flow n) ∧ header.sequence.val + packet.size_bytes.val ≤ n ∧
      TcpStream.ReceiverAdmitted n r.next_expected_sequence.val (TcpProof.heldOf r.out_of_order) := by
  obtain ⟨x, s, still, host, state, at', _⟩ := now
  have named : r.flow = packet.flow := receiver_named still host (at'.symm.trans index) first (by rw [state] at here; exact here)
  obtain ⟨n, transfer, admitted⟩ := all r (List.mem_of_getElem? here)
  rw [named] at transfer
  refine ⟨n, ⟨named, transfer⟩, ?_, admitted⟩
  have edge : (factsOf packet).edge = some (header.sequence.val + packet.size_bytes.val) := by
    change edgeOf packet = _; unfold edgeOf; rw [kind]
  have ends : Edged net packet.flow (header.sequence.val + packet.size_bytes.val) :=
    (told packet brought).elim (fun given => given.2 _ edge) (fun fits => fits.1 _ edge)
  obtain ⟨s, inS, g, inG, flow, t, tcp, rfl⟩ := transfer
  exact (ends s inS g inG flow).2 t tcp

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Feedback at a queue pair writes no TCP receiver. -/
theorem pair_unheard {sent : Sent} {carried : Carried} {hears : Hears} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (does : pairReplies sent carried hears .host input a plan timer) :
    plan.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, rfl⟩, _, rfl, _, rfl, _⟩ := does; rfl

/-- The timer of a queue pair writes no TCP receiver. -/
theorem alarm_unheard {image : SimulationImage Rows} {flowOf : Raw → Nat} {qp : Qp} {h : model.TransitionHandler} {id : Nat} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : Alarm.Alarms image (Renews flowOf qp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    res.nextState.privateState.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, out, _, _, _, _, _, how⟩ := renews
  cases out with
  | none => obtain ⟨rfl, _⟩ := how; rfl
  | some new => obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := how; rfl

/-- **Only a segment writes a TCP receiver.** -/
theorem host_hears {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    res.nextState.privateState.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers ∨
      a.kind = .RemoteArrival ∧ ∃ packet header i advance first timer, Acknowledges (Brings r.values.content) input a packet header i advance first timer ∧
        res.nextState.privateState.rest.state.tcp_receivers = first.rest.state.tcp_receivers := by
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; rfl
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; rfl
  have ready : Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers := by
    rintro (⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ | ⟨_, call⟩)
    · rw [call.result]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call.does
      rfl
    · exact serve call
  cases h with
  | HostTxReady => exact .inl (ready call)
  | SwitchTxReady => exact .inl (ready call)
  | HostTxComplete => exact .inl (complete call)
  | SwitchTxComplete => exact .inl (complete call)
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨_, _, b, _, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | preloaded => exact .inl rfl
    | constant _ _ _ _ _ _ stored => simp only [stored]; exact .inl rfl
    | tcp _ _ _ _ _ _ _ _ stored => simp only [stored]; exact .inl rfl
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · rw [call.result]
      cases call.does with
      | stale => exact .inl rfl
      | due R => exact .inl rfl
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    obtain ⟨kind, does⟩ := call.does
    cases kind with
    | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .inl rfl
    | dcqcn =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .inl rfl
    | tcpData =>
      obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
      exact .inr ⟨call.remote, _, _, _, _, _, _, takes, rfl⟩
    | tcpAck =>
      obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does
      cases credits <;> exact .inl rfl
    | roceData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
      exact .inl rfl
    | plainFeedback =>
      obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
      rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact .inl rfl
    | cnp => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does; exact .inl rfl
    | roceFeedback | selectiveFeedback => exact .inl (pair_unheard does)
    | selectiveData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
      exact .inl rfl
    | hpccData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
      exact .inl rfl
    | hpccFeedback => exact .inl (pair_unheard does.2)
    | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl rfl
    | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl rfl
    | notice => obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does; exact .inl rfl
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · obtain ⟨own, b, mark, does, eq⟩ := call.does
      rw [call.result, eq]
      cases does with
      | source _ _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact .inl rfl
      | compute _ _ _ _ does | message _ _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .inl rfl
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- The first host states of a run hold the receivers of the image. -/
theorem heard {im : image.SimulationImage} (checked : Start.Bound im) : ∀ s ∈ im.host_states.val, Listens im s.tcp_receivers := by
  intro s inS r inR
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
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.tcp_receivers = s₀.tcp_receivers := by
        rw [state, copy.1]; rfl
      rw [same]
      exact heard checked s₀ first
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
      change Listens r.net res.nextState.privateState.rest.state.tcp_receivers
      rcases host_hears called with kept | ⟨kind, _, _, _, _, _, _, takes, wrote⟩
      · rw [kept]; exact old
      · have heard := told fits sync pending (.inl (by simp only [wire, kind]; rfl))
        obtain ⟨_, _, _, _, position, r0, r', _, n, ⟨named, transfer⟩, at', writes, reception, _⟩ :=
          takes.refines (Listens.ready now heard old)
        rw [wrote, writes]
        intro r1 mem
        rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
        · exact old r1 mem
        · exact ⟨n, by rw [reception.1, named]; exact transfer, reception.2.2.2.1⟩

/-- **Each TCP segment of a run is a step of the specification.** -/
theorem tcp_segment {seq : Nat} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (told : Told net content a)
    (all : Listens net input.privateState.rest.state.tcp_receivers)
    (does : tcpDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) (alone : ¬Staged input.privateState.rest.state.stages.val) :
    TcpSegment net content a mark seq input res := by
  obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
  obtain rfl : timer = none := by cases takes; rfl
  obtain ⟨flow, brought, kind, route, position, r, r', id, n, ⟨named, transfer⟩, at', _, reception, label, _, reply, marked, _, _, total, next, sourced,
      more, cursor, charged, made⟩ :=
    takes.refines (Listens.ready now told all)
  subst made
  obtain ⟨rfl, index, rfl⟩ := unstaged_arrived (by exact alone) rfl arrived
  rw [withStarts_indexed rfl] at follows
  rw [now.occurs.image] at route label
  exact ⟨packet, header, flow, position, r, r', id, n, _, total, next, sourced, _, brought, kind, route, at', named, transfer, reception, label,
    more, cursor, charged, ⟨reply, marked⟩, follows⟩

end DispatchProof.OnSpec
