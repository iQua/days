import Proof.Dispatch.OnSpec.StageRows
import Proof.Hpcc.Receiver

/-! # HPCC data at its receiver

The receiver of HPCC is the Go-back-N receiver of RoCE (`LeanGuard.Days.Roce.onData`), and its answer brings the telemetry of the data packet
back. The specification needs a receiver in a good state (`Receiving`): the validator checks most of it at the start, and each data
packet of RoCE and of HPCC keeps it. No other step writes a receiver. So it holds in the whole run (`receiving`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open LeanGuard.Days.Roce (validReceiverState onData)
open RoceProof (receiverConfig receiverState)

/-! ## The state of the receivers -/

/-- **Each Go-back-N receiver of a host is in a good state.** -/
def Receiving (s : image.HostState) : Prop := ∀ rs, s.roce_receivers = some rs → ∀ r ∈ rs.val, validReceiverState (receiverConfig r) (receiverState r) = true

theorem Receiving.set {s : image.HostState} {rs : Slice image.RoceReceiverState} {i : Usize} {r r' : image.RoceReceiverState} (old : Receiving s)
    (table : s.roce_receivers = some rs) (at' : rs.val[i.val]? = some r)
    (keeps : validReceiverState (receiverConfig r) (receiverState r) = true → validReceiverState (receiverConfig r') (receiverState r') = true) :
    ∀ t ∈ (rs.set i r').val, validReceiverState (receiverConfig t) (receiverState t) = true := by
  intro t mem
  rw [Slice.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with was | rfl
  · exact old rs table t was
  · exact keeps (old rs table r (List.mem_of_getElem? at'))

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {slot id : Nat} {a : Raw} {input : RoleState Rows .host} {h : model.TransitionHandler}
  {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- **Each step of a host keeps its receivers in a good state.** -/
theorem Receiving.step (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Receiving input.privateState.rest.state) : Receiving res.nextState.privateState.rest.state := by
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Receiving res.nextState.privateState.rest.state := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact old
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact old
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Receiving res.nextState.privateState.rest.state := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; exact old
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨_, _, b, _, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | preloaded => exact old
    | constant => exact old
    | tcp => exact old
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, _, _, _, out, _, _, _, _, _, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact old
      | some new => obtain ⟨_, rfl⟩ := how; exact old
    · rw [call.result]
      cases call.does with
      | stale => exact old
      | due R => exact old
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    obtain ⟨kind, does⟩ := call.does
    cases kind with
    | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact old
    | dcqcn => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact old
    | tcpData => obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does; cases takes; exact old
    | tcpAck => obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does; cases credits <;> exact old
    | roceData =>
      obtain ⟨_, _, rs, position, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _, table, _, at', _, _, arrive, _, _, _, rfl, starts, rfl, _⟩ := does
      intro rs' is
      obtain rfl := Option.some.inj is
      obtain ⟨range, spec⟩ := RoceProof.arrival_accepted arrive
      exact Receiving.set old table at' (spec.valid range)
    | plainFeedback =>
      obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
      rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact old
    | cnp => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does; exact old
    | roceFeedback => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, what, _, _, at', _, step, rfl, starts, rfl, _⟩ := does; exact old
    | selectiveData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does; exact old
    | selectiveFeedback => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, index, first, at', step, rfl, starts, rfl, _⟩ := does; exact old
    | hpccData =>
      obtain ⟨_, _, _, rs, position, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, table, _, at', _, _, run, _, _, rfl, starts, rfl, _⟩ := does
      intro rs' is
      obtain rfl := Option.some.inj is
      exact Receiving.set old table at' fun valid => (HpccProof.receive_spec kind valid run).2.2.2.2.2.1
    | hpccFeedback => obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, at', step, rfl, starts, rfl, _⟩ := does; exact old
    | pause => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, resumed, rfl, _⟩ := does; exact old
    | credit => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, rfl, _⟩ := does; exact old
    | notice => obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does; exact old
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨own, b, mark, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | pair _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact old
    | source _ _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact old
    | compute _ _ _ _ does | message _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact old
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **The Go-back-N receivers of an LP are in a good state.** A switch has none. -/
def Receivers : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, st => Receiving st.privateState.rest.state
  | ⟨_, .switch, _⟩, _ => True

/-- **The Go-back-N receivers are in a good state in every state of a run.** -/
theorem receiving {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (checked : ∀ s ∈ im.host_states.val, Receiving s) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Receivers f.node f.input := by
  refine (run.loop.always Receivers ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      have inside := (List.getElem?_eq_some_iff.mp host).1
      have inside' : slot < im.host_states.val.length := by rw [(List.forall₂_iff_get.mp start.hosts).1]; exact inside
      have copy := (List.forall₂_iff_get.mp start.hosts).2 slot inside' inside
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp host).2] at copy
      change Receiving (before.localState ⟨id, .host, slot⟩).privateState.rest.state
      intro rs is
      refine checked _ (List.getElem_mem inside') rs (Eq.trans ?_ is)
      rw [state, copy.1]; rfl
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    cases role with
    | switch => trivial
    | host => exact Receiving.step called old

/-- **What the validator checks for a run with HPCC.** -/
structure HpccChecked (im : image.SimulationImage) : Prop where
  /-- `validate_hpcc_state` calls the check for each host with Go-back-N receivers, also for those of RoCE. -/
  receivers : ∀ s ∈ im.host_states.val, ∀ rows, s.roce_receivers = some rows → validate.hpcc.wrong_receiver rows = ok none

theorem HpccChecked.receiving {im : image.SimulationImage} (checked : HpccChecked im) : ∀ s ∈ im.host_states.val, Receiving s :=
  fun s mem rows is => HpccProof.receivers_admitted (checked.receivers s mem rows is)

/-! ## The row -/

/-- An answer counts as a packet that the host made. -/
theorem hpcc_charged {node : event.NodeId} {count next sourced next' sourced' : U64} {id : event.PayloadId}
    (run : scalar.hpcc.allocate node count next sourced = ok (.Ok id, next', sourced')) : sourced'.val = sourced.val + 1 := by
  have all : Sizes.Holds (scalar.hpcc.allocate node count next sourced) fun res => ∀ id, res.1 = .Ok id → res.2.2.val = sourced.val + 1 := by
    unfold scalar.hpcc.allocate
    unwind
    all_goals intro id eq
    all_goals try (simp at eq; done)
    cases eq
    rename_i o grown r room _ _ went'
    cases o with
    | none => simp only [core.option.Option.ok_or, ok.injEq] at room; subst room; simp [core.result.Result.Insts.CoreOpsTry.branch] at went'
    | some n =>
      simp only [core.option.Option.ok_or, ok.injEq] at room
      subst room
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq, core.ops.control_flow.ControlFlow.Continue.injEq] at went'
      subst went'
      have spec := U64.checked_add_bv_spec sourced 1#u64
      simp only [lift, ok.injEq] at grown
      rw [grown] at spec
      exact spec.2.1
  exact all _ run _ rfl

/-- **HPCC data at its receiver**, whose bytes may count for a stage. `out` is the step of the specification: data in order moves the receiver, a gap
    makes a NACK or a suppressed one, and a duplicate gets an ACK if the flow asks for one. The answer has a new number of the host and names the next
    byte that the receiver expects. It takes the record `hops`, which the data packet brought. -/
def HpccSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (carried : Nat → Nat → Option Hops) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : hpcc.HpccDataHeader) (rs : Slice image.RoceReceiverState) (position : Usize)
    (r r' : image.RoceReceiverState) (count total next sourced advance : U64) (idle ready wake : Bool) (reply : Option image.PacketDescriptor)
    (hops : Hops) (first : Plan HostArm.Kept) (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun),
    let out := onData (receiverConfig r) (receiverState r) a.key.time_ns.val ⟨header.psn.val, header.payload_bytes.val, packet.ecn_marked⟩
    Brings content a packet ∧ packet.kind = .HpccData header ∧ carried a.payload.val a.target.val = some hops ∧ st.roce_receivers = some rs ∧
    rs.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧
    receiverState r' = out.state ∧ receiverConfig r' = receiverConfig r ∧ r'.flow = r.flow ∧
    advance.val = out.state.expectedPsn - r.expected_psn.val ∧ total.val = st.received_packets.val + 1 ∧
    (if out.action.sendsFeedback then
      ∃ id : event.PayloadId, id.val = idOf count.val a.target.val st.next_payload_seq.val ∧ next.val = st.next_payload_seq.val + 1 ∧
        sourced.val = st.sourced_packets.val + 1 ∧
        reply = some (HpccProof.dataReply packet header id r'.expected_psn r.ack_size_bytes (out.action = .nack)) ∧
        ready = (idle && !input.privateState.wake) ∧ wake = (input.privateState.wake || idle)
    else reply = none ∧ ready = false ∧ next = st.next_payload_seq ∧ sourced = st.sourced_packets ∧ wake = input.privateState.wake) ∧
    first = settles input a { st with
      roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next, sourced_packets := sourced }
      wake (reply.map (·, ready)) false (some hops) (ends := some .Delivered) ∧ input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns st.roce_selective (·.inbound) packet.flow (.delivered advance.val) (tablesOf (boardAfter input first i)) ms
      (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res

/-- **Each HPCC data packet at its receiver is a step of the specification**, with or without stages. -/
theorem hpcc_segment {net : image.SimulationImage} {content : Nat → Nat → Option Content} {carried : Nat → Nat → Option Hops} {seq : Nat}
    {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (good : Receiving input.privateState.rest.state) (does : hpccDataReplies content carried .host input a plan timer)
    (follows : Follows input a mark seq plan res timer) : HpccSegment net content carried a mark seq input res := by
  obtain ⟨packet, header, rs, position, r, r', count, busy, step, total, next, sourced, wake, hops, i, ms, c, first, brought, kind, table, finds, at', size,
    serves, run, record, index, rfl, arrived, rfl, rfl⟩ := does
  obtain ⟨_, _, state, config, flow, _, advance, received, answer⟩ := HpccProof.receive_spec kind (good rs table r (List.mem_of_getElem? at')) run
  rw [now.occurs.image] at size arrived
  refine ⟨packet, header, rs, position, r, r', count, total, next, sourced, step.advance, busy.isNone, step.ready, wake, step.feedback, hops, _, i, c, ms,
    brought, kind, record, table, at', ?_, size, ?_, state, config, flow, advance, received, ?_, rfl, index,
    arrived.feeds (hosted_after now one joined index rfl rfl) rfl, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow finds
    cases Option.some.inj (at'.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp
  · split at answer
    · rename_i sends
      rw [ite_eq_left sends]
      obtain ⟨id, alloc, rest⟩ := answer
      obtain ⟨number, grows⟩ := hpcc_allocated alloc
      exact ⟨id, number, grows, hpcc_charged alloc, rest⟩
    · rename_i sends
      rw [ite_eq_right sends]
      exact answer

end DispatchProof.OnSpec
