import Proof.Accept.CardRows
import Proof.Accept.Rows
import Proof.Dispatch.RecordSearch
import Proof.Tcp.ControllerCheck

/-! # What the validator says about each sender and about the kind of each packet

`Questioned` lists the checks of the state of one sender. Whether a queue pair can send now is a check of its card (`Scheduled` in
[CardRows.lean](CardRows.lean)). `tcp::positive_sizes`, `tcp::one_mss` and `tcp::controller` check a TCP sender. `senders::carries` checks that a packet can belong to the
sender of its flow, and `tcp::sequences` reads the segments of a flow. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (kindOf)

variable {im : Image}

/-- **The checks of the state of one sender**, as `validate_generators` calls them. `stop` is the end of the run. A queue pair of RoCE is
    checked with the selective record of its flow, if its host has one. -/
def Questioned (stop : U64) (selective : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop :=
  match g.kind with
  | .Tcp t => validate.tcp.positive_sizes t = ok true ∧ validate.tcp.positive_timeouts t = ok true ∧ validate.tcp.one_mss t = ok true ∧
      validate.tcp.consistent t g.feedback = ok true ∧ validate.tcp.controller t = ok (.Ok ()) ∧
      ∃ left, validate.tcp.emitted g.bytes_emitted t = ok (.Ok left) ∧ validate.tcp.status g.next_emission.status t left = ok (.Ok ()) ∧
        (t.active_timer.isSome → g.next_emission.status = .Blocked → ∃ timer, validate.tcp.armed t = ok (.Ok timer))
  | .Roce r => ∀ record, scalar.selective.find_sender selective g.flow = ok record → match record with
      | none => validate.qp.state g r = ok (.Ok ())
      | some s => validate.selective.state g r s = ok (.Ok ()) ∧
          ∃ (F : Type) (at_deadline : core.ops.function.FnOnce F Unit U64) (count : U64) (f : F),
            validate.selective.timeout at_deadline r s count f = ok (.Ok ())
  | .Hpcc q => ∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none
  | .Swift q => (∃ hops, RustSwift.validate.swift.validate_sender_config q hops stop = ok (.Ok ())) ∧
      RustSwift.validate.swift.validate_sender_state g q = ok (.Ok ())
  | _ => True

/-- A TCP sender has bytes to send, and its packets have a size. -/
theorem sized {t : image.TcpGenerator} (run : validate.tcp.positive_sizes t = ok true) : 0 < t.total_bytes.val ∧ 0 < t.mss_bytes.val := by
  unfold validate.tcp.positive_sizes at run
  split at run
  · rename_i some'
    split at run
    · rename_i other
      exact ⟨Nat.pos_of_ne_zero fun zero => (bne_iff_ne.mp some') (UScalar.eq_of_val_eq (by simpa using zero)),
        Nat.pos_of_ne_zero fun zero => (bne_iff_ne.mp other) (UScalar.eq_of_val_eq (by simpa using zero))⟩
    · cases same run
  · cases same run

theorem one_size {t : image.TcpGenerator} (run : validate.tcp.one_mss t = ok true) : validate.tcp.control_mss t.control = ok t.mss_bytes := by
  unfold validate.tcp.one_mss at run
  obtain ⟨m, is, run⟩ := bound run
  rw [is, of_decide_eq_true (same run)]

/-- The estimate of an accepted DCTCP sender is a fraction. -/
theorem fraction {t : image.TcpGenerator} {echo : Bool} (run : validate.tcp.dctcp t echo = ok true) :
    ∀ r w, t.control = .Dctcp r w → w.alpha.val ≤ TcpSpec.Dctcp.scale := by
  intro r w is
  obtain ⟨b, run', accepted⟩ := TcpProof.dctcp_admission t echo
  rw [run', ok.injEq, accepted, TcpProof.EchoValid, is] at run
  exact run.2.1

/-- `qp::schedule` checks the status of a sender that has started. -/
theorem schedule_status {g : image.FlowGeneratorState} {armed : Bool} {need : scalar.card.Need} {ticks : Usize} {stop : U64}
    (run : validate.qp.schedule g armed need false ticks stop = ok (.Ok ())) :
    validate.card.status g.next_emission armed need stop = ok (.Ok ()) := by
  unfold validate.qp.schedule at run
  obtain ⟨i, _, run⟩ := bound run
  split at run
  · cases same run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨r, is, run⟩ := bound run
  cases r with
  | Err => cases same run
  | Ok => exact is

/-- A sender whose stage has not started is neither done nor waiting at the card, and the status of each other one was checked. -/
theorem fits_of {g : image.FlowGeneratorState} {off armed : Bool} {need : Result scalar.card.Need} {stop : U64}
    (waits : scalar.card.waits g = ok (!armed && decide (CardProof.statusOf g.next_emission.status = .scheduled)))
    (asleep : off = true → g.next_emission.status = .Blocked)
    (awake : off = false → ∃ asked, need = ok asked ∧ validate.card.status g.next_emission armed asked stop = ok (.Ok ())) :
    StatusFits g need armed := by
  intro busy
  cases off with
  | false => obtain ⟨asked, is, run⟩ := awake rfl; exact ⟨asked, stop, is, run⟩
  | true =>
    have blocked := asleep rfl
    rcases busy with idle | yes
    · exact nomatch blocked.symm.trans idle
    · rw [waits, blocked] at yes; simp [CardProof.statusOf] at yes

/-- **A sender that passed its checks is as `Asked` states.** `turn` is the check of its status. A TCP packet has a size, and the
    controller of a TCP sender is in its domain. -/
theorem Questioned.asked {stop : U64} {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {off : Bool}
    (q : Questioned stop selective g)
    (turn : ∀ record, scalar.selective.find_sender selective g.flow = ok record → Scheduled stop selective g record off)
    (asleep : off = true → ((∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q) → g.next_emission.status = .Blocked)
    (echo : ∀ t, g.kind = .Tcp t → ∃ e, validate.tcp.dctcp t e = ok true) : Asked selective g := by
  unfold Questioned at q
  unfold Asked
  cases kind : g.kind with
  | Tcp t =>
    simp only [kind] at q ⊢
    obtain ⟨sizes, times, mss, whole, control, left, sent, status, timer⟩ := q
    obtain ⟨e, dctcp⟩ := echo t kind
    exact ⟨left, times, sent, whole, status, timer, (sized sizes).2, TcpProof.controller_valid control (one_size mss) (sized sizes).2 (fraction dctcp)⟩
  | Roce r =>
    simp only [kind] at q ⊢
    refine ⟨fun back look => ?_, fun s back look => q _ (HostArm.found_of_mut look)⟩
    have look := HostArm.found_of_mut look
    refine ⟨q _ look, fits_of (stop := stop) (waits_of (.inl ⟨r, kind, rfl⟩)) (fun off => asleep off (.inl ⟨r, kind⟩)) fun on => ?_⟩
    have turn := turn _ look
    simp only [Scheduled, kind, on] at turn
    obtain ⟨need, _, is, run⟩ := turn
    exact ⟨need, is, schedule_status run⟩
  | Hpcc x =>
    simp only [kind] at q ⊢
    obtain ⟨record, look⟩ := HostArm.record_search_ends selective g.flow
    have turn := turn _ look
    simp only [Scheduled, kind] at turn
    exact ⟨q, fits_of (waits_of (.inr (.inl ⟨x, kind, rfl⟩))) (fun off => asleep off (.inr ⟨x, kind⟩)) turn⟩
  | Swift x =>
    simp only [kind] at q ⊢
    obtain ⟨record, look⟩ := HostArm.record_search_ends selective g.flow
    have turn := turn _ look
    simp only [Scheduled, kind] at turn
    obtain ⟨_, _, _, _, run⟩ := turn
    have timed := SwiftProof.validate_sender_timers_sound run
    refine ⟨(show validate.swift.validate_sender_state g x = RustSwift.validate.swift.validate_sender_state g x by with_unfolding_all rfl).trans q.2,
      fits_of (stop := stop) (waits_of (.inr (.inr ⟨x, kind, rfl⟩))) (fun off => nomatch off.symm.trans timed.free) fun _ => ?_⟩
    obtain ⟨need, is, card⟩ := timed.card
    exact ⟨need, (show swift.need x = RustSwift.swift.need x by with_unfolding_all rfl).trans is, card⟩
  | Constant _ | Falcon _ => trivial

/-- **`senders::carries` accepted each packet that is no timer token**, with the transport of the sender of its flow. -/
def Typed (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, image.PacketKind.is_timer_token q.kind = ok false → ∃ transport,
    validate.senders.carries q.kind transport = ok true ∧
    (∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow → ∃ staged t,
      validate.senders.GeneratorTransport.of g.kind staged = ok t ∧ transport = some t) ∧
    (transport.isSome → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow)

/-- **`tcp::sequences` accepted the packets of each TCP sender's flow**, read in some order. -/
def Streamed (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
    ∃ (P : Type) (next : core.ops.function.FnMut P Unit (Option Packet)) (all : P) (packets : List Packet),
      TcpProof.Bank.Reads next all packets ∧ (∀ q ∈ im.initial_packets.val, q.flow = g.flow → q ∈ packets) ∧
        validate.tcp.sequences next t g.next_emission all = ok (.Ok ())

/-- The checks of RoCE and HPCC packets refuse the packets of a TCP flow. -/
theorem no_pair {q : Packet} {g : image.FlowGeneratorState} {t : image.TcpGenerator} (tcp : g.kind = .Tcp t) :
    (∀ {T : Type} (f : core.ops.function.FnOnce T Unit (Option (U64 × U64))) (arg : T) (peer : Option (U64 × U64)),
      f.call_once arg () = ok peer → validate.qp.packet f q g arg ≠ ok (.Ok ())) ∧
    ∀ record receiver trim first ack, validate.selective.packet q g record receiver trim first ack ≠ ok (.Ok ()) := by
  constructor
  · intro T f arg peer read run
    obtain ⟨r, kind, _⟩ := (RoceProof.packet_refines f q g arg peer read).mp run
    cases tcp.symm.trans kind
  · intro record receiver trim first ack run
    unfold validate.selective.packet at run
    rw [tcp] at run
    cases same run

/-- A TCP segment has a TCP sender. -/
theorem Typed.segment (c : Typed im) {q : Packet} (mem : q ∈ im.initial_packets.val) {h : image.TcpDataHeader} (is : q.kind = .TcpData h) :
    (∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow) ∧
      ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow → ∃ t, g.kind = .Tcp t := by
  obtain ⟨transport, run, reads, found⟩ := c q mem (by rw [is]; rfl)
  rw [is] at run
  unfold validate.senders.carries at run
  cases transport with
  | none => cases same run
  | some t =>
    refine ⟨found rfl, fun s ms g mg flow => ?_⟩
    obtain ⟨staged, t', of', eq⟩ := reads s ms g mg flow
    cases eq
    cases t <;> cases same run
    unfold validate.senders.GeneratorTransport.of at of'
    cases kind : g.kind <;> simp only [kind] at of' <;> first | exact ⟨_, rfl⟩ | cases same of' | (cases staged <;> cases same of')

/-- A TCP flow has no data without a header. -/
theorem Typed.plain (c : Typed im) {q : Packet} (mem : q ∈ im.initial_packets.val) {s : image.HostState} (ms : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) (flow : g.flow = q.flow) {t : image.TcpGenerator} (tcp : g.kind = .Tcp t) :
    q.kind ≠ .Data := by
  intro is
  obtain ⟨transport, run, reads, _⟩ := c q mem (by rw [is]; rfl)
  obtain ⟨staged, t', of', rfl⟩ := reads s ms g mg flow
  rw [tcp] at of'
  cases same of'
  simp [is, validate.senders.carries] at run

/-- **Each TCP segment has its sender, and a TCP flow has only TCP data** (`Sequenced`). -/
theorem Typed.sequenced (c : Typed im) (streamed : Streamed im) (fit : Fit im) : Sequenced im := by
  refine ⟨fun q mq s ms g mg flow => ?_, fun q mq h is => (c.segment mq is).1⟩
  cases kind : g.kind with
  | Tcp t =>
    have check := fit q mq s ms g mg flow
    by_cases ends : SwitchArm.edgeOf q = none
    · exact .inl ends
    obtain ⟨P, next, all, packets, reads, inside, run⟩ := streamed s ms g mg t kind
    unfold SwitchArm.edgeOf at ends
    cases is : q.kind <;> simp only [is, reduceCtorEq, not_true_eq_false, not_false_eq_true] at ends check
    case TcpData h => exact .inr ⟨⟨h, rfl⟩, P, next, all, packets, reads, inside q mq flow.symm, run⟩
    case HpccData | HpccAck | HpccNack => obtain ⟨_, other, _⟩ := check; cases kind.symm.trans other
    case RoceTrimmed => obtain ⟨record, receiver, trim, first, ack, run⟩ := check; exact absurd run ((no_pair kind).2 record receiver trim first ack)
    all_goals
      rcases check with ⟨_, f, arg, peer, read, run⟩ | ⟨record, receiver, trim, first, ack, run⟩
      · exact absurd run ((no_pair kind).1 f arg peer read)
      · exact absurd run ((no_pair kind).2 record receiver trim first ack)
  | _ =>
    intro h is
    obtain ⟨t, tcp⟩ := (c.segment mq is).2 s ms g mg flow
    cases kind.symm.trans tcp

/-- **`swift::validate_packet` accepted each packet of Swift**, with the sender of its flow. -/
def Swifts (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, SwitchArm.dated q.kind = true → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧
    ∃ expected size arrival, validate.swift.validate_packet q g expected size arrival = ok (.Ok ())

/-- A flow has one sender. -/
theorem sender_once (lone : Start.Lone im) {s t : image.HostState} (ms : s ∈ im.host_states.val) (mt : t ∈ im.host_states.val)
    {g h : image.FlowGeneratorState} (mg : g ∈ s.generators.val) (mh : h ∈ t.generators.val) (flow : g.flow = h.flow) : s = t ∧ g = h := by
  obtain ⟨i, one⟩ := List.getElem?_of_mem ms
  obtain ⟨j, two⟩ := List.getElem?_of_mem mt
  obtain ⟨m, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨n, there⟩ := List.getElem?_of_mem mh
  obtain ⟨rfl, rfl⟩ := lone one two at' there flow
  cases Option.some.inj (one.symm.trans two)
  exact ⟨rfl, Option.some.inj (at'.symm.trans there)⟩

/-- Every Falcon packet in the cut has a Falcon sender. The endpoint lookups and
the count of the receiver table supply this fact. -/
def FalconSenders (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, SwitchArm.falconPacket q.kind = true →
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ∃ h, g.kind = .Falcon h

/-- **The data of a TCP flow is TCP segments.** A cut packet counts as a header, not as data. -/
theorem Typed.segments (c : Typed im) (fit : Fit im) (swifts : Swifts im) (falcons : FalconSenders im) (lone : Lone im) : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data →
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d := by
  rintro q mq data s ms g mg flow ⟨t, tcp⟩
  have check := fit q mq s ms g mg flow
  cases is : q.kind <;> simp only [is, kindOf, reduceCtorEq] at data check
  case Data => exact absurd is (c.plain mq ms mg flow tcp)
  case TcpData d => exact ⟨d, rfl⟩
  case RoceData =>
    rcases check with ⟨_, f, arg, peer, read, run⟩ | ⟨record, receiver, trim, first, ack, run⟩
    · exact absurd run ((no_pair tcp).1 f arg peer read)
    · exact absurd run ((no_pair tcp).2 record receiver trim first ack)
  case SwiftData h =>
    obtain ⟨s', ms', g', mg', flow', _, _, _, run⟩ := swifts q mq (by rw [is]; rfl)
    obtain ⟨_, rfl⟩ := sender_once lone ms ms' mg mg' (flow.trans flow'.symm)
    unfold validate.swift.validate_packet at run
    rw [tcp] at run
    cases same run
  case HpccData => obtain ⟨_, other, _⟩ := check; cases tcp.symm.trans other
  case FalconData =>
    obtain ⟨s', ms', g', mg', flow', _, kind⟩ := falcons q mq (by rw [is]; rfl)
    obtain ⟨_, rfl⟩ := sender_once lone ms ms' mg mg' (flow.trans flow'.symm)
    cases tcp.symm.trans kind

/-- The engine finds the flow of each sender. -/
theorem sourced_of {im : Image} (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∃ f, scalar.image_flow im g.flow = ok (.Ok f) := by
  intro s ms g mg
  obtain ⟨i, here⟩ := List.getElem?_of_mem ms
  obtain ⟨m, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨_, _, _, _, f, _, id, place, _⟩ := Senders.placed hosts sends here at'
  have inside := (List.getElem?_eq_some_iff.mp place).1
  have whole : im.flows.deref.val = im.flows.val := by simp
  have read : Slice.index_usize im.flows.deref (UScalar.cast .Usize g.flow) = ok f := by
    have : im.flows.deref.val[(UScalar.cast .Usize g.flow : Usize).val]? = some f := by rw [whole]; exact place
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, this]
  have less : (UScalar.cast .Usize g.flow : Usize) < Slice.len im.flows.deref := by
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, whole]; exact inside
  refine ⟨f, ?_⟩
  unfold scalar.image_flow scalar.indexed_lookup
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok, less, read, ↓reduceIte,
    scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool,
    scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool.call,
    event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, id, decide_true, core.option.Option.ok_or]

end DispatchProof.Accept
