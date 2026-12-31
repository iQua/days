import Proof.Falcon.Answer
import Proof.Selective.Admit

/-!
# The host around a receiver of Falcon

The three functions of the host that touch a receiver, as a whole: a data packet arrives, the timer of a coalesced ACK comes, and the
timer is set again. Each theorem says which receiver the host has looked up, that it makes the step of the specification, and that no
other end of the host changes.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec
open CardProof (ran)
open RoceProof (freshPayload)

variable {T : Nat} {r r' : falcon.FalconReceiver} {c : Config} {R : FalconSpec.Receiver}

/-- **`falcon_ack_timer` sets the timer of a receiver.** The timer is for the time at which the ACK has to leave. -/
theorem ack_timer_ran {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {flow : FlowId}
    {out out' : alloc.vec.Vec Event} (run : scalar.host.falcon.TransitionState.falcon_ack_timer x node parent flow out = ok (.Ok (), y, out')) :
    ∃ state back, scalar.TransitionState.host_state_mut x node = ok (.Ok state, back) ∧
      ∃ ends cursor, y = back (.Ok { state with swift_receivers := ends, next_origin_seq := cursor }) ∧
        match receiverAt state.swift_receivers flow with
        | none => ends = state.swift_receivers ∧ cursor = state.next_origin_seq ∧ out' = out
        | some r =>
          if armedBy r x.image.stop_time_ns.val then
            PutReceiver flow { r with ack_timer_armed := true } state.swift_receivers ends ∧ ∃ due ∈ r.ack_due_ns,
              scalar.switch.ChildEmission.emit ⟨node.id, .PacingTimer, r.ack_timer_payload, due⟩ node.id state.next_origin_seq parent out =
                ok (.Ok (), cursor, out')
          else ends = state.swift_receivers ∧ cursor = state.next_origin_seq ∧ out' = out := by
  unfold scalar.host.falcon.TransitionState.falcon_ack_timer at run
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases CardProof.same run
  | Ok state =>
  refine ⟨state, back, look, ?_⟩
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, first, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨is, keep, -⟩ := ends_ran first
    cases CardProof.same run
    refine ⟨put none, state.next_origin_seq, rfl, ?_⟩
    rw [show receiverAt state.swift_receivers flow = none by simp [receiverAt, ← is]]
    exact ⟨keep, rfl, rfl⟩
  | some f =>
    try simp only [uncurry_apply_pair] at run
    obtain ⟨⟨o, put'⟩, second, last⟩ := ran run
    obtain ⟨found, keep, change⟩ := receiver_ran first second
    try simp only [uncurry_apply_pair] at last
    rw [← found]
    cases o with
    | none =>
      cases CardProof.same last
      exact ⟨_, state.next_origin_seq, rfl, keep, rfl, rfl⟩
    | some r =>
    obtain ⟨keep, change⟩ := change r rfl
    try simp only [uncurry_apply_pair] at last
    try dsimp only
    cases due : r.ack_due_ns with
    | none =>
      rw [due] at last
      cases CardProof.same last
      refine ⟨_, state.next_origin_seq, rfl, ?_⟩
      rw [ite_eq_right (by simp [armedBy, due])]
      exact ⟨keep, rfl, rfl⟩
    | some d =>
      rw [due] at last
      try simp only [uncurry_apply_pair] at last
      split at last
      · rename_i on
        cases CardProof.same last
        refine ⟨_, state.next_origin_seq, rfl, ?_⟩
        rw [ite_eq_right (by simp [armedBy, on])]
        exact ⟨keep, rfl, rfl⟩
      · rename_i off
        split at last
        · rename_i late
          have late : x.image.stop_time_ns.val < d.val := late
          cases CardProof.same last
          refine ⟨_, state.next_origin_seq, rfl, ?_⟩
          rw [ite_eq_right (by simp [armedBy, due]; omega)]
          exact ⟨keep, rfl, rfl⟩
        · rename_i inside
          have inside : d.val ≤ x.image.stop_time_ns.val := Nat.le_of_not_lt inside
          obtain ⟨⟨res, cursor, out₁⟩, sent, last⟩ := ran last
          cases CardProof.same last
          refine ⟨_, cursor, rfl, ?_⟩
          rw [ite_eq_left (by simp [armedBy, due, inside, off])]
          exact ⟨change _, d, rfl, sent⟩

/-- Whether a new packet wakes the transmitter of its host. -/
def wakes (serving pending : Bool) : Bool := !serving && !pending

theorem woken {X : Type} {o : Option X} {p ready pending : Bool}
    (run : scalar.host.falcon.wakes (core.option.Option.is_none o) p = ok (ready, pending)) :
    ready = wakes o.isSome p ∧ pending = (p || wakes o.isSome p) := by
  unfold scalar.host.falcon.wakes core.option.Option.is_none at run
  cases o <;> cases p <;> simp at run <;> simp [wakes, run]

/-- The same, as `falcon_held_ack` writes it out. -/
theorem woken' {X : Type} {o : Option X} {p ready pending : Bool}
    (one : (if core.option.Option.is_none o = true then ok (decide ¬p = true) else ok false) = ok ready)
    (two : (if p = true then ok true else ok ready) = ok pending) :
    ready = wakes o.isSome p ∧ pending = (p || wakes o.isSome p) := by
  unfold core.option.Option.is_none at one
  cases o <;> cases p <;> simp at one two <;> simp_all [wakes]

/-- The bytes below the base of a receiver. -/
theorem frontier_spec {ord o : U64} (is : RecvIs T r c R) (hc : RxConfig c)
    (run : roce_selective.frontier_bytes r.mtu_bytes r.total_bytes ord = ok o) :
    o.val = min (ord.val * c.swift.mtuBytes) c.swift.totalBytes := by
  have some_ := hc.mtu
  obtain ⟨n, same, value⟩ := SelectiveProof.frontier_bytes_refines r.mtu_bytes r.total_bytes ord (by rw [is.mtu]; exact some_)
  obtain rfl := CardProof.same (run.symm.trans same)
  rw [value, is.mtu, is.total]; rfl

/-- **A data packet at its receiver.** The receiver takes the step `onData` for the packet as it arrives (`p`), after the packets that
have left its buffer until then (`Receiver.before`). The host tells the stages by how many bytes the base has moved, counts the packet,
and makes a packet of the reply, if there is one. -/
theorem receive_ran {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {packet : PacketDescriptor}
    {header : falcon.FalconDataHeader} {label : Option U32} {causes causes' : scalar.PendingCauses}
    {out : Option scalar.host.falcon.Answer}
    (run : scalar.host.falcon.TransitionState.falcon_receive x node parent packet header label causes = ok (.Ok out, y, causes')) :
    ∃ hv index back r, scalar.TransitionState.host_parts_mut x node = ok (.Ok (hv, index), back) ∧
      receiverAt hv.swift_receivers packet.flow = some r ∧
      ∀ {T : Nat} {c : Config} {R : FalconSpec.Receiver} {p : DataPacket}, RxConfig c → RecvIs T r c R →
        DataIs header packet.size_bytes (label.getD 0#u32) p → T ≤ parent.key.time_ns.val →
        parent.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs →
        ∃ d r' hv' index', onData c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val p = .ok d ∧
          RecvIs parent.key.time_ns.val r' c d.receiver ∧ ackTimer r' = ackTimer r ∧ y = back (.Ok (hv', index')) ∧
          PutReceiver packet.flow r' hv.swift_receivers hv'.swift_receivers ∧
          hv'.received_packets.val = hv.received_packets.val + 1 ∧ hv'.in_service = hv.in_service ∧
          (∃ from_ size, from_.val = p.psn * c.swift.mtuBytes ∧
            size.val = min (d.receiver.base * c.swift.mtuBytes) c.swift.totalBytes - min (R.base * c.swift.mtuBytes) c.swift.totalBytes ∧
            scalar.record_inbound_progress hv.generators hv.stages index packet.flow (.Segment from_ packet.size_bytes size) node.id causes =
              ok (.Ok (), hv'.generators, hv'.stages, index', causes')) ∧
          match d.reply with
          | none => out = none ∧ hv'.tx_ready_pending = hv.tx_ready_pending ∧ hv'.next_payload_seq = hv.next_payload_seq
          | some e => ∃ a id nodes, out = some a ∧ AnswerIs a id packet.flow (wakes hv.in_service.isSome hv.tx_ready_pending) e ∧
              hv'.tx_ready_pending = (hv.tx_ready_pending || wakes hv.in_service.isSome hv.tx_ready_pending) ∧
              freshPayload node.id nodes hv.next_payload_seq hv.sourced_packets id hv'.next_payload_seq hv'.sourced_packets := by
  unfold scalar.host.falcon.TransitionState.falcon_receive at run
  obtain ⟨count, -, run⟩ := ran run
  obtain ⟨nodes, -, run⟩ := ran run
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases CardProof.same run
  | Ok both =>
  obtain ⟨hv, index⟩ := both
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, first, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => cases CardProof.same run
  | some f =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put'⟩, second, last⟩ := ran run
  obtain ⟨found, -, change⟩ := receiver_ran first second
  try simp only [uncurry_apply_pair] at last
  cases o with
  | none => cases CardProof.same last
  | some r =>
  obtain ⟨-, change⟩ := change r rfl
  refine ⟨hv, index, back, r, look, found.symm, ?_⟩
  intro T c R p hc is data later early
  try simp only [uncurry_apply_pair] at last
  obtain ⟨before, below, last⟩ := ran last
  obtain ⟨label', said, last⟩ := ran last
  have label_ : label' = label.getD 0#u32 := by
    have := CardProof.same said
    cases label <;> exact this.symm
  subst label_
  obtain ⟨⟨res, r'⟩, step, last⟩ := ran last
  obtain ⟨x', again, does⟩ := success (on_data_spec hc is parent.key.time_ns packet.size_bytes header (label.getD 0#u32) p data later early)
  obtain rfl := CardProof.same (step.symm.trans again)
  cases spec : onData c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val p with
  | error e =>
    rw [spec] at does
    cases does
    try simp only [uncurry_apply_pair] at last
    obtain ⟨_, _, last⟩ := ran last
    cases CardProof.same last
  | ok d =>
  rw [spec] at does
  obtain ⟨a, rfl, -, reply, -, is', timer⟩ := does
  try dsimp only at last is' timer
  obtain ⟨after, above, last⟩ := ran last
  sum last as counted counted_
  obtain ⟨psn, wide, last⟩ := ran last
  obtain ⟨from_, times_, last⟩ := ran last
  obtain ⟨size, moved, last⟩ := ran last
  obtain ⟨⟨res, gs, ss, index', cs⟩, told, last⟩ := ran last
  try simp only [uncurry_apply_pair] at last
  pass last as u
  have from__ : from_.val = p.psn * c.swift.mtuBytes := by
    have product := UScalar.mul_equiv psn r.mtu_bytes
    rw [show UScalar.mul psn r.mtu_bytes = ok from_ from times_] at product
    rw [show from_.val = psn.val * r.mtu_bytes.val from product.2.1, ← CardProof.same wide, core.convert.num.FromU64U32.from_val_eq, data.psn, is.mtu]
  have size_ : size.val = min (d.receiver.base * c.swift.mtuBytes) c.swift.totalBytes - min (R.base * c.swift.mtuBytes) c.swift.totalBytes := by
    rw [(CardProof.less moved).2, frontier_spec is hc above, frontier_spec is hc below, is'.base, is.base]
  cases said_ : a.reply with
  | none =>
    rw [said_] at last reply
    cases CardProof.same last
    refine ⟨d, r', _, index', rfl, is', timer, rfl, change r', counted_, rfl, ⟨from_, size, from__, size_, told⟩, ?_⟩
    cases none_ : d.reply with
    | some e => rw [none_] at reply; exact reply.elim
    | none => exact ⟨rfl, rfl, rfl⟩
  | some b =>
    rw [said_] at last reply
    try simp only [uncurry_apply_pair] at last
    obtain ⟨⟨ready, pending⟩, woke, last⟩ := ran last
    try simp only [uncurry_apply_pair] at last
    obtain ⟨⟨res, next, sourced⟩, taken, last⟩ := ran last
    try simp only [uncurry_apply_pair] at last
    pass last as id
    obtain ⟨answer, made, last⟩ := ran last
    cases CardProof.same last
    obtain ⟨rfl, rfl⟩ := woken woke
    refine ⟨d, r', _, index', rfl, is', timer, rfl, change r', counted_, rfl, ⟨from_, size, from__, size_, told⟩, ?_⟩
    cases some_ : d.reply with
    | none => rw [some_] at reply; exact reply.elim
    | some e =>
      rw [some_] at reply
      exact ⟨answer, id, nodes, rfl, packet_spec reply (data.label.trans (data_label spec e some_).symm) made, rfl,
        RoceProof.allocated taken⟩

theorem timer_label {now : Nat} : ∀ e ∈ (onAckTimer c R now).2, e.label = R.label := by
  unfold onAckTimer
  split
  · intro e mem; simp at mem; subst mem; rfl
  · simp

/-- **The timer of a coalesced ACK comes.** It is the one that the receiver has set. If the ACK is due, it leaves: `onAckTimer`. A timer
can also come early, because an ACK that left at once has stopped the coalescing timer and a later packet has started it again. Then
only the mark of the timer is cleared, and `falcon_ack_timer` sets the next one. -/
theorem held_ack_ran {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {flow : FlowId}
    {out : Option scalar.host.falcon.Answer}
    (run : scalar.host.falcon.TransitionState.falcon_held_ack x node parent flow = ok (.Ok out, y)) :
    ∃ state back r, scalar.TransitionState.host_state_mut x node = ok (.Ok state, back) ∧
      receiverAt state.swift_receivers flow = some r ∧ ackTimer r = (parent.payload, true) ∧
      ∀ {T : Nat} {c : Config} {R : FalconSpec.Receiver}, RxConfig c → RecvIs T r c R → T ≤ parent.key.time_ns.val →
        parent.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs →
        ∃ r' state', y = back (.Ok state') ∧ PutReceiver flow r' state.swift_receivers state'.swift_receivers ∧
          ackTimer r' = (parent.payload, false) ∧ state'.in_service = state.in_service ∧
          if R.ackDueNs.any (· ≤ parent.key.time_ns.val) then
            ∃ e a id nodes, (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).2 = some e ∧ out = some a ∧
              AnswerIs a id flow (wakes state.in_service.isSome state.tx_ready_pending) e ∧
              RecvIs parent.key.time_ns.val r' c (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).1 ∧
              state'.tx_ready_pending = (state.tx_ready_pending || wakes state.in_service.isSome state.tx_ready_pending) ∧
              freshPayload node.id nodes state.next_payload_seq state.sourced_packets id state'.next_payload_seq state'.sourced_packets
          else out = none ∧ r' = { r with ack_timer_armed := false } ∧
            state' = { state with swift_receivers := state'.swift_receivers } := by
  unfold scalar.host.falcon.TransitionState.falcon_held_ack at run
  obtain ⟨count, -, run⟩ := ran run
  obtain ⟨nodes, -, run⟩ := ran run
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases CardProof.same run
  | Ok state =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, first, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => cases CardProof.same run
  | some f =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put'⟩, second, last⟩ := ran run
  obtain ⟨found, -, change⟩ := receiver_ran first second
  try simp only [uncurry_apply_pair] at last
  cases o with
  | none => cases CardProof.same last
  | some r =>
  obtain ⟨-, change⟩ := change r rfl
  try simp only [uncurry_apply_pair] at last
  split at last
  case isFalse => cases CardProof.same last
  rename_i on
  obtain ⟨other, compared, last⟩ := ran last
  have token : other = decide (r.ack_timer_payload ≠ parent.payload) := CardProof.same (compared.symm.trans (tokens_ne _ _))
  subst token
  split at last
  · cases CardProof.same last
  rename_i same
  have same : r.ack_timer_payload = parent.payload := by
    by_contra other
    exact same (decide_eq_true other)
  obtain ⟨⟨reply, r'⟩, step, last⟩ := ran last
  refine ⟨state, back, r, look, found.symm, by rw [ackTimer, same, on], ?_⟩
  intro T c R hc is later early
  obtain ⟨x', again, answers, due, early_, timer⟩ := success (on_ack_timer_spec hc is parent.key.time_ns later early)
  obtain rfl := CardProof.same (step.symm.trans again)
  try dsimp only at last answers due early_ timer
  rw [same] at timer
  cases reply with
  | none =>
    cases CardProof.same last
    refine ⟨r', _, rfl, change r', timer, rfl, ?_⟩
    have none_ : R.ackDueNs.any (· ≤ parent.key.time_ns.val) = false := by
      by_contra some_
      have some_ : R.ackDueNs.any (· ≤ parent.key.time_ns.val) = true := by simpa using some_
      have : (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).2.isSome := by
        unfold onAckTimer
        rw [ite_eq_left (show (Receiver.before c parent.key.time_ns.val R).ackDueNs.any _ = true from some_)]; rfl
      obtain ⟨e, is⟩ := Option.isSome_iff_exists.mp this
      rw [is] at answers
      exact answers
    rw [ite_eq_right (by simp [none_])]
    exact ⟨rfl, early_ none_, rfl⟩
  | some b =>
    try simp only [uncurry_apply_pair] at last
    obtain ⟨ready, woke, last⟩ := ran last
    obtain ⟨⟨res, next, sourced⟩, taken, last⟩ := ran last
    try simp only [uncurry_apply_pair] at last
    pass last as id
    obtain ⟨pending, woke', last⟩ := ran last
    obtain ⟨answer, made, last⟩ := ran last
    cases CardProof.same last
    obtain ⟨rfl, rfl⟩ := woken' woke woke'
    cases some_ : (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).2 with
    | none => rw [some_] at answers; exact answers.elim
    | some e =>
      rw [some_] at answers
      have on_ : R.ackDueNs.any (· ≤ parent.key.time_ns.val) = true := by
        by_contra off
        unfold onAckTimer at some_
        rw [ite_eq_right (show ¬(Receiver.before c parent.key.time_ns.val R).ackDueNs.any _ = true from off)] at some_
        cases some_
      have is' := due on_
      refine ⟨r', _, rfl, change r', timer, rfl, ?_⟩
      rw [ite_eq_left on_]
      refine ⟨e, answer, id, nodes, rfl, rfl, packet_spec answers ?_ made, is', rfl, RoceProof.allocated taken⟩
      rw [is'.label, timer_label e some_]
      unfold onAckTimer
      split <;> rfl

end FalconProof
