import Proof.Dispatch.OnSpec.FalconHistory

/-!
# The calls of the host code and the history of a pair

Each theorem starts from one call that has returned, and from what is known of the pair before it. It gives what is known after it, and
what the call has asked of the event list, the queue and the stages. `Known.tick` and `Known.frame` already have this form with
`tick_spec` and `frame_spec`, because the generic host code (`pair.rs`) makes those two calls.
-/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event FalconSpec FalconProof

/-- **A reply comes** (`falcon_replied`). `made` and `t3` are when the receiver made it and when it left. `table` is the table of roots
that the host has for the pair: `table_built` gives `TableOk`. -/
theorem replied {spray : Bool} {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {packet : PacketDescriptor}
    {reply : falcon.FalconReply} {children children' : alloc.vec.Vec Event} {out : scalar.host.falcon.Replied}
    (run : scalar.host.falcon.TransitionState.falcon_replied spray x node parent packet reply children = ok (.Ok out, y, children')) :
    ∃ x₁ position slot table sv back h s g' s' timers pfc cursor ends,
      scalar.TransitionState.source_position x node packet.flow = ok (.Ok (some position), x₁) ∧
      scalar.HostStore.swift_table x₁.hosts slot position = ok (some table) ∧
      scalar.TransitionState.source_mut x₁ node position = ok (.Ok sv, back) ∧ sv.generator.kind = .Falcon h ∧
      senderAt sv.swift_receivers packet.flow = some s ∧
      scalar.qp.timers node.id parent h.pacing_timer_payload timers.tick_ns timers.timer_ns sv.port.next_origin_seq children =
        ok (.Ok (), cursor, children') ∧
      PutSender packet.flow s' sv.swift_receivers ends ∧
      y = back (.Ok { sv with generator := g', pfc := pfc, swift_receivers := ends, port := { sv.port with next_origin_seq := cursor } }) ∧
      out.token = h.pacing_timer_payload ∧ out.superseded_ns = timers.superseded_ns ∧
      ∀ {T at_ made k t3 : Nat} {c : Config} {m : FalconSpec.Sender} {e : Reply},
        Known T x.image.stop_time_ns.val at_ sv.generator h s c k m → TableOk c table → ReplyIs reply t3 e → Made made e → made ≤ t3 →
        t3 ≤ parent.key.time_ns.val → T ≤ parent.key.time_ns.val → parent.key.time_ns.val ≤ x.image.stop_time_ns.val →
        ∃ h' m', onReply c m x.image.stop_time_ns.val t3 parent.key.time_ns.val e = .ok m' ∧
          OutcomeIs out.outcome c m e t3 parent.key.time_ns.val spray ∧
          Known parent.key.time_ns.val x.image.stop_time_ns.val at_ g' h' s' c k m' ∧ Moved sv.generator h g' h' ∧
          Replaces h.timer_ns h'.timer_ns timers ∧ timers.tick_ns.map (·.val) = m.pacer.scheduled m'.pacer := by
  obtain ⟨_, x₁, position, slot, table, sv, back, h, s, g₁, s', g', timers, _, pfc, cursor, ends, _, place, _, table_, look, kind, at_, noted,
    step, settled, _, _, set_, put, _, y_, token, superseded, _⟩ := replied_ran run
  refine ⟨x₁, position, slot, table, sv, back, h, s, g', s', timers, pfc, cursor, ends, place, table_, look, kind, at_, set_, put, y_, token,
    superseded, ?_⟩
  intro T at_ made k t3 c m e known roots is told waited returned later order
  obtain ⟨h', m', spec, outcome, stands, moved, replaces, _, tick⟩ := reply_spec known.stands known.config roots is
    (told.arrives waited returned) later order known.early noted step settled
  exact ⟨h', m', spec, outcome, known.reply spec stands, moved, replaces, tick⟩

/-- **A timeout comes** (`falcon_expire`). `came` says that it is the pending one. -/
theorem expired {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {children children' : alloc.vec.Vec Event}
    {came : Bool} (run : scalar.host.falcon.TransitionState.falcon_expire x node parent children = ok (.Ok came, y, children')) :
    ∃ token position sv back h s,
      scalar.TransitionState.packet x parent.payload = ok (.Ok token) ∧
      scalar.TransitionState.flow_source_mut x node token.flow = ok (.Ok (some (position, sv)), back) ∧
      sv.generator.kind = .Falcon h ∧ senderAt sv.swift_receivers token.flow = some s ∧
      came = decide (h.timer_ns = some parent.key.time_ns ∧ h.pacing_timer_payload = parent.payload) ∧
      if came then
        ∃ s' g', ∃ timers : scalar.qp.Timers, ∃ pfc cursor ends,
          scalar.qp.timers node.id parent parent.payload timers.tick_ns timers.timer_ns sv.port.next_origin_seq children =
            ok (.Ok (), cursor, children') ∧
          PutSender token.flow s' sv.swift_receivers ends ∧
          y = back (.Ok (some (position,
            { sv with generator := g', pfc := pfc, swift_receivers := ends, port := { sv.port with next_origin_seq := cursor } }))) ∧
          ∀ {T at_ k : Nat} {c : Config} {m : FalconSpec.Sender}, Known T x.image.stop_time_ns.val at_ sv.generator h s c k m →
            T ≤ parent.key.time_ns.val → parent.key.time_ns.val ≤ x.image.stop_time_ns.val →
            ∃ h', Known parent.key.time_ns.val x.image.stop_time_ns.val at_ g' h' s' c k
                (onTimer c m x.image.stop_time_ns.val parent.key.time_ns.val) ∧ Moved sv.generator h g' h' ∧ timers.superseded_ns = none ∧
              timers.timer_ns = h'.timer_ns ∧
              timers.tick_ns.map (·.val) = m.pacer.scheduled (onTimer c m x.image.stop_time_ns.val parent.key.time_ns.val).pacer
      else y = back (.Ok (some (position, sv))) ∧ children' = children := by
  obtain ⟨token, _, position, sv, back, h, s, row, _, look, kind, at_, came_, rest⟩ := expired_ran run
  refine ⟨token, position, sv, back, h, s, row, look, kind, at_, came_, ?_⟩
  cases came with
  | false => exact rest
  | true =>
    obtain ⟨s', g', timers, _, pfc, cursor, ends, step, settled, _, _, set_, put, _, y_⟩ := rest
    refine ⟨s', g', timers, pfc, cursor, ends, set_, put, y_, ?_⟩
    intro T at_ k c m known later order
    obtain ⟨h', stands, moved, superseded, timer, _, tick⟩ := timer_spec known.stands known.config later order known.early step settled
    exact ⟨h', known.timeout stands, moved, superseded, timer, tick⟩

/-- **A data packet comes** (`falcon_receive`), and `falcon_ack_timer` runs after it: that call sets the event of the ACK timer if
`armedBy r'`, so `Hears` after both is about the receiver with the mark. `end_` is when the packet had left. -/
theorem received {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {packet : PacketDescriptor}
    {header : falcon.FalconDataHeader} {label : Option U32} {causes causes' : scalar.PendingCauses} {out : Option scalar.host.falcon.Answer}
    (run : scalar.host.falcon.TransitionState.falcon_receive x node parent packet header label causes = ok (.Ok out, y, causes')) :
    ∃ hv index back r, scalar.TransitionState.host_parts_mut x node = ok (.Ok (hv, index), back) ∧
      receiverAt hv.swift_receivers packet.flow = some r ∧
      ∀ {T stop end_ : Nat} {c : Config} {R : FalconSpec.Receiver} {pending : Option Nat} {p : DataPacket},
        Hears T stop r c R pending → DataIs header packet.size_bytes (label.getD 0#u32) p → Left c end_ p → end_ ≤ parent.key.time_ns.val →
        T ≤ parent.key.time_ns.val → parent.key.time_ns.val ≤ stop →
        ∃ d r' hv' index', onData c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val p = .ok d ∧
          y = back (.Ok (hv', index')) ∧ PutReceiver packet.flow r' hv.swift_receivers hv'.swift_receivers ∧
          Hears parent.key.time_ns.val stop (if armedBy r' stop then { r' with ack_timer_armed := true } else r') c d.receiver
            (pendingAck stop r' pending) ∧
          match d.reply with
          | none => out = none
          | some e => Made parent.key.time_ns.val e ∧ ∃ a id nodes, out = some a ∧
              AnswerIs a id packet.flow (wakes hv.in_service.isSome hv.tx_ready_pending) e ∧
              RoceProof.freshPayload node.id nodes hv.next_payload_seq hv.sourced_packets id hv'.next_payload_seq hv'.sourced_packets := by
  obtain ⟨hv, index, back, r, look, at_, does⟩ := receive_ran run
  refine ⟨hv, index, back, r, look, at_, ?_⟩
  intro T stop end_ c R pending p hears data left arrives later order
  obtain ⟨d, r', hv', index', spec, is, timer, y_, put, _, _, _, answer⟩ :=
    does hears.config hears.waits.receives data later (order.trans hears.early)
  obtain ⟨hears', made⟩ := hears.data later left arrives spec is timer
  refine ⟨d, r', hv', index', spec, y_, put, hears', ?_⟩
  cases told : d.reply with
  | none => rw [told] at answer; exact answer.1
  | some e =>
    rw [told] at answer
    obtain ⟨a, id, nodes, out_, is_, _, fresh⟩ := answer
    exact ⟨made e told, a, id, nodes, out_, is_, fresh⟩

/-- **The event of the ACK timer comes** (`falcon_held_ack`). If an ACK is due, it is due now and leaves. Otherwise the timer had been
set for an ACK that has left since, and `falcon_ack_timer` sets it again for the ACK that waits. -/
theorem held {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {flow : FlowId} {out : Option scalar.host.falcon.Answer}
    (run : scalar.host.falcon.TransitionState.falcon_held_ack x node parent flow = ok (.Ok out, y)) :
    ∃ state back r, scalar.TransitionState.host_state_mut x node = ok (.Ok state, back) ∧
      receiverAt state.swift_receivers flow = some r ∧ ackTimer r = (parent.payload, true) ∧
      ∀ {T stop : Nat} {c : Config} {R : FalconSpec.Receiver}, Hears T stop r c R (some parent.key.time_ns.val) →
        T ≤ parent.key.time_ns.val → parent.key.time_ns.val ≤ stop →
        ∃ r' state', y = back (.Ok state') ∧ PutReceiver flow r' state.swift_receivers state'.swift_receivers ∧
          if R.ackDueNs.any (· ≤ parent.key.time_ns.val) then
            R.ackDueNs = some parent.key.time_ns.val ∧
              Hears parent.key.time_ns.val stop r' c (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).1 none ∧
              ∃ e a id, (onAckTimer c (Receiver.before c parent.key.time_ns.val R) parent.key.time_ns.val).2 = some e ∧ out = some a ∧
                AnswerIs a id flow (wakes state.in_service.isSome state.tx_ready_pending) e ∧ Made parent.key.time_ns.val e
          else out = none ∧
            Hears T stop (if armedBy r' stop then { r' with ack_timer_armed := true } else r') c R (pendingAck stop r' none) := by
  obtain ⟨state, back, r, look, at_, token, does⟩ := held_ack_ran run
  refine ⟨state, back, r, look, at_, token, ?_⟩
  intro T stop c R hears later order
  obtain ⟨r', state', y_, put, timer, _, rest⟩ := does hears.config hears.waits.receives later (order.trans hears.early)
  have idle : r'.ack_timer_armed = false := congrArg Prod.snd timer
  refine ⟨r', state', y_, put, ?_⟩
  by_cases due : R.ackDueNs.any (· ≤ parent.key.time_ns.val) = true
  · rw [ite_eq_left due] at rest ⊢
    obtain ⟨e, a, id, _, told, out_, answer, is, _⟩ := rest
    have after := hears.held later (r' := r') (fun _ => is) (fun off => by rw [due] at off; cases off) idle
    rw [ite_eq_left due] at after
    exact ⟨after.1, after.2.1, e, a, id, told, out_, answer, after.2.2 e told⟩
  · rw [ite_eq_right due] at rest ⊢
    have after := hears.held later (r' := r') (fun on => absurd on due) (fun _ => rest.2.1) idle
    rw [ite_eq_right due] at after
    exact ⟨rest.1, after⟩

/-- **From the receiver to the sender.** `AnswerIs` is about the packet as it is made. The card of the receiver writes `T3 - T2` into its
header when it leaves at `t3` (`stamp_feedback_departure`). `host_falcon_reply` reads the kind and the header out of the packet, and takes the
bitmap from the row beside an extended ACK. What it then has is `ReplyIs`, the premise of `replied`. -/
theorem travels {a : scalar.host.falcon.Answer} {id : PayloadId} {flow : FlowId} {ready : Bool} {e : Reply} {made : Nat}
    (answer : AnswerIs a id flow ready e) (is : Made made e) {t3 : U64} (waited : made ≤ t3.val) (early : t3.val ≤ SwiftSpec.maxSwiftTimeNs) :
    ∃ b header, a.packet.kind = packetKind b ∧ swift.stamp_feedback_departure b.header t3 = ok (.Ok header) ∧
      scalar.host.falcon.FalconReplyKind.of (packetKind { b with header := header }) = ok (some (b.kind, header)) ∧
      ∀ bitmap, (match b.kind with
        | .ExtendedAck => ∃ row, a.row = some row ∧ image.SackReply.bitmap row = ok bitmap
        | _ => True) →
        ReplyIs { kind := b.kind, header := header, bitmap := bitmap } t3.val e := by
  obtain ⟨b, built, kind, beside⟩ := answer.carries
  obtain ⟨header, stamped, told⟩ := departs_spec built t3 (is.arrived.trans waited) early
  refine ⟨b, header, kind, stamped, ?_, ?_⟩
  · cases say : b.kind <;> simp [packetKind, scalar.host.falcon.FalconReplyKind.of, say]
  · intro bitmap taken
    have kinds := told.kind
    refine { told with kind := ?_ }
    cases say : b.kind with
    | Ack => rw [say] at kinds; cases sent : e.kind <;> rw [sent] at kinds <;> simp_all
    | Nack => rw [say] at kinds; cases sent : e.kind <;> rw [sent] at kinds <;> simp_all
    | ExtendedAck =>
      rw [say] at kinds beside taken
      obtain ⟨row, one, read⟩ := beside
      obtain ⟨row', two, read'⟩ := taken
      cases one.symm.trans two
      cases CardProof.same (read.symm.trans read')
      exact kinds

end DispatchProof.OnSpec.Falcon
