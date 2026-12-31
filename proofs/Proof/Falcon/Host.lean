import Proof.Falcon.Replied
import Proof.Falcon.Ends

/-!
# The host around a sender of Falcon

`falcon_replied` and `falcon_expire` as whole functions of the host: which sender they look up, which functions they call in which order,
and that they change no other end of the host. With the results of `Proof.Falcon.Replied` they are `FalconSpec.onReply` and
`FalconSpec.onTimer`.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec
open CardProof (ran)

/-- **The host builds the table of roots from the configuration of the sender.** So `TableOk`, which a reply needs, holds for the table
of each sender of Falcon. -/
theorem table_built {host : HostState} {g : FlowGeneratorState} {h : FalconHandle} {s : falcon.FalconSender} {c : Config}
    {table : swift.SwiftScaleTable} (hc : TxConfig c) (kind : g.kind = .Falcon h) (at_ : senderAt host.swift_receivers g.flow = some s)
    (same : SwiftProof.senderConfigOf s.control = c.swift) (run : scalar.swift.sender_table host g = ok (some table)) :
    TableOk c table := by
  unfold scalar.swift.sender_table at run
  obtain ⟨o, control, run⟩ := ran run
  have control_ : o = some s.control := by
    unfold scalar.swift.control HostState.falcon at control
    rw [kind] at control
    try simp only [uncurry_apply_pair] at control
    cases store : host.swift_receivers with
    | none => rw [store] at at_; cases at_
    | some both =>
      rw [store] at at_ control
      cases ends : both.falcon with
      | none => simp [senderAt, endsOf, ends] at at_
      | some f =>
        simp only [senderAt, endsOf, ends, Option.bind_some] at at_
        simp only [core.option.Option.as_deref, ends, core.ops.deref.DerefBoxInst, bind_ok, read, at_] at control
        split at control <;> rename_i there
        · cases at_.symm.trans there
        · cases at_.symm.trans there
          exact (CardProof.same control).symm
  subst control_
  try simp only [uncurry_apply_pair] at run
  obtain ⟨most, wide, run⟩ := ran run
  obtain ⟨built, run', run⟩ := ran run
  cases CardProof.same run
  have config : s.control.min_cwnd_q16.val = c.swift.minCwndQ16 ∧ s.control.max_cwnd_packets.val = c.swift.maxCwndPackets ∧
      s.control.flow_scale_ns.val = c.swift.flowScaleNs := by rw [← same]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨least, largest, scale⟩ := config
  have value : most.val = c.swift.maxCwndPackets * SwiftSpec.Q16 := by
    have := UScalar.mul_equiv s.control.max_cwnd_packets swift.SWIFT_Q16
    rw [show UScalar.mul s.control.max_cwnd_packets swift.SWIFT_Q16 = ok most from wide] at this
    rw [← largest]
    simpa [swift.SWIFT_Q16, SwiftSpec.Q16] using this.2.1
  obtain ⟨table', again, right⟩ := SwiftProof.build_scale_table_refines s.control.min_cwnd_q16 most s.control.flow_scale_ns
    (by rw [value, least]; exact hc.min_le)
    (by have := hc.max_le; rw [value]; simp only [SwiftSpec.Q16, SwiftSpec.maxCwndPacketsBound] at this ⊢; omega)
  have one : RustSwift.swift.build_scale_table = swift.build_scale_table := by with_unfolding_all rfl
  rw [one] at again
  cases CardProof.same (again.symm.trans run')
  intro b inside
  rw [← least, ← value, ← scale]
  exact right b inside

/-- **`falcon_replied` step by step.** The host counts the reply, the sender takes it, the host settles, tells the card whether the
queue pair waits now, and schedules the tick and the timeout that `settle` asks for. -/
theorem replied_ran {spray : Bool} {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {packet : PacketDescriptor}
    {reply : falcon.FalconReply} {children children' : alloc.vec.Vec Event} {out : scalar.host.falcon.Replied}
    (run : scalar.host.falcon.TransitionState.falcon_replied spray x node parent packet reply children = ok (.Ok out, y, children')) :
    ∃ traffic x₁ position slot table sv back h s g₁ s' g' timers waited pfc cursor ends,
      scalar.image_flow_priority x.image packet.flow = ok (.Ok traffic) ∧
      scalar.TransitionState.source_position x node packet.flow = ok (.Ok (some position), x₁) ∧
      scalar.TransitionState.local_state_slot x₁ node = ok (.Ok slot) ∧
      scalar.HostStore.swift_table x₁.hosts slot position = ok (some table) ∧
      scalar.TransitionState.source_mut x₁ node position = ok (.Ok sv, back) ∧ sv.generator.kind = .Falcon h ∧
      senderAt sv.swift_receivers packet.flow = some s ∧
      scalar.qp.note_feedback sv.generator node.id = ok (.Ok (), g₁) ∧
      falcon.on_reply s table reply parent.key.time_ns spray = ok (.Ok out.outcome, s') ∧
      scalar.host.falcon.settle g₁ h s' parent.key.time_ns parent.key.time_ns x.image.stop_time_ns = ok (.Ok timers, g') ∧
      scalar.card.waits g₁ = ok waited ∧
      scalar.host.reseat node.id sv.pfc traffic position waited g' = ok (.Ok (), pfc) ∧
      scalar.qp.timers node.id parent h.pacing_timer_payload timers.tick_ns timers.timer_ns sv.port.next_origin_seq children =
        ok (.Ok (), cursor, children') ∧
      PutSender packet.flow s' sv.swift_receivers ends ∧
      (∃ put, scalar.host.falcon.sender_mut sv.swift_receivers packet.flow = ok (some s, put) ∧ ends = put (some s')) ∧
      y = back (.Ok { sv with generator := g', pfc := pfc, swift_receivers := ends, port := { sv.port with next_origin_seq := cursor } }) ∧
      out.token = h.pacing_timer_payload ∧ out.superseded_ns = timers.superseded_ns ∧ out.total_bytes = s'.control.total_bytes ∧
      (do let n ← s'.packets - 1#u64
          let offset ← n * s'.control.mtu_bytes
          swift.packet_size s'.control.mtu_bytes s'.control.total_bytes offset) = ok out.last_bytes := by
  unfold scalar.host.falcon.TransitionState.falcon_replied at run
  obtain ⟨res, class_, run⟩ := ran run
  pass run as traffic
  obtain ⟨⟨res, x₁⟩, place, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as found
  cases found with
  | none => cases CardProof.same run
  | some position =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨res, slot_, run⟩ := ran run
  pass run as slot
  obtain ⟨o, table_, run⟩ := ran run
  cases o with
  | none => cases CardProof.same run
  | some table =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases CardProof.same run
  | Ok sv =>
  try simp only [uncurry_apply_pair] at run
  cases kind : sv.generator.kind with
  | Constant _ | Tcp _ | Roce _ | Swift _ | Hpcc _ => rw [kind] at run; cases CardProof.same run
  | Falcon h =>
  rw [kind] at run
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, lent, run⟩ := ran run
  obtain ⟨is, -, change⟩ := sender_mut_ran lent
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => cases CardProof.same run
  | some s =>
  obtain ⟨-, change⟩ := change s rfl
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, g₁⟩, noted, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as u
  obtain ⟨waited, waits, run⟩ := ran run
  obtain ⟨⟨res, s'⟩, step, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e =>
    try simp only [uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := ran run
    cases CardProof.same run
  | Ok outcome =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, g'⟩, settled, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as timers
  obtain ⟨⟨res, pfc⟩, seat, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as v
  obtain ⟨⟨res, cursor, out'⟩, set_, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as w
  obtain ⟨_, packet, run⟩ := ran run
  obtain ⟨_, offset, run⟩ := ran run
  obtain ⟨_, last, run⟩ := ran run
  cases CardProof.same run
  exact ⟨traffic, x₁, position, slot, table, sv, back, h, s, g₁, s', g', timers, waited, pfc, cursor, put (some s'), class_, place, slot_,
    table_, look, kind, is.symm, noted, step, settled, waits, seat, set_, change s', ⟨put, lent, rfl⟩, rfl, rfl, rfl, rfl,
    by simp only [packet, bind_ok, offset, last]⟩

/-- **`falcon_expire` step by step.** A timeout that is not the pending one changes nothing. The pending one is taken from the handle, the
sender runs its timers, and the host settles as after a reply. -/
theorem expired_ran {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {children children' : alloc.vec.Vec Event}
    {came : Bool} (run : scalar.host.falcon.TransitionState.falcon_expire x node parent children = ok (.Ok came, y, children')) :
    ∃ token traffic position sv back h s,
      scalar.TransitionState.packet x parent.payload = ok (.Ok token) ∧
      scalar.image_flow_priority x.image token.flow = ok (.Ok traffic) ∧
      scalar.TransitionState.flow_source_mut x node token.flow = ok (.Ok (some (position, sv)), back) ∧
      sv.generator.kind = .Falcon h ∧ senderAt sv.swift_receivers token.flow = some s ∧
      came = decide (h.timer_ns = some parent.key.time_ns ∧ h.pacing_timer_payload = parent.payload) ∧
      if came then
        ∃ s' g' timers waited pfc cursor ends,
          falcon.on_timer s parent.key.time_ns = ok s' ∧
          scalar.host.falcon.settle sv.generator { h with timer_ns := none } s' parent.key.time_ns parent.key.time_ns
            x.image.stop_time_ns = ok (.Ok timers, g') ∧
          scalar.card.waits sv.generator = ok waited ∧
          scalar.host.reseat node.id sv.pfc traffic position waited g' = ok (.Ok (), pfc) ∧
          scalar.qp.timers node.id parent parent.payload timers.tick_ns timers.timer_ns sv.port.next_origin_seq children =
            ok (.Ok (), cursor, children') ∧
          PutSender token.flow s' sv.swift_receivers ends ∧
          (∃ put, scalar.host.falcon.sender_mut sv.swift_receivers token.flow = ok (some s, put) ∧ ends = put (some s')) ∧
          y = back (.Ok (some (position,
            { sv with generator := g', pfc := pfc, swift_receivers := ends, port := { sv.port with next_origin_seq := cursor } })))
      else y = back (.Ok (some (position, sv))) ∧ children' = children := by
  unfold scalar.host.falcon.TransitionState.falcon_expire at run
  obtain ⟨res, row, run⟩ := ran run
  pass run as token
  obtain ⟨res, class_, run⟩ := ran run
  pass run as traffic
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases CardProof.same run
  | Ok o =>
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => cases CardProof.same run
  | some both =>
  obtain ⟨position, sv⟩ := both
  try simp only [uncurry_apply_pair] at run
  cases kind : sv.generator.kind with
  | Constant _ | Tcp _ | Roce _ | Swift _ | Hpcc _ => rw [kind] at run; cases CardProof.same run
  | Falcon h =>
  rw [kind] at run
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, lent, run⟩ := ran run
  obtain ⟨is, -, change⟩ := sender_mut_ran lent
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => cases CardProof.same run
  | some s =>
  obtain ⟨keep, change⟩ := change s rfl
  try simp only [uncurry_apply_pair] at run
  refine ⟨token, traffic, position, sv, back, h, s, row, class_, look, kind, is.symm, ?_⟩
  obtain ⟨b, compared, run⟩ := ran run
  have b_ : b = decide (h.timer_ns ≠ some parent.key.time_ns) := CardProof.same (compared.symm.trans (times_ne ..))
  subst b_
  split at run
  · rename_i other
    have other : h.timer_ns ≠ some parent.key.time_ns := by simpa using other
    cases CardProof.same run
    refine ⟨by simp [other], ?_⟩
    rw [keep]
    exact ⟨rfl, rfl⟩
  rename_i due
  have due : h.timer_ns = some parent.key.time_ns := by simpa using due
  obtain ⟨b, compared, run⟩ := ran run
  have b_ : b = decide (h.pacing_timer_payload ≠ parent.payload) := CardProof.same (compared.symm.trans (tokens_ne _ _))
  subst b_
  split at run
  · rename_i other
    have other : h.pacing_timer_payload ≠ parent.payload := of_decide_eq_true other
    cases CardProof.same run
    refine ⟨by simp [other], ?_⟩
    rw [keep]
    exact ⟨rfl, rfl⟩
  rename_i mine
  have mine : h.pacing_timer_payload = parent.payload := by
    by_contra other
    exact mine (decide_eq_true other)
  obtain ⟨waited, waits, run⟩ := ran run
  obtain ⟨s', step, run⟩ := ran run
  obtain ⟨⟨res, g'⟩, settled, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as timers
  obtain ⟨⟨res, pfc⟩, seat, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as v
  obtain ⟨⟨res, cursor, out'⟩, set_, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as w
  cases CardProof.same run
  exact ⟨by simp [due, mine], s', g', timers, waited, pfc, cursor, put (some s'), step, settled, waits, seat, set_, change s', ⟨put, lent, rfl⟩, rfl⟩

end FalconProof
