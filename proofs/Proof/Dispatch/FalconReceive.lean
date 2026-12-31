import Proof.Dispatch.FalconIssue

/-! # The two receiver calls on arbitrary host state

Keep the actual Rust step and the write to its map slot. Their results
determine the contribution to the host plan even before a particular
receiver is related to its specification. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)
open FalconProof (woken' tokens_ne)

def MovedBy (r r' : falcon.FalconReceiver) (h : falcon.FalconDataHeader) (start moved : U64) : Prop :=
  ∃ before after psn,
    roce_selective.frontier_bytes r.mtu_bytes r.total_bytes r.base = ok before ∧
    roce_selective.frontier_bytes r.mtu_bytes r.total_bytes r'.base = ok after ∧
    lift (core.convert.num.FromU64U32.from h.psn) = ok psn ∧
    psn * r.mtu_bytes = ok start ∧ after - before = ok moved

theorem MovedBy.once {r r' h s₁ v₁ s₂ v₂}
    (one : MovedBy r r' h s₁ v₁) (two : MovedBy r r' h s₂ v₂) :
    s₁ = s₂ ∧ v₁ = v₂ := by
  obtain ⟨_, _, _, a, b, c, d, e⟩ := one
  obtain ⟨_, _, _, f, g, i, j, k⟩ := two
  cases same (a.symm.trans f)
  cases same (b.symm.trans g)
  cases same (c.symm.trans i)
  exact ⟨same (d.symm.trans j), same (e.symm.trans k)⟩

variable {x y : Rust} {node : image.NodeDescriptor} {parent : Raw} {flow : event.FlowId}
    {out : Option Ack}

theorem falcon_received {packet : image.PacketDescriptor} {header : falcon.FalconDataHeader}
    {label : Option U32} {causes causes' : scalar.PendingCauses}
    (run : scalar.host.falcon.TransitionState.falcon_receive x node parent packet header label causes = ok (.Ok out, y, causes')) :
    ∃ hv index back r arrival r' ends counted start size gs ss index' next sourced wake,
      scalar.TransitionState.host_parts_mut x node = ok (.Ok (hv, index), back) ∧
      falcon.on_data r parent.key.time_ns packet.size_bytes header (label.getD 0#u32) = ok (.Ok arrival, r') ∧
      PutRx packet.flow r r' hv.swift_receivers ends ∧ counted.val = hv.received_packets.val + 1 ∧
      MovedBy r r' header start size ∧
      scalar.record_inbound_progress hv.generators hv.stages index packet.flow (.Segment start packet.size_bytes size) node.id causes =
        ok (.Ok (), gs, ss, index', causes') ∧
      IssuesAck node.id x.image.nodes.val.length packet.flow hv.in_service.isSome hv.tx_ready_pending
        hv.next_payload_seq hv.sourced_packets (label.getD 0#u32) arrival.reply next sourced wake out ∧
      y = back (.Ok ({ hv with
        generators := gs, stages := ss, received_packets := counted, swift_receivers := ends,
        next_payload_seq := next, sourced_packets := sourced, tx_ready_pending := wake }, index')) := by
  unfold scalar.host.falcon.TransitionState.falcon_receive at run
  obtain ⟨count, convert, run⟩ := ran run
  obtain ⟨nodes, read, run⟩ := ran run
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
  try simp only [uncurry_apply_pair] at last
  cases o with
  | none => cases CardProof.same last
  | some r =>
  try simp only [uncurry_apply_pair] at last
  obtain ⟨before, below, last⟩ := ran last
  obtain ⟨label', said, last⟩ := ran last
  have label_ : label' = label.getD 0#u32 := by
    have := CardProof.same said
    cases label <;> exact this.symm
  subst label_
  obtain ⟨⟨res, r'⟩, step, last⟩ := ran last
  try simp only [uncurry_apply_pair] at last
  cases res with
  | Err e => obtain ⟨_, _, last⟩ := ran last; cases CardProof.same last
  | Ok arrival =>
  try simp only [uncurry_apply_pair] at last
  obtain ⟨after, above, last⟩ := ran last
  sum last as counted counted_
  obtain ⟨psn, wide, last⟩ := ran last
  obtain ⟨from_, times_, last⟩ := ran last
  obtain ⟨size, moved, last⟩ := ran last
  obtain ⟨⟨res, gs, ss, index', cs⟩, told, last⟩ := ran last
  try simp only [uncurry_apply_pair] at last
  pass last as u
  have moved' : MovedBy r r' header from_ size := ⟨before, after, psn, below, above, wide, times_, moved⟩
  have putRx : PutRx packet.flow r r' hv.swift_receivers (put (some { f with receivers := put' (some r') })) :=
    ⟨_, _, _, first, second, rfl⟩
  cases said_ : arrival.reply with
  | none =>
    rw [said_] at last
    cases CardProof.same last
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, look, step, putRx, counted_, moved', told, ?_, rfl⟩
    rw [said_]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some b =>
    rw [said_] at last
    try simp only [uncurry_apply_pair] at last
    obtain ⟨⟨ready, pending⟩, woke, last⟩ := ran last
    try simp only [uncurry_apply_pair] at last
    obtain ⟨⟨res, next, sourced⟩, taken, last⟩ := ran last
    try simp only [uncurry_apply_pair] at last
    pass last as id
    obtain ⟨answer, made, last⟩ := ran last
    cases CardProof.same last
    obtain ⟨rfl, rfl⟩ := FalconProof.woken woke
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, look, step, putRx, counted_, moved', told, ?_, rfl⟩
    rw [said_]
    exact IssuesAck.sent (Arrival.node_count convert read) (RoceProof.allocated taken) made

theorem falcon_held
    (run : scalar.host.falcon.TransitionState.falcon_held_ack x node parent flow = ok (.Ok out, y)) :
    ∃ state back r reply r' ends next sourced wake,
      scalar.TransitionState.host_state_mut x node = ok (.Ok state, back) ∧
      r.ack_timer_payload = parent.payload ∧ r.ack_timer_armed = true ∧
      falcon.on_ack_timer r parent.key.time_ns = ok (reply, r') ∧
      PutRx flow r r' state.swift_receivers ends ∧
      IssuesAck node.id x.image.nodes.val.length flow state.in_service.isSome state.tx_ready_pending
        state.next_payload_seq state.sourced_packets r'.label reply next sourced wake out ∧
      y = back (.Ok { state with
        swift_receivers := ends, next_payload_seq := next,
        sourced_packets := sourced, tx_ready_pending := wake }) := by
  unfold scalar.host.falcon.TransitionState.falcon_held_ack at run
  obtain ⟨count, convert, run⟩ := ran run
  obtain ⟨nodes, read, run⟩ := ran run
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
  try simp only [uncurry_apply_pair] at last
  cases o with
  | none => cases CardProof.same last
  | some r =>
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
  try dsimp only at last
  have putRx : PutRx flow r r' state.swift_receivers (put (some { f with receivers := put' (some r') })) :=
    ⟨_, _, _, first, second, rfl⟩
  cases reply with
  | none =>
    cases CardProof.same last
    exact ⟨_, _, _, _, _, _, _, _, _, look, same, on, step, putRx, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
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
    exact ⟨_, _, _, _, _, _, _, _, _, look, same, on, step, putRx,
      IssuesAck.sent (Arrival.node_count convert read) (RoceProof.allocated taken) made, rfl⟩

end DispatchProof.HostArm
