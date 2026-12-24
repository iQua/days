import Proof.Dispatch.SelectiveFeedback
import Proof.Dispatch.SelectiveData
import Proof.Dispatch.ReceiverLaws
import Proof.Selective.Receiver

/-! # What the scheduling theorems and the specification take from selective repeat at a host

The state and the event fix the step of selective data (`selective_data_once`) and that of
selective feedback (`selective_feedback_once`). `selective_data_spec`, `selective_ack_spec` and
`selective_nack_spec` say that the steps are those of the selective-repeat specification. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model
open Completion SwitchArm Sizes

/-! ## Data -/

private theorem divided {a b c : U64} (run : a / b = ok c) : c.val = a.val / b.val := by
  have pos : b.val ≠ 0 := fun zero => by
    have : b = 0#u64 := UScalar.eq_of_val_eq zero
    subst this
    simp [HDiv.hDiv, UScalar.div] at run
  obtain ⟨d, run', value⟩ := Protocols.success (U64.div_spec (x := a) (y := b) pos)
  cases same (run.symm.trans run'); exact value

private theorem returned_once {packet : RustTime.image.PacketDescriptor} {ready : Bool}
    {answer : Option scalar.selective.SelectiveFeedback} {out out' : Option (RustTime.image.PacketDescriptor × Bool)}
    (one : Returned packet ready answer out) (two : Returned packet ready answer out') : out = out' := by
  cases answer with
  | none => exact Eq.trans one (Eq.symm two)
  | some answer =>
    obtain ⟨r, made, rfl⟩ := one
    obtain ⟨r', made', rfl⟩ := two
    obtain rfl : r = r' := by simpa using made.symm.trans made'
    rfl

/-- **The state and the event fix the step of data at a selective receiver.** -/
theorem selective_data_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : selectiveDataReplies sent k input a plan timer)
    (two : selectiveDataReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, sel, i, r, q, count, busy, arrival, answer, ready, total, next, sourced, wake, out, j, ms, c, _, came, kind, has,
    chosen, nodes, port, arrive, respond, carries, slot, rfl, starts, rfl, rfl⟩ := one
  obtain ⟨p', h', sel', i', r', q', count', busy', arrival', answer', ready', total', next', sourced', wake', out', j',
    ms', c', _, came', kind', has', chosen', nodes', port', arrive', respond', carries', slot', rfl, starts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : h = h' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl : i = i' := by simpa using chosen.1.symm.trans chosen'.1
  obtain rfl := Option.some.inj (chosen.2.symm.trans chosen'.2)
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  obtain rfl := busy_once port port'
  have same := arrive.symm.trans arrive'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have same := respond.symm.trans respond'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := returned_once carries carries'
  obtain rfl := Option.some.inj (slot.symm.trans slot')
  obtain ⟨rfl, rfl⟩ := starts.once starts'
  exact ⟨rfl, rfl⟩

/-- **Selective data is the step of the specification's receiver.** An answer carries the
    ACK of the specification. -/
theorem selective_data_spec {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : RustTime.image.PacketDescriptor} {header : RustTime.image.RoceDataHeader}
    {receiver r' : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {answer : Option scalar.selective.SelectiveFeedback} {ready idle pending pending' : Bool}
    {c : SelectiveSpec.Config} (mtu : c.sender.mtuBytes = receiver.mtu_bytes.val)
    (total : c.sender.totalBytes = receiver.total_bytes.val) (window : c.reorderPackets = receiver.reorder_packets.val)
    (valid : SelectiveProof.ReceiverInv receiver) (data : packet.kind = .RoceData header)
    (arrive : scalar.selective.arrive receiver packet header = ok (.Ok arrival, r'))
    (respond : scalar.selective.answer node count a.key packet header r' arrival received next sourced idle pending false =
      ok (.Ok (answer, ready, none), received', next', sourced', pending')) :
    ∃ res, SelectiveSpec.onData c (SelectiveProof.receiverState receiver) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some res ∧
      SelectiveProof.ReceiverInv r' ∧ SelectiveProof.receiverState r' = res.state ∧
      SelectiveProof.receiverAction arrival.outcome.action = res.action ∧
      match answer, res.reply with
      | none, none => True
      | some f, some ack => SelectiveProof.ackMatches res.state.expectedOrd f.header ack
      | _, _ => False := by
  unfold scalar.selective.arrive at arrive
  obtain ⟨_, _, arrive⟩ := bound arrive
  obtain ⟨code, mark, arrive⟩ := bound arrive
  obtain ⟨ce, test, arrive⟩ := bound arrive
  obtain rfl : packet.ecn_marked = ce := by
    unfold image.PacketDescriptor.ecn_codepoint at mark
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.is_data] at mark <;> subst mark <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using test
  obtain ⟨⟨o, r1⟩, receive, arrive⟩ := bound arrive
  obtain ⟨o', r2, receive', spec⟩ := SelectiveProof.receive_selective_refines mtu total window valid header.psn
    packet.size_bytes packet.ecn_marked
  have e := same (receive.symm.trans receive')
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [uncurry] at arrive
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at arrive
  | some outcome =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at arrive
  cases same arrive
  split at spec
  · rename_i eq; cases eq
  · rename_i res out here eq
    obtain rfl := Option.some.inj eq
    obtain ⟨inv, _, state, action, _, reply⟩ := spec
    refine ⟨res, here, inv, state, action, ?_⟩
    have shape : answer.map (·.header) = outcome.reply := by
      refine (?_ : Holds _ fun v => ∀ ans ready record, v.1 = .Ok (ans, ready, record) → ans.map (·.header) = outcome.reply) _
        respond _ _ _ rfl
      unfold scalar.selective.answer
      follow
      all_goals intro ans ready record eq
      all_goals cases eq
      all_goals simp_all
    cases answer with
    | none =>
      rw [show outcome.reply = none from shape.symm] at reply
      cases found : res.reply <;> rw [found] at reply <;> exact reply
    | some f =>
      rw [show outcome.reply = some f.header from shape.symm] at reply
      cases found : res.reply <;> rw [found] at reply <;> exact reply
  · exact spec.elim

/-! ## Feedback -/

theorem SelectiveReacts.once {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out out' : SelectiveReaction}
    (one : SelectiveReacts node net packet said sel pfc position g a out)
    (two : SelectiveReacts node net packet said sel pfc position g a out') : out = out' := by
  obtain ⟨f, r, s, back, res, r1, s1, look, kind, found, react, leaves, stored, token, timers, over⟩ := one
  obtain ⟨f', r', s', back', res', r1', s1', look', kind', found', react', leaves', stored', token', timers', over'⟩ := two
  obtain rfl : f = f' := by simpa using look.symm.trans look'
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have same := found.symm.trans found'
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have same := react.symm.trans react'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, generator, rfl, rfl⟩ := same
  have pfcs : out.pfc = out'.pfc := by simpa using leaves.symm.trans leaves'
  cases out; cases out'; simp_all

/-- **The state and the event fix the step of selective feedback.** -/
theorem selective_feedback_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : selectiveReplies sent k input a plan timer)
    (two : selectiveReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, said, position, i, g, out, c, ms, _, came, kind, index, first, gen, reacts, rfl, step, rfl, rfl⟩ := one
  obtain ⟨p', said', position', i', g', out', c', ms', _, came', kind', index', first', gen', reacts', rfl, step', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : said = said' := by
    have := kind.symm.trans kind'
    cases said <;> cases said' <;> simp_all [SelectiveSaid.kind]
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl : position = position' := by simpa using first.symm.trans first'
  obtain rfl := Option.some.inj (gen.symm.trans gen')
  obtain rfl := reacts.once reacts'
  obtain ⟨rfl, rfl⟩ := step.once step'
  exact ⟨rfl, rfl⟩

/-- The pair is in the domain of the specification, after its rate controller has caught up. -/
def InDomain (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : Record) (now : U64) : Prop :=
  (∀ frozen o controller, scalar.dcqcn_materialize r.controller frozen now = ok (o, controller) →
    SelectiveProof.SenderInv g { r with controller } s) ∧ SelectiveProof.CursorLeMin s ∧
  s.timer_generation.val + 1 ≤ U64.max ∧ now.val + r.rto_ns.val ≤ U64.max

/-- The packets that an ordinal window holds. -/
abbrev inWindow (words : Slice U64) (s : Record) : List Nat :=
  SelectiveProof.sliceSet words s.una_ord.val s.high_ord.val

/-- **A selective ACK is the specification's.** The window moves forward only, no packet that
    was acknowledged is forgotten, and no repair is added. -/
theorem selective_ack_spec {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {header : roce_selective.RoceSelectiveAckHeader} {sel : Option roce_selective.HostSelectiveRoceState}
    {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : SelectiveReaction}
    {r : image.RoceGenerator} {s : Record} {back}
    (run : SelectiveReacts node net packet (.ack header) sel pfc position g a out) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel packet.flow = ok (some s, back)) (domain : InDomain g r s a.key.time_ns) :
    ∃ s', out.selective = back (some s') ∧ s.una_ord.val ≤ s'.una_ord.val ∧ s'.high_ord = s.high_ord ∧
      (∀ x, (x < s.una_ord.val ∨ SelectiveSpec.mem x (inWindow s.acked s) = true) →
        x < s'.una_ord.val ∨ SelectiveSpec.mem x (inWindow s'.acked s') = true) ∧
      ∀ x, SelectiveSpec.mem x (inWindow s'.pending_repairs s') = true →
        SelectiveSpec.mem x (inWindow s.pending_repairs s) = true ∧ s'.una_ord.val ≤ x ∧
          SelectiveSpec.mem x (inWindow s'.acked s') = false := by
  obtain ⟨flow, r', w, back', res, r1, s', _, kind', found', react, _, stored, _⟩ := run
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have e := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨frozen, o, controller, u, r2, s2, drawn, took, _, _, lands⟩ := ack_reaches _ react _ rfl
  obtain ⟨_, _, _, part, _⟩ := lands _ rfl
  obtain ⟨_, _, _, took', _, _, spec⟩ := SelectiveProof.apply_selective_ack_refines (domain.1 _ _ _ drawn) domain.2.1 header
    a.key.time_ns domain.2.2.1 domain.2.2.2
  have e := same (took.symm.trans took')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨una, high, acked, repairs, _⟩ := spec
  have una' : s'.una_ord = s2.una_ord := congrArg (·.una_ord) part
  have high' : s'.high_ord = s2.high_ord := congrArg (·.high_ord) part
  have acked' : s'.acked = s2.acked := congrArg (·.acked) part
  have repairs' : s'.pending_repairs = s2.pending_repairs := congrArg (·.pending_repairs) part
  refine ⟨s', stored, by rw [una']; exact una, high'.trans high, ?_, ?_⟩ <;>
    simp only [inWindow, una', high', acked', repairs'] <;> assumption

/-- The update of a NACK names the packet that starts at its byte. -/
private theorem target_named {r : image.RoceGenerator} {s : Record} {target now : U64} :
    Holds (roce_selective.apply_selective_nack r s target now) fun v => ∀ u, v.1 = .Ok (some u) →
      u.target_ord.val = target.val / r.pacer.mtu_bytes.val := by
  unfold roce_selective.apply_selective_nack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact divided (by assumption))

/-- **A selective NACK is the specification's.** It moves no window and forgets no
    acknowledged packet, and it adds a repair of the packet that it names, and no other. -/
theorem selective_nack_spec {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {sel : Option roce_selective.HostSelectiveRoceState}
    {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : SelectiveReaction}
    {r : image.RoceGenerator} {s : Record} {back}
    (run : SelectiveReacts node net packet (.nack header) sel pfc position g a out) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel packet.flow = ok (some s, back)) (domain : InDomain g r s a.key.time_ns) :
    ∃ s', out.selective = back (some s') ∧ s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      ∀ x, SelectiveSpec.mem x (inWindow s'.pending_repairs s') = true →
        x = header.acknowledgment.val / r.pacer.mtu_bytes.val ∨ SelectiveSpec.mem x (inWindow s.pending_repairs s) = true := by
  obtain ⟨flow, r', w, back', res, r1, s', _, kind', found', react, _, stored, _⟩ := run
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have e := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨frozen, o, controller, u, r2, s2, drawn, took, _, _, lands⟩ := nack_reaches _ react _ rfl
  obtain ⟨_, _, _, part, _⟩ := lands _ rfl
  obtain ⟨_, _, _, took', _, _, una, high, acked, spec⟩ := SelectiveProof.apply_selective_nack_refines (domain.1 _ _ _ drawn)
    domain.2.1 header.acknowledgment a.key.time_ns domain.2.2.1 domain.2.2.2
  have e := same (took.symm.trans took')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have una' : s'.una_ord = s2.una_ord := congrArg (·.una_ord) part
  have high' : s'.high_ord = s2.high_ord := congrArg (·.high_ord) part
  have repairs' : s'.pending_repairs = s2.pending_repairs := congrArg (·.pending_repairs) part
  refine ⟨s', stored, una'.trans una, high'.trans high,
    (show s'.acked = s2.acked from congrArg (·.acked) part).trans acked, ?_⟩
  simp only [inWindow, una', high', repairs']
  rw [← target_named _ took u rfl]
  exact spec.2

/-- **The timer of a pair in the domain of the specification** runs if and only if data is in
    flight, so the premise `timed` of `selective_feedback` follows from it. -/
theorem Timed.of {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : Record}
    (valid : SelectiveProof.SenderInv g r s) : Timed r s := by
  obtain ⟨_, _, rto, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, active, _⟩ := valid
  exact ⟨rto, fun more => active.trans (and_iff_right more)⟩

end DispatchProof.HostArm
