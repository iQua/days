import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.HpccData
import Proof.Dispatch.ReceiverLaws
import Proof.Hpcc.Host

/-! # What the scheduling theorems and the specification take from HPCC at a host

The state and the event fix the step of HPCC data (`hpcc_data_once`) and that of HPCC
feedback (`hpcc_feedback_once`). `hpcc_data_spec` says what the receiver does with data that
arrives in order. `HpccReacts.spec` says that a live pair applies the HPCC controller of the
specification to the hops that its feedback brought. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model
open Completion SwitchArm HpccProof Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## Data -/

/-- **The state and the event fix the step of HPCC data.** -/
theorem hpcc_data_once {sent : Sent} {carried : Carried}
    {k input a plan plan' timer timer'} (one : hpccDataReplies sent carried k input a plan timer)
    (two : hpccDataReplies sent carried k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, rs, i, r, q, count, busy, step, total, next, sourced, wake, hops, j, ms, c, _, came, kind, has, found, at', nodes,
    port, run, brings, slot, rfl, starts, rfl, rfl⟩ := one
  obtain ⟨p', h', rs', i', r', q', count', busy', step', total', next', sourced', wake', hops', j', ms', c', _, came', kind', has',
    found', at'', nodes', port', run', brings', slot', rfl, starts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : h = h' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl : i = i' := by simpa using found.symm.trans found'
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  obtain rfl := busy_once port port'
  obtain rfl := Option.some.inj (brings.symm.trans brings')
  have same := run.symm.trans run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := Option.some.inj (slot.symm.trans slot')
  obtain ⟨rfl, rfl⟩ := starts.once starts'
  exact ⟨rfl, rfl⟩

/-- **HPCC data that arrives in order** moves the receiver by its bytes, and an answer is an
    ACK of all bytes so far, with the send time and the CE bit of the data. -/
theorem hpcc_data_spec {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : RustTime.image.PacketDescriptor} {header : hpcc.HpccDataHeader} {r r' : RustTime.image.RoceReceiverState}
    {step : scalar.hpcc.ReceiverStep} {idle pending pending' : Bool} (data : packet.kind = .HpccData header)
    (payload : 0 < header.payload_bytes.val) (wire : header.payload_bytes.val ≤ packet.size_bytes.val)
    (order : header.psn = r.expected_psn) (bound : header.psn.val + header.payload_bytes.val ≤ r.total_bytes.val)
    (room : r.packets_since_ack.val < U64.max) (counts : received.val < U64.max)
    (ids : ∃ id n s, scalar.hpcc.allocate node count next sourced = ok (.Ok id, n, s))
    (run : scalar.hpcc.receive_data node count r packet header a.key.time_ns received next sourced idle pending =
      ok (.Ok step, r', received', next', sourced', pending')) :
    r'.expected_psn.val = r.expected_psn.val + header.payload_bytes.val ∧
      step.advance.val = header.payload_bytes.val ∧ received'.val = received.val + 1 ∧
      ∀ reply, step.feedback = some reply → reply.size_bytes = r.ack_size_bytes ∧ reply.ecn_marked = false ∧
        reply.kind = .HpccAck ⟨r'.expected_psn, header.sent_time_ns, header.payload_bytes, packet.ecn_marked⟩ := by
  obtain ⟨_, _, _, _, _, _, run', spec⟩ := receive_data_in_order_refines node count r packet header a.key.time_ns received
    next sourced idle pending payload wire order bound data room counts ids
  have same := run.symm.trans run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  exact spec

/-! ## Feedback -/

/-- The controller's part of the pair. -/
def controls (q : hpcc.HpccGenerator) : hpcc.HpccControlState where
  window_bytes := q.window_bytes
  reference_window_bytes := q.reference_window_bytes
  current_rate_bps := q.current_rate_bps
  last_update_seq := q.last_update_seq
  smoothed_u_q32 := q.smoothed_u_q32
  inc_stage := q.inc_stage

private theorem named_same {now stop : U64} {q : hpcc.HpccGenerator} {packet packet' : image.PacketDescriptor}
    {nack : Bool} {g : image.FlowGeneratorState} {history : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {links : Slice (event.LinkId × U64)} {hops : Slice hpcc.HpccIntHop} {header : image.RoceAckHeader}
    (flow : packet.flow = packet'.flow) (id : packet.id = packet'.id) :
    scalar.hpcc.feedback g q history links hops packet header nack now stop =
      scalar.hpcc.feedback g q history links hops packet' header nack now stop := by
  unfold scalar.hpcc.feedback scalar.hpcc.feedback_control
  simp only [flow, id]

theorem HpccReacts.once {node : event.NodeId} {net : image.SimulationImage} {packet packet' : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : HpccReaction} (flow : packet.flow = packet'.flow)
    (id : packet.id = packet'.id) (one : HpccReacts node net packet header nack hops pfc position g a out)
    (two : HpccReacts node net packet' header nack hops pfc position g a out') : out = out' := by
  obtain ⟨f, links, q, g1, history, back, h1, look, wires, kind, note, find, react, leaves, over⟩ := one
  obtain ⟨f', links', q', g1', history', back', h1', look', wires', kind', note', find', react', leaves', over'⟩ := two
  rw [flow] at look find
  obtain rfl : f = f' := by simpa using look.symm.trans look'
  obtain rfl : links = links' := by simpa using wires.symm.trans wires'
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  obtain rfl : g1 = g1' := by simpa using note.symm.trans note'
  have same := find.symm.trans find'
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  rw [named_same flow id] at react
  obtain ⟨timers, generator, sender, rfl⟩ : out.timers = out'.timers ∧ out.generator = out'.generator ∧
      out.sender = out'.sender ∧ h1 = h1' := by simpa using react.symm.trans react'
  rw [generator, sender] at leaves
  have pfcs : out.pfc = out'.pfc := by simpa using leaves.symm.trans leaves'
  cases out; cases out'; simp_all

/-- **The state and the event fix the step of HPCC feedback.** -/
theorem hpcc_feedback_once {sent : Sent} {carried : Carried}
    {k input a plan plan' timer timer'} (one : hpccReplies sent carried k input a plan timer)
    (two : hpccReplies sent carried k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, header, nack, hops, position, i, g, out, c, ms, _, came, kind, brings, index, first, gen, reacts, rfl, step, rfl, rfl⟩ := one
  obtain ⟨p', header', nack', hops', position', i', g', out', c', ms', _, came', kind', brings', index', first', gen', reacts', rfl,
    step', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  have kinds := kind.symm.trans kind'
  obtain ⟨rfl, rfl⟩ : header = header' ∧ nack = nack' := by
    cases nack <;> cases nack' <;> simp_all
  obtain rfl := Option.some.inj (brings.symm.trans brings')
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl : position = position' := by simpa using first.symm.trans first'
  obtain rfl := Option.some.inj (gen.symm.trans gen')
  obtain rfl := reacts.once rfl rfl reacts'
  obtain ⟨rfl, rfl⟩ := step.once step'
  exact ⟨rfl, rfl⟩

private theorem advance_controls {sent ack now : U64} {q : hpcc.HpccGenerator} {flow : event.FlowId} {nack : Bool} :
    Holds (scalar.hpcc.feedback_advance sent q flow ack nack now) fun v =>
      controls v.2 = controls q ∧ v.2.config = q.config ∧ v.2.pacer.total_bytes = q.pacer.total_bytes := by
  unfold scalar.hpcc.feedback_advance
  unwind
  all_goals exact ⟨rfl, rfl, rfl⟩

private theorem repace_controls {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} :
    Holds (scalar.hpcc.restart_pacer g q now stop) fun v =>
      controls v.2.2 = controls q ∧ v.2.2.next_psn = q.next_psn ∧ v.2.2.snd_una = q.snd_una := by
  rintro ⟨_, _, _⟩ run
  obtain ⟨_, _, _, _, rfl, rfl, _⟩ := HpccProof.restart_kept run
  exact ⟨rfl, rfl, rfl⟩

private theorem resume_controls {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} {moved : Bool} :
    Holds (scalar.hpcc.feedback_resume g q moved now stop) fun v =>
      controls v.2.2 = controls q ∧ v.2.2.next_psn = q.next_psn ∧ v.2.2.snd_una = q.snd_una := by
  unfold scalar.hpcc.feedback_resume
  unwind
  all_goals first
    | exact repace_controls
    | exact ⟨rfl, rfl, rfl⟩

/-- **A live pair applies the controller of the HPCC specification** to the hops that the
    feedback brought, with its own history. The pair has a valid configuration, and it still has
    unacknowledged data after the feedback. -/
theorem HpccReacts.spec {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {a : Raw} {out : HpccReaction}
    (run : HpccReacts node net packet header nack hops pfc position g a out) (hpcc : g.kind = .Hpcc q)
    (valid : HpccSpec.validConfig (cfgOf q.config) = true) (before : q.snd_una.val < q.pacer.total_bytes.val)
    (after : out.sender.snd_una.val < q.pacer.total_bytes.val) :
    ∃ flow links history history' back samples,
      scalar.image_flow net packet.flow = ok (.Ok flow) ∧
      scalar.host.switch_links net (alloc.vec.Vec.deref flow.route) = ok (.Ok links) ∧
      scalar.host.hpcc_history pfc packet.flow = ok (some history, back) ∧
      HpccSpec.reconstructSamples (links.val.map fun p => (p.1.val, p.2.val)) (hops.val.map hopOf) = some samples ∧
      HpccSpec.onAck (cfgOf q.config) (stateOf (controls q) history.val) header.acknowledgment.val
        out.sender.next_psn.val samples = some (stateOf (controls out.sender) history'.val) ∧
      scalar.host.unpark (back (some history')) (!parks out.generator out.sender) flow.priority position = ok out.pfc := by
  obtain ⟨flow, links, q0, g1, history, back, history', look, wires, kind, note, find, run, leaves, _⟩ := run
  obtain rfl : q = q0 := by simpa using hpcc.symm.trans kind
  unfold scalar.hpcc.feedback at run
  split at run
  · cases same run
  obtain ⟨⟨r, q1⟩, advance, run⟩ := bound run
  obtain ⟨keep, config, total⟩ := advance_controls _ advance
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok v =>
  obtain ⟨moved, released, fresh⟩ := v
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, q2, h2⟩, control, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, g2, q3⟩, resume, run⟩ := bound run
  obtain ⟨keep', next, una⟩ := resume_controls _ resume
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok tick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨g3, _, run⟩ := bound run
  have eq := same run
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨-, -, sender, rfl⟩ := eq
  dsimp only at keep config total keep' next una
  obtain ⟨r', q2', h2', control', spec⟩ := feedback_control_refines q1 history (alloc.vec.Vec.deref links)
    (alloc.vec.Vec.deref hops) packet header.acknowledgment q.snd_una (config ▸ valid)
  have eq := control.symm.trans control'
  simp only [ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  rw [← sender, una] at after
  have una2 : q2.snd_una = q1.snd_una := by
    split at spec
    · rw [spec.2.1]
    · split at spec
      · cases spec
      · split at spec
        · cases spec
        · exact spec.2.2.2.2.2
  rw [una2] at after
  rw [ite_eq_right (by rw [total]; omega)] at spec
  split at spec
  · cases spec
  · rename_i samples found
    split at spec
    · cases spec
    · rename_i s' applied
      obtain ⟨-, result, -, -, next2, -⟩ := spec
      refine ⟨flow, links, history, h2, back, samples, look, wires, find, by simpa [alloc.vec.Vec.deref] using found, ?_, leaves⟩
      rw [← sender, next, next2, ← config, keep', ← keep]
      exact applied.trans (congrArg some result.symm)

end DispatchProof.HostArm
