import Proof.Dispatch.Lawful
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.FeedbackArrival
import Proof.Roce.HostFeedback
import Proof.Dcqcn.Feedback

/-! # What the scheduling theorems and the specification take from an arrival

`Answers.lawful` is the part of the results that this body owes. The state and the event
fix the step of each kind: `once` for RoCE feedback, `plain_once`, `feedback_once` and
`cnp_once`. `Reacts.spec` and `cnp_spec` say that the reactions are those of the RoCE
and the DCQCN specification. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model

/-- **What an arrival at a host owes the results**, if the protocol is a function. -/
theorem Model.Answers.lawful {R : NodeKind → Type} {image : SimulationImage (family R)} {replies : Replies R}
    {choice : Choice (family R)}
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer →
      replies k input a plan' timer' → plan = plan' ∧ timer = timer') :
    Lawful image choice (Answers image replies) where
  determinate := Answers.determinate (replies := replies) once
  keys := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩
    rw [call.result]
    simp [ObservationRecordsUseEventKey, answered, queued]
  channels := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, plan, _, call⟩, _⟩ c mem away
    rw [call.result] at mem
    replace mem : c ∈ emits a seq.val plan.ops := mem
    rw [← call.wires] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    refine absurd ?_ away
    change row.event.target.val = n.id
    rw [((call.joins.children row inside).here (by simp [call.remote])).1, call.owner]
  starts := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩
    refine ⟨fun h => absurd (call.remote.symm.trans h) (by simp),
      fun h => absurd (call.remote.symm.trans h) (by simp), fun _ _ => ?_, fun _ => carried_none fun c mem is => ?_⟩
    · rw [call.result, call.read]; rfl
    · rw [call.result] at mem
      replace mem : c ∈ emits a seq.val _ := mem
      rw [← call.wires] at mem
      obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
      exact call.joins.lane row inside is

namespace HostArm

open Completion SwitchArm

private theorem acknowledge_same {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {packet packet' : image.PacketDescriptor} {ack now stop : U64} {nack : Bool} (flow : packet.flow = packet'.flow)
    (id : packet.id = packet'.id) :
    scalar.qp.acknowledge g r packet ack nack now stop = scalar.qp.acknowledge g r packet' ack nack now stop := by
  unfold scalar.qp.acknowledge
  simp only [flow, id]

/-- The reaction reads only the identifier, the flow and the header of the packet. -/
private theorem feedback_same {g : image.FlowGeneratorState} {r : image.RoceGenerator} {node : event.NodeId}
    {a : Raw} {packet packet' : image.PacketDescriptor} {header : image.RoceAckHeader} {nack full : Bool} {stop : U64}
    (flow : packet.flow = packet'.flow) (id : packet.id = packet'.id) :
    scalar.qp.feedback g r node a packet header nack stop full =
      scalar.qp.feedback g r node a packet' header nack stop full := by
  unfold scalar.qp.feedback
  simp only [acknowledge_same flow id, flow]

theorem Reacts.once {node : event.NodeId} {stop : U64} {cls : U8} {packet packet' : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : Reaction} (flow : packet.flow = packet'.flow)
    (id : packet.id = packet'.id)
    (one : Reacts node stop cls packet header nack pfc position g a out)
    (two : Reacts node stop cls packet' header nack pfc position g a out') : out = out' := by
  obtain ⟨r, g1, g2, una, answer, kind, count, react, respond, link, over⟩ := one
  obtain ⟨r', g1', g2', una', answer', kind', count', react', respond', link', over'⟩ := two
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  obtain rfl : g1 = g1' := by simpa using count.symm.trans count'
  rw [feedback_same flow id] at react
  obtain ⟨⟨timers, rfl⟩, rfl, sender⟩ : (out.timers = out'.timers ∧ una = una') ∧ g2 = g2' ∧ out.sender = out'.sender := by
    simpa using react.symm.trans react'
  obtain rfl : answer = answer' := by simpa using respond.symm.trans respond'
  rw [sender] at link
  obtain ⟨pfc, gen⟩ : out.pfc = out'.pfc ∧ out.generator = out'.generator := by simpa using link.symm.trans link'
  cases out; cases out'; simp_all

/-- **The state and the event fix the step of RoCE feedback.** -/
theorem once {sent : Sent}
    {k input a plan plan' timer timer'} (one : roceReplies sent k input a plan timer)
    (two : roceReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, header, nack, cls, position, i, g, out, c, ms, _, came, kind, index, first, gen, priority, reacts, rfl, step, rfl, rfl⟩ := one
  obtain ⟨p', header', nack', cls', position', i', g', out', c', ms', _, came', kind', index', first', gen', priority',
    reacts', rfl, step', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  have kinds := kind.symm.trans kind'
  obtain ⟨rfl, rfl⟩ : header = header' ∧ nack = nack' := by
    cases nack <;> cases nack' <;> simp_all
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl : position = position' := by simpa using first.symm.trans first'
  obtain rfl := Option.some.inj (gen.symm.trans gen')
  obtain rfl : cls = cls' := by simpa using priority.symm.trans priority'
  obtain rfl := reacts.once rfl rfl reacts'
  obtain ⟨rfl, rfl⟩ := step.once step'
  exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of plain data.** -/
theorem plain_once {HPCC : Bool} {sent : Sent}
    {k input a plan plan' timer timer'} (one : plainReplies HPCC sent k input a plan timer)
    (two : plainReplies HPCC sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨flow, count, _, _, _, more, rfl, rfl⟩ := one
  obtain ⟨flow', count', _, _, _, more', rfl, rfl⟩ := two
  obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
  exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of plain feedback.** -/
theorem feedback_once {HPCC : Bool} {sent : Sent}
    {k input a plan plan' timer timer'} (one : feedbackReplies HPCC sent k input a plan timer)
    (two : feedbackReplies HPCC sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, i, count, rest, how, came, _, index, does, rfl, rfl⟩ := one
  obtain ⟨p', i', count', rest', how', came', _, index', does', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := Option.some.inj (index.symm.trans index')
  rcases does with ⟨position, g, first, gen, more, rfl, rfl⟩ | ⟨first, more, rfl, rfl⟩ <;>
    rcases does' with ⟨position', g', first', gen', more', rfl, rfl⟩ | ⟨first', more', rfl, rfl⟩
  · obtain rfl : position = position' := by simpa using first.symm.trans first'
    obtain rfl := Option.some.inj (gen.symm.trans gen')
    obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
    exact ⟨rfl, rfl⟩
  · exact absurd (first.symm.trans first') (by simp)
  · exact absurd (first.symm.trans first') (by simp)
  · obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
    exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of a CNP.** -/
theorem cnp_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : cnpReplies sent k input a plan timer)
    (two : cnpReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨_, p, i, position, g, out, _, came, _, index, first, gen, react, rfl, rfl⟩ := one
  obtain ⟨_, p', i', position', g', out', _, came', _, index', first', gen', react', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl : position = position' := by simpa using first.symm.trans first'
  obtain rfl := Option.some.inj (gen.symm.trans gen')
  obtain ⟨-, rfl⟩ : _ ∧ out = out' := by simpa using react.symm.trans react'
  exact ⟨rfl, rfl⟩

/-- **The reaction to a CNP is the one of the DCQCN specification**, for an admitted source. -/
theorem cnp_spec {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {d : image.DcqcnGenerator} {stop : U64} {trace : Option dcqcn.DcqcnTransitionRecord}
    (admitted : DcqcnProof.Admitted g d stop) (react : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) :
    DcqcnProof.FeedbackRefines a node flow g d (.Ok trace) g' := by
  obtain ⟨_, _, run, refines⟩ := DcqcnProof.feedback_refines a node flow g d admitted
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using react.symm.trans run
  exact refines

/-- **The reaction is the one of the RoCE specification.** `Reacted` is the change of the
    pair, `Acted` the change of its controller, and `Response` the input of the PFC machine.
    The premises are those of `host_feedback_refines`, and each speaks of the pair before the
    call. -/
theorem Reacts.spec {node : event.NodeId} {stop : U64} {cls : U8} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw} {out : Reaction}
    (run : Reacts a.target stop cls packet header nack pfc position g a out) (roce : g.kind = .Roce r)
    (ready : RoceProof.Ready r) (floor : RoceProof.floorOk g r) (maximum : RoceProof.variableOk r)
    (order : r.snd_una.val ≤ g.bytes_emitted.val) (bound : header.acknowledgment.val ≤ g.bytes_emitted.val)
    (room : g.feedback.arrivals.val < LeanGuard.Days.Roce.maxU64)
    (fits : RoceProof.feedbackFits g r header nack a.key.time_ns) :
    ∃ n x c d y j t,
      out.timers = RoceProof.changes g r header.acknowledgment nack a.key.time_ns t ∧
      RoceProof.Acted (RoceProof.note g n) r header a.key.time_ns x c d y ∧
      RoceProof.Reacted (RoceProof.note g n) (RoceProof.controlled r c) header nack a.key.time_ns stop d j out.sender t ∧
      n.val = g.feedback.arrivals.val + 1 ∧ j.feedback.arrivals = n ∧
      RoceProof.Response a (some (nack, header)) g j r out.sender
        (RoceProof.clockAnswer g r header nack a.key.time_ns stop) ∧
      ∃ answer, scalar.host.response nack header = ok answer ∧
        scalar.host.link_respond pfc a cls answer position j out.sender none = ok (none, out.pfc, out.generator) := by
  obtain ⟨r', g1, g2, una, answer, kind, count, react, respond, link, _⟩ := run
  obtain rfl : r = r' := by simpa using roce.symm.trans kind
  obtain ⟨n, before, x, c, d, y, j, s, t, count', inc, _, _, react', acted, reacted, arrivals, response⟩ :=
    RoceProof.host_feedback_refines g r packet header nack a stop false ready floor maximum order bound room fits
  obtain rfl : g1 = RoceProof.note g n := by simpa using count.symm.trans count'
  have same := react.symm.trans react'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨⟨timers, -⟩, rfl, rfl⟩ := same
  exact ⟨n, x, c, d, y, g2, t, timers, acted, reacted, inc, arrivals, response, answer, respond, link⟩

end HostArm

end DispatchProof
