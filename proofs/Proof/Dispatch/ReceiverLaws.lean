import Proof.Dispatch.RoceData
import Proof.Roce.Answer

/-! # What the scheduling theorems and the specifications take from a receiver

The state and event fix the step of RoCE data (`roce_data_once`).
`roce_data_spec` gives its effect according to the RoCE specification. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model

/-- The packet in service is fixed by the word that the model has of it. -/
theorem busy_once {b b' : Option event.PayloadId} {l : List Nat} (one : (b.map (·.val)).toList = l)
    (two : (b'.map (·.val)).toList = l) : b = b' := by
  subst one
  cases b <;> cases b' <;> simp at two
  · rfl
  · exact congrArg some (UScalar.eq_of_val_eq two.symm)

/-- **The state and the event fix the step of RoCE data.** -/
theorem roce_data_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : roceDataReplies sent k input a plan timer)
    (two : roceDataReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, rs, i, r, q, count, busy, arrival, answer, ready, record, total, next, sourced, wake, out, j, ms, c, _, came, kind, _,
    has, found, at', nodes, port, arrive, respond, carries, slot, rfl, starts, rfl, rfl⟩ := one
  obtain ⟨p', h', rs', i', r', q', count', busy', arrival', answer', ready', record', total', next', sourced', wake', out',
    j', ms', c', _, came', kind', _, has', found', at'', nodes', port', arrive', respond', carries', slot', rfl, starts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : h = h' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl : i = i' := by simpa using found.symm.trans found'
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  obtain rfl := busy_once port port'
  have same := arrive.symm.trans arrive'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have same := respond.symm.trans respond'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := Option.some.inj (slot.symm.trans slot')
  cases answer with
  | none =>
    obtain rfl : out = none := carries
    obtain rfl : out' = none := carries'
    obtain ⟨rfl, rfl⟩ := starts.once starts'
    exact ⟨rfl, rfl⟩
  | some answer =>
    obtain ⟨m, made, rfl⟩ := carries
    obtain ⟨m', made', rfl⟩ := carries'
    obtain rfl : m = m' := by simpa using made.symm.trans made'
    obtain ⟨rfl, rfl⟩ := starts.once starts'
    exact ⟨rfl, rfl⟩

/-- **The step of RoCE data is the one of the RoCE specification**, in any state of the receiver:
    `Accepted` is the receiver's reaction, `answered` its answer and the counters of the host,
    and `Returned` the packet that carries the answer. -/
theorem roce_data_spec {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : RustTime.image.PacketDescriptor} {header : RustTime.image.RoceDataHeader}
    {r r' : RustTime.image.RoceReceiverState} {arrival : scalar.qp.Arrival} {answer : Option scalar.qp.Feedback}
    {ready idle pending pending' : Bool} {record : mechanism_trace.MechanismTransitionRecord}
    {out : Option (RustTime.image.PacketDescriptor × Bool)} (data : packet.kind = .RoceData header)
    (arrive : scalar.qp.arrive r packet header a.key.time_ns = ok (.Ok arrival, r'))
    (respond : scalar.qp.answer node count a.key packet header r' arrival received next sourced idle pending =
      ok (.Ok (answer, ready, record), received', next', sourced', pending'))
    (carries : Carries packet header ready answer out) :
    RoceProof.Accepted r packet header a.key.time_ns arrival r' ∧
      ∃ id, RoceProof.answered node count a.key packet header r' arrival received next sourced idle pending id
          received' next' sourced' ∧
        answer = id.map (RoceProof.answerTo r' arrival packet.ecn_marked) ∧
        ready = RoceProof.ready (RoceProof.action arrival.action).sendsFeedback idle pending ∧
        pending' = (pending || ready) ∧
        ∀ f, answer = some f → ∃ reply, out = some (reply, ready) ∧ RoceProof.Returned packet header f reply := by
  have arrived := (RoceProof.arrival_accepted arrive).2
  have room : received.val < LeanGuard.Days.Roce.maxU64 := by
    by_contra full
    rw [RoceProof.answer_overflow node count a.key packet header r' arrival received next sourced idle pending
      (Nat.not_lt.mp full)] at respond
    simp at respond
  have capacity : (RoceProof.action arrival.action).sendsFeedback = true → RoceProof.space node count next sourced := by
    intro sends
    by_contra full
    obtain ⟨_, _, _, run, _⟩ := RoceProof.answer_exhausted node count a.key packet header r' arrival received next sourced
      idle pending data room sends full
    rw [run] at respond
    simp at respond
  obtain ⟨id, n, s, t, spec⟩ :=
    RoceProof.answer_refines node count a.key packet header r' arrival received next sourced idle pending data room capacity
  have same := respond.symm.trans spec.1
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := same
  refine ⟨arrived, id, spec, rfl, rfl, rfl, fun f eq => ?_⟩
  rw [eq] at carries
  obtain ⟨reply, made, rfl⟩ := carries
  refine ⟨reply, rfl, ?_⟩
  have built := RoceProof.reply_refines packet header f
  split at built
  · obtain ⟨_, made', returned⟩ := built
    obtain rfl : reply = _ := by simpa using made.symm.trans made'
    exact returned
  · rw [built] at made; simp at made

end DispatchProof.HostArm
