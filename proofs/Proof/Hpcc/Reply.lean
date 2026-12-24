import Proof.Hpcc.Timeout

/-!
# An ACK or a NACK at an HPCC sender

`hpcc::feedback` is `Sender.reply` of the specification. It covers every ACK and NACK that the host accepts: new bytes, a duplicate,
the ACK that ends the flow, and a late reply to a finished flow.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event
open CardProof (ran)
open HpccSpec (Flow Sender)

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- The telemetry that a reply carries, as the samples of the specification. -/
def samplesOf (links : Slice (LinkId × U64)) (hops : Slice hpcc.HpccIntHop) : Option (List HpccSpec.LinkSample) :=
  HpccSpec.reconstructSamples (links.val.map fun p => (p.1.val, p.2.val)) (hops.val.map hopOf)

theorem samples_length {links hops samples} (h : samplesOf links hops = some samples) : samples.length = links.val.length := by
  unfold samplesOf HpccSpec.reconstructSamples at h
  split at h
  · cases h
  · rename_i len
    simp only at h
    split at h
    · cases h
      simp only [List.length_map, ne_eq, not_not] at len
      simp [List.length_zip, len]
    · cases h

/-- The sender after the first part of a reply. -/
def acknowledged (f : Flow) (now ack : Nat) (nack : Bool) (s : Sender) : Sender :=
  if s.fresh ack nack then s.advance f now ack nack else s

/-- The timeout that a reply ends, and the one that it sets. -/
def replaced (f : Flow) (now ack : Nat) (nack : Bool) (s : Sender) : Option Nat × Option Nat :=
  if s.fresh ack nack then (s.deadline, (s.advance f now ack nack).deadline) else (none, none)

/-- What the first two parts of a reply leave as it was. -/
def Steady (q q' : hpcc.HpccGenerator) : Prop :=
  q' = { q with
    window_bytes := q'.window_bytes, reference_window_bytes := q'.reference_window_bytes, current_rate_bps := q'.current_rate_bps
    last_update_seq := q'.last_update_seq, smoothed_u_q32 := q'.smoothed_u_q32, inc_stage := q'.inc_stage
    next_psn := q'.next_psn, snd_una := q'.snd_una, rto_deadline_ns := q'.rto_deadline_ns }

/-- `hpcc::feedback_advance` -/
theorem advance_spec {flow : FlowId} {ack now : U64} {nack : Bool} {superseded timer : Option U64}
    (run : scalar.hpcc.feedback_advance g.bytes_emitted q flow ack nack now = ok (.Ok (superseded, timer), q')) :
    senderOf g q' history = acknowledged (flowOf q) now.val ack.val nack (senderOf g q history) ∧ Steady q q' ∧
      (superseded.map (·.val), timer.map (·.val)) = replaced (flowOf q) now.val ack.val nack (senderOf g q history) ∧
      (Quiet g q → Quiet g q') := by
  unfold scalar.hpcc.feedback_advance at run
  have test : (if ack > q.snd_una then ok true else if nack = true then ok (decide (ack = q.snd_una)) else ok false) =
      ok ((senderOf g q history).fresh ack.val nack) := by
    unfold Sender.fresh
    rw [show (senderOf g q history).una = q.snd_una.val from rfl]
    by_cases more : q.snd_una.val < ack.val
    · rw [ite_eq_left (show ack > q.snd_una from more)]; simp [more]
    · rw [ite_eq_right (show ¬ack > q.snd_una from more)]
      cases nack <;> simp [more, UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  obtain ⟨b, asked, run⟩ := ran run
  obtain rfl := CardProof.same (asked.symm.trans test)
  unfold acknowledged replaced
  by_cases fresh : (senderOf g q history).fresh ack.val nack = true
  swap
  · rw [ite_eq_right fresh] at run ⊢
    rw [ite_eq_right fresh]
    cases CardProof.same run
    exact ⟨rfl, rfl, rfl, fun quiet => quiet⟩
  rw [ite_eq_left fresh] at run ⊢
  rw [ite_eq_left fresh]
  obtain ⟨una, large, run⟩ := ran run
  obtain ⟨high, larger, run⟩ := ran run
  obtain ⟨next, pick, run⟩ := ran run
  have una_ : una.val = max q.snd_una.val ack.val := by cases CardProof.same large; exact core.cmp.impls.OrdU64.max_val _ _
  have high_ : high.val = max q.next_psn.val una.val := by cases CardProof.same larger; exact core.cmp.impls.OrdU64.max_val _ _
  have next_ : next.val = if nack then una.val else max q.next_psn.val una.val := by
    cases nack
    · rw [← CardProof.same pick, high_]; rfl
    · rw [← CardProof.same pick]; rfl
  have deadline : ((senderOf g q history).advance (flowOf q) now.val ack.val nack).deadline =
      if q.rto_ns.val ≠ 0 ∧ una.val < g.bytes_emitted.val then some (now.val + q.rto_ns.val) else none := by rw [una_]; rfl
  have state : ∀ {due : U64}, (q.rto_ns.val ≠ 0 ∧ una.val < g.bytes_emitted.val → due.val = now.val + q.rto_ns.val) →
      senderOf g { q with next_psn := next, snd_una := una, rto_deadline_ns := due } history =
        (senderOf g q history).advance (flowOf q) now.val ack.val nack := by
    intro due right
    have : (senderOf g { q with next_psn := next, snd_una := una, rto_deadline_ns := due } history).deadline =
        ((senderOf g q history).advance (flowOf q) now.val ack.val nack).deadline := by
      rw [deadline]
      simp only [senderOf]
      split
      · rename_i on; rw [right on]
      · rfl
    simp only [Sender.advance] at this ⊢
    rw [← this]
    simp only [senderOf, ← una_, next_]
    rfl
  by_cases off : q.rto_ns = 0#u64
  · rw [ite_eq_left off] at run
    have off : q.rto_ns.val = 0 := by rw [off]; rfl
    cases CardProof.same run
    refine ⟨state fun on => absurd off on.1, rfl, ?_, fun quiet _ => quiet (by simp [off])⟩
    rw [deadline, ite_eq_right (by simp [off])]
    simp [senderOf, off]
  rw [ite_eq_right off] at run
  have on : q.rto_ns.val ≠ 0 := fun zero => off (UScalar.eq_of_val_eq zero)
  obtain ⟨old, was, run⟩ := ran run
  have old_ : old.map (·.val) = (senderOf g q history).deadline := by
    simp only [senderOf, on, ne_eq, not_false_eq_true, true_and]
    split at was <;> rename_i more <;> cases CardProof.same was
    · rw [ite_eq_left (show q.snd_una.val < g.bytes_emitted.val from more)]; rfl
    · rw [ite_eq_right (show ¬q.snd_una.val < g.bytes_emitted.val from more)]; rfl
  split at run <;> rename_i more
  · have more : una.val < g.bytes_emitted.val := more
    sum run as due value
    cases CardProof.same run
    refine ⟨state fun _ => value, rfl, ?_, fun _ idle => absurd ⟨on, more⟩ idle⟩
    rw [deadline, ite_eq_left ⟨on, more⟩, ← value, ← old_]
    rfl
  · have more : ¬una.val < g.bytes_emitted.val := more
    cases CardProof.same run
    refine ⟨state fun open_ => absurd open_.2 more, rfl, ?_, fun _ _ => rfl⟩
    rw [deadline, ite_eq_right fun open_ => more open_.2, ← old_]
    rfl

theorem present {α E : Type} {o : Option α} {e : E} {v : α} (run : core.option.Option.ok_or o e = ok (.Ok v)) : o = some v := by
  cases o with
  | none => cases CardProof.same run
  | some x => cases CardProof.same run; rfl

/-- `hpcc::feedback_control`: the controller reads the telemetry, unless the flow is finished. -/
theorem control_spec {links : Slice (LinkId × U64)} {int : Slice hpcc.HpccIntHop} {packet : PacketDescriptor} {ack before : U64}
    {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry} (flow : (flowOf q).Valid) (order : before.val ≤ q.snd_una.val)
    (run : scalar.hpcc.feedback_control q history links int packet ack before = ok (.Ok (), q', history')) :
    ∃ samples, (¬(flowOf q).total ≤ q.snd_una.val → samplesOf links int = some samples) ∧
      (senderOf g q history.val).learn (flowOf q) ack.val samples = some (senderOf g q' history'.val) ∧
      Steady q q' ∧ q'.next_psn = q.next_psn ∧ q'.snd_una = q.snd_una ∧ q'.rto_deadline_ns = q.rto_deadline_ns := by
  unfold scalar.hpcc.feedback_control at run
  have finished : ∀ {out}, (ok ((core.result.Result.Ok () : core.result.Result Unit scalar.ExecutionError), q, history) = out) →
      out = ok (.Ok (), q', history') → (flowOf q).total ≤ q.snd_una.val → ∃ samples,
        (¬(flowOf q).total ≤ q.snd_una.val → samplesOf links int = some samples) ∧
        (senderOf g q history.val).learn (flowOf q) ack.val samples = some (senderOf g q' history'.val) ∧
        Steady q q' ∧ q'.next_psn = q.next_psn ∧ q'.snd_una = q.snd_una ∧ q'.rto_deadline_ns = q.rto_deadline_ns := by
    rintro _ rfl run over
    cases CardProof.same run
    exact ⟨[], fun h => absurd over h, ite_eq_left over, rfl, rfl, rfl, rfl⟩
  split at run
  · rename_i over
    have over : (flowOf q).total ≤ before.val := over
    exact finished rfl run (over.trans order)
  split at run
  · rename_i over
    exact finished rfl run over
  rename_i more
  have more : ¬(flowOf q).total ≤ q.snd_una.val := more
  obtain ⟨o, read, run⟩ := ran run
  obtain ⟨o', read', value⟩ := reconstruct_samples_refines links int
  obtain rfl := CardProof.same (read.symm.trans read')
  obtain ⟨res, made, run⟩ := ran run
  pass run as v
  rw [present made] at value
  obtain ⟨st, state, run⟩ := ran run
  have state := CardProof.same state
  obtain ⟨⟨o1, h1⟩, step, run⟩ := ran run
  obtain ⟨o2, h2, step', value'⟩ := on_ack_refines q.config st history ack q.next_psn (alloc.vec.Vec.deref v) flow.control
  cases CardProof.same (step.symm.trans step')
  obtain ⟨res, made, run⟩ := ran run
  pass run as st'
  rw [present made] at value'
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]] at value'
  obtain ⟨q2, put, run⟩ := ran run
  have put := CardProof.same put
  cases CardProof.same run
  subst put state
  refine ⟨v.val.map sampleOf, fun _ => value.symm, ?_, rfl, rfl, rfl, rfl⟩
  unfold Sender.learn
  rw [ite_eq_right (by exact more)]
  have value' : HpccSpec.onAck (flowOf q).control (controlOf q history.val) ack.val q.next_psn.val (v.val.map sampleOf) =
      some (stateOf st' history'.val) := value'.symm
  show (HpccSpec.onAck (flowOf q).control (controlOf q history.val) ack.val q.next_psn.val _).map _ = _
  rw [value']
  rfl

/-- **What a reply does.** `samples` is its telemetry. It is read unless the flow is finished. -/
structure Replies (now stop : U64) (header : RoceAckHeader) (nack : Bool) (links : Slice (LinkId × U64)) (int : Slice hpcc.HpccIntHop)
    (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) (out : scalar.hpcc.FeedbackTimers)
    (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) (history' : List hpcc.HpccHistoryEntry)
    (samples : List HpccSpec.LinkSample) : Prop where
  bound : header.acknowledgment.val ≤ g.bytes_emitted.val
  read : ¬(flowOf q).total ≤ max q.snd_una.val header.acknowledgment.val → samplesOf links int = some samples
  state : (senderOf g q history).reply (flowOf q) now.val stop.val header.acknowledgment.val nack samples =
    some (senderOf g' q' history')
  timeouts : (out.superseded_ns.map (·.val), out.timer_ns.map (·.val)) =
    replaced (flowOf q) now.val header.acknowledgment.val nack (senderOf g q history)
  tick : out.tick_ns.map (·.val) = (senderOf g q history).pacer.scheduled (senderOf g' q' history').pacer
  una : out.snd_una_before = q.snd_una
  moved : Moved g q g' q'

/-- **`hpcc::feedback` is `Sender.reply`**, and the sender stands. `mark`: the reply names the end of a packet, because the receiver
takes only whole packets. The controller goes on with the path of the telemetry, which is `hops` long if the path `links` of the flow
is. -/
theorem feedback_spec {links : Slice (LinkId × U64)} {int : Slice hpcc.HpccIntHop} {packet : PacketDescriptor} {header : RoceAckHeader}
    {nack : Bool} {now stop : U64} {out : scalar.hpcc.FeedbackTimers} {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry}
    (stands : Stands hops g q history.val) (mark : (flowOf q).edge header.acknowledgment.val)
    (run : scalar.hpcc.feedback g q history links int packet header nack now stop = ok (.Ok out, g', q', history')) :
    ∃ samples n, Stands n g' q' history'.val ∧ (links.val.length = hops → n = hops) ∧
      Replies now stop header nack links int g q history.val out g' q' history'.val samples := by
  unfold scalar.hpcc.feedback at run
  split at run
  · cases CardProof.same run
  rename_i small
  have small : header.acknowledgment.val ≤ g.bytes_emitted.val := Nat.le_of_not_lt small
  obtain ⟨⟨res, q₁⟩, one, run⟩ := ran run
  pass run as both
  obtain ⟨superseded, timer⟩ := both
  obtain ⟨⟨res, q₂, h₂⟩, two, run⟩ := ran run
  pass run as u
  obtain ⟨⟨res, g₃, q₃⟩, three, run⟩ := ran run
  pass run as tick
  cases CardProof.same run
  obtain ⟨first, steady₁, timeouts, quiet₁⟩ := advance_spec (g := g) (history := history.val) one
  have una₁ : q₁.snd_una.val = max q.snd_una.val header.acknowledgment.val := by
    change (senderOf g q₁ history.val).una = _
    rw [first, acknowledged]
    split
    · rfl
    · rename_i old
      simp only [Sender.fresh, Bool.or_eq_true, not_or, decide_eq_true_eq] at old
      change q.snd_una.val = _
      have := old.1
      change ¬q.snd_una.val < _ at this
      omega
  have cfg₁ : flowOf q₁ = flowOf q := by rw [steady₁]; rfl
  obtain ⟨samples, read, learn, steady₂, next₂, una₂, dead₂⟩ :=
    control_spec (g := g) (by rw [cfg₁]; exact stands.flow) (by omega) two
  rw [cfg₁, una₁] at read
  rw [cfg₁, first] at learn
  have cfg₂ : flowOf q₂ = flowOf q := by rw [steady₂]; exact cfg₁
  have pacer : (senderOf g q₂ history'.val).pacer = (senderOf g q history.val).pacer := by
    simp only [senderOf, show q₂.pacer_armed = q.pacer_armed by rw [steady₂, steady₁]]
  have total : (flowOf q).total ≤ HpccSpec.maxU64 := U64.le_max _
  have moved : (acknowledged (flowOf q) now.val header.acknowledgment.val nack (senderOf g q history.val)).Valid (flowOf q) hops := by
    unfold acknowledged
    split
    · exact stands.valid.advanced nack small
    · exact stands.valid
  obtain ⟨n, valid, path⟩ := HpccSpec.learn_valid stands.flow moved total learn
  have reply : (senderOf g q history.val).reply (flowOf q) now.val stop.val header.acknowledgment.val nack samples =
      some ((senderOf g q₂ history'.val).settle (flowOf q) now.val now.val stop.val) := by
    unfold Sender.reply
    rw [show (if (senderOf g q history.val).fresh header.acknowledgment.val nack = true then _ else _) =
      acknowledged (flowOf q) now.val header.acknowledgment.val nack (senderOf g q history.val) from rfl, learn]
    rfl
  have whole : (senderOf g q₂ history'.val).Whole (flowOf q) :=
    (stands.whole.replied stands.valid mark small reply).same rfl rfl rfl rfl
  obtain ⟨stands', after, timer', settled⟩ := Stands.settled (g₁ := g) (q₁ := q₂) (history := history'.val) (hops := n)
    (by rw [cfg₂]; exact stands.flow) (by rw [cfg₂]; exact valid) (by rw [cfg₂]; exact whole) (fun more => by
      rw [show q₂.pacer_armed = q.pacer_armed by rw [steady₂, steady₁]]
      refine stands.live ?_
      rw [una₂, una₁, show q₂.pacer = q.pacer by rw [steady₂, steady₁]] at more
      omega) three
  refine ⟨samples, n, stands', fun long => path fun more => ?_, ⟨small, read, ?_, timeouts, ?_, rfl, ⟨?_, ?_, settled.departure, fun quiet idle => ?_⟩⟩⟩
  · have una : (acknowledged (flowOf q) now.val header.acknowledgment.val nack (senderOf g q history.val)).una =
        max q.snd_una.val header.acknowledgment.val := by rw [← first]; exact una₁
    rw [una] at more
    rw [samples_length (read more), long]
  · rw [reply, after, cfg₂]
  · rw [timer', pacer]
  · rw [settled.sender, steady₂, steady₁]
  · rw [settled.generator]
  · rw [settled.sender] at idle ⊢
    rw [settled.generator] at idle
    change q₂.rto_deadline_ns.val = 0
    rw [dead₂]
    refine quiet₁ quiet ?_
    rw [← una₂, show q₁.rto_ns = q₂.rto_ns by rw [steady₂]]
    exact idle

end HpccProof
