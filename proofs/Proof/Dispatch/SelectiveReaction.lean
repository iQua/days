import Proof.Selective.Repairs
import Proof.Dispatch.Recorded
import Proof.Dispatch.SelectiveTurn
import Proof.Dispatch.RoceFeedback

/-! # The reaction of a selective pair to its feedback

A selective pair has two records: one in its generator, and one in the host's table of selective senders. An ACK moves
`una_ord` over the packets that arrived, and a NACK asks for one packet again. Both may start the retransmission timer again.
`Steps` says what this keeps of the two records, how `una_ord` moves, and what happens to the timer. After that only the rate
controller changes, until `settle` looks at the pair's next turn. `ack_parts` and `nack_parts` say this of the shipped
functions, and that a call with a trace differs from one without only in the records of the trace. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The timer of a selective pair -/

/-- **What feedback does to the timer.** It keeps it, or it releases it and arms it again, or
    it releases it if there is one. -/
def Turns (now : U64) (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState)
    (released fresh : Option U64) : Prop :=
  (released = none ∧ fresh = none ∧ s'.active_timer_generation = s.active_timer_generation ∧
      r'.rto_deadline_ns = r.rto_deadline_ns) ∨
    (s.active_timer_generation.val ≠ 0 ∧ released = some r.rto_deadline_ns ∧ s'.active_timer_generation.val ≠ 0 ∧
      fresh = some r'.rto_deadline_ns ∧
      r'.rto_deadline_ns.val = min (now.val + r.rto_ns.val * 2 ^ s'.retry_count.val) U64.max) ∨
    (released = (if s.active_timer_generation.val ≠ 0 then some r.rto_deadline_ns else none) ∧
      s'.active_timer_generation.val = 0 ∧ fresh = none)

/-- What feedback keeps of the pair, with the rule of its timer. -/
structure Steps (now : U64) (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState)
    (released fresh : Option U64) : Prop where
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  rto : r'.rto_ns = r.rto_ns
  flow : s'.flow = s.flow
  high : s'.high_ord = s.high_ord
  una : s.una_ord.val ≤ s'.una_ord.val
  order : s.una_ord.val ≤ s.high_ord.val → s'.una_ord.val ≤ s'.high_ord.val
  timer : Timed r s → Timed r' s' ∧ Turns now r r' s s' released fresh

/-- The step does not depend on the rate controller of the first record. -/
theorem Steps.controlled {now : U64} {r r' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
    {released fresh : Option U64} {controller : dcqcn.DcqcnController}
    (steps : Steps now { r with controller } r' s s' released fresh) : Steps now r r' s s' released fresh :=
  ⟨steps.token, steps.mtu, steps.total, steps.rto, steps.flow, steps.high, steps.una, steps.order, steps.timer⟩

private theorem sum {E : Type} {x y v : U64} {o : Option U64} {e : E} {r : core.result.Result U64 E}
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) (some' : core.option.Option.ok_or o e = ok r)
    (sum : lift (U64.checked_add x y) = ok o) : v.val = x.val + y.val :=
  plus ((Completion.same sum).trans (present go some'))

/-- A new timer generation is not 0. -/
private theorem renumbered {E : Type} {x v : U64} {o : Option U64} {e : E} {r : core.result.Result U64 E}
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) (some' : core.option.Option.ok_or o e = ok r)
    (more : lift (U64.checked_add x 1#u64) = ok o) : v.val ≠ 0 := by
  have := sum go some' more
  have one : (1#u64 : U64).val = 1 := rfl
  omega

/-- `una_ord` rises to the acknowledged ordinal, or it stays. -/
private theorem raised {α : Type} {c una : U64} {m : Result (U64 × α)} {w : α} {v : U64 × α}
    (run : (if c > una then m else ok (una, w)) = ok v) (low : Holds m fun v => v.1 = c) : una.val ≤ v.1.val := by
  split at run
  · rename_i more
    have more : una.val < c.val := more
    rw [low _ run]; omega
  · cases Completion.same run; exact le_refl _

/-- `una_ord` stays below a limit that both ordinals are below. -/
private theorem closed {α : Type} {c una limit : U64} {m : Result (U64 × α)} {w : α} {v : U64 × α} (one : c.val ≤ limit.val)
    (two : una.val ≤ limit.val) (run : (if c > una then m else ok (una, w)) = ok v) (low : Holds m fun v => v.1 = c) :
    v.1.val ≤ limit.val := by
  split at run
  · rw [low _ run]; exact one
  · cases Completion.same run; exact two

/-- A legal ACK acknowledges only data that was sent. -/
private theorem legal_within {ack trigger base high : U64} {reorder : U32} :
    Holds (roce_selective.legal_ack_anchor ack trigger base high reorder) fun v => v = true → ack.val ≤ high.val := by
  unfold roce_selective.legal_ack_anchor
  follow
  all_goals first
    | (intro no; cases no)
    | (intro _; exact Nat.le_of_not_lt ‹¬ack > high›)

private theorem differs {x y z : U64} (run : x - y = ok z) : x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [run] at this
  exact this.2.1

private theorem summed {x y z : U64} (run : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [run] at this
  exact this.2.1

private theorem least {x y z : U64} (run : (if x < y then ok x else ok y) = ok z) : z.val ≤ x.val ∧ z.val ≤ y.val := by
  split at run <;> rename_i less <;> cases Completion.same run
  · exact ⟨le_refl _, Nat.le_of_lt less⟩
  · exact ⟨Nat.le_of_not_lt less, le_refl _⟩

/-- One step of the scan stays below its limit. -/
private theorem advances {limit cur avail word cap run adv next : U64} (left : limit - cur = ok avail)
    (cap' : (if avail < word then ok avail else ok word) = ok cap) (adv' : (if run < cap then ok run else ok cap) = ok adv)
    (next' : cur + adv = ok next) : next.val ≤ limit.val := by
  have := differs left; have := least cap'; have := least adv'; have := summed next'
  omega

/-- The scan for acknowledged packets stops at its limit. -/
private theorem closes_within {words : Slice U64} {base limit : U64} (order : base.val ≤ limit.val) :
    Holds (roce_selective.ring_close_prefix words base limit) fun v => v.1.val ≤ limit.val := by
  have loop : ∀ count, ∀ words cur done, cur.val ≤ limit.val →
      Holds (roce_selective.ring_close_prefix_loop words limit count cur done) fun v => v.1.val ≤ limit.val := by
    intro count
    refine roce_selective.ring_close_prefix_loop.fixpoint_induct limit count
      (fun loop => ∀ words cur done, cur.val ≤ limit.val → Holds (loop words cur done) fun v => v.1.val ≤ limit.val) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop ih words cur done order
      dsimp only
      follow
      all_goals first
        | exact order
        | exact ih _ _ _ order
        | (refine ih _ _ _ ?_
           apply advances <;> assumption)
  unfold roce_selective.ring_close_prefix
  follow
  · exact order
  · exact loop _ _ _ _ order

/-- **An ACK**, on the shipped `apply_selective_ack`. -/
private theorem acknowledged {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {header : roce_selective.RoceSelectiveAckHeader} {now : U64} :
    Holds (roce_selective.apply_selective_ack r s header now) fun v => ∀ u, v.1 = .Ok (some u) →
      Steps now r v.2.1 s v.2.2 u.superseded_deadline_ns u.armed_deadline_ns := by
  unfold roce_selective.apply_selective_ack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, id, fun timed => ⟨timed, .inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩)
    | cases eq
  all_goals
    have first' := raised ‹(if _ > s.una_ord then _ else ok (s.una_ord, _)) = ok _› (by follow; exact rfl)
    have second := raised ‹(if _ > _ then _ else ok (_, (_ : Slice U64), (_ : U32))) = ok _› (by follow; exact rfl)
    have up := first'.trans second
    have below : s.una_ord.val ≤ s.high_ord.val → _ := fun order =>
      closed (closes_within (closed (legal_within _ ‹roce_selective.legal_ack_anchor _ _ _ _ _ = ok _› (by assumption)) order
        ‹(if _ > s.una_ord then _ else ok (s.una_ord, _)) = ok _› (by follow; exact rfl)) _ ‹roce_selective.ring_close_prefix _ _ _ = ok _›)
        (closed (legal_within _ ‹roce_selective.legal_ack_anchor _ _ _ _ _ = ok _› (by assumption)) order
          ‹(if _ > s.una_ord then _ else ok (s.una_ord, _)) = ok _› (by follow; exact rfl))
        ‹(if _ > _ then _ else ok (_, (_ : Slice U64), (_ : U32))) = ok _› (by follow; exact rfl)
    have more : s.exhausted = false := by simpa using ‹¬s.exhausted = true›
    first
      | (have moved := ‹_ > s.una_ord›
         have old := branched ‹(if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none) = ok _›
         refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, up, below, fun timed => ?_⟩
         have runs := timed.2 more
         first
           | (rename_i o1 g1 r1 k1 c1 v1 b1 flies o2 g2 r2 k2 c2 v2 b2
              have flew : s.una_ord < s.high_ord := Nat.lt_of_le_of_lt up flies
              refine ⟨⟨timed.1, fun _ => ⟨fun _ => flies, fun _ => ?_⟩⟩,
                .inr (.inl ⟨runs.mpr flew, old.trans (ite_eq_left flew), ?_, rfl, ?_⟩)⟩
              · exact renumbered b1 k1 g1
              · exact renumbered b1 k1 g1
              · have due := sum b2 k2 g2
                have fits : v2.val ≤ U64.max := by scalar_tac
                change v2.val = min (now.val + r.rto_ns.val * 2 ^ (0 : Nat)) U64.max
                rw [pow_zero, Nat.mul_one, ← due, min_eq_left fits])
           | (have rests := ‹¬_ < s.high_ord›
              refine ⟨⟨timed.1, fun _ => ⟨fun on => absurd rfl on, fun flies => absurd flies rests⟩⟩, .inr (.inr ⟨old.trans ?_, rfl, rfl⟩)⟩
              by_cases flew : s.una_ord < s.high_ord
              · rw [ite_eq_left flew, ite_eq_left (runs.mpr flew)]
              · rw [ite_eq_right flew, ite_eq_right fun on => flew (runs.mp on)]))
      | (have still := ‹¬_ > s.una_ord›
         have stays := UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_lt still) up)
         refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, up, below, fun timed => ⟨⟨timed.1, fun open' => ?_⟩, .inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩
         dsimp only
         rw [stays]
         exact timed.2 open')

/-! ## A NACK -/

private theorem exhausted {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {now : U64} :
    Holds (roce_selective.exhaust_selective_sender r s true) fun v => ∀ o, v.1 = .Ok o →
      Steps now r v.2.1 s v.2.2 o none := by
  have loop : ∀ s : roce_selective.RoceSelectiveSenderState, ∀ i, Holds (roce_selective.exhaust_selective_sender_loop s i) fun v =>
      v.1 = s.flow ∧ v.2.2.2.1 = s.una_ord ∧ v.2.2.2.2.1 = s.high_ord ∧ v.2.2.2.2.2.2.2.2.1 = s.active_timer_generation := by
    refine roce_selective.exhaust_selective_sender_loop.fixpoint_induct
      (fun loop => ∀ s : roce_selective.RoceSelectiveSenderState, ∀ i, Holds (loop s i) fun v =>
        v.1 = s.flow ∧ v.2.2.2.1 = s.una_ord ∧ v.2.2.2.2.1 = s.high_ord ∧
          v.2.2.2.2.2.2.2.2.1 = s.active_timer_generation) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop ih s i
      dsimp only
      follow
      · exact ih _ _
      · exact ⟨rfl, rfl, rfl, rfl⟩
  unfold roce_selective.exhaust_selective_sender
  simp only [ite_true]
  follow
  all_goals intro o eq
  all_goals first
    | (cases eq; done)
    | cases eq
  obtain ⟨flow, una, high, active⟩ := loop _ _ _ ‹roce_selective.exhaust_selective_sender_loop s _ = ok _›
  have old := branched ‹(if (_ != 0#u64) = true then ok (r, some r.rto_deadline_ns) else ok (r, none)) = ok _›
  rw [active] at old
  rw [old]
  refine ⟨?_, ?_, ?_, ?_, flow, high, by rw [una], by rw [una, high]; exact id, fun timed => ⟨⟨?_, fun off => by cases off⟩, .inr (.inr ⟨?_, rfl, rfl⟩)⟩⟩
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> exact timed.1
  · by_cases off : s.active_timer_generation = 0#u64
    · have none' : ¬ s.active_timer_generation.val ≠ 0 := fun on => on (by rw [off]; rfl)
      rw [ite_eq_right (by simp [off]), ite_eq_right none']
    · have some' : s.active_timer_generation.val ≠ 0 := fun eq => off (UScalar.eq_of_val_eq eq)
      rw [ite_eq_left (bne_iff_ne.mpr off), ite_eq_left some']

private theorem refused {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {target now : U64} :
    Holds (roce_selective.apply_selective_nack r s target now) fun v => ∀ u, v.1 = .Ok (some u) →
      Steps now r v.2.1 s v.2.2 u.superseded_deadline_ns u.armed_deadline_ns := by
  unfold roce_selective.apply_selective_nack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, id, fun timed => ⟨timed, .inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩)
    | cases eq
  all_goals first
    | exact exhausted _ ‹roce_selective.exhaust_selective_sender r s true = ok _› _ (went (by assumption))
    | (have more : s.exhausted = false := by simpa using ‹¬s.exhausted = true›
       have old := branched ‹(if (s.active_timer_generation != 0#u64) = true then ok (some r.rto_deadline_ns) else ok none) = ok _›
       have low := ‹¬_ ≥ s.high_ord›
       have above := ‹¬_ < s.una_ord›
       have flew : s.una_ord.val < s.high_ord.val := Nat.lt_of_le_of_lt (Nat.le_of_not_lt above) (Nat.lt_of_not_le low)
       rename_i o1 g1 r1 k1 c1 v1 b1 v2 b2
       refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, id, fun timed => ⟨⟨timed.1, fun _ => ⟨fun _ => flew, fun _ => ?_⟩⟩,
         .inr (.inl ⟨(timed.2 more).mpr flew, old.trans (ite_eq_left ?_), ?_, rfl, ?_⟩)⟩⟩
       · exact renumbered b1 k1 g1
       · exact bne_iff_ne.mpr fun eq => (timed.2 more).mpr flew (by rw [eq]; rfl)
       · exact renumbered b1 k1 g1
       · obtain ⟨_, due, exactTime⟩ := SelectiveProof.selective_deadline_refines now r.rto_ns s.retry_count timed.1
         cases Completion.same (due.symm.trans b2)
         exact exactTime)

/-! ## The end of the pair -/

private theorem multiplied {x y z : U64} (run : x * y = ok z) : z.val = x.val * y.val := by
  have value := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = ok z from run] at value
  simp only [Result.match.ok] at value
  exact value.2.1

/-- **The acknowledgment that ends the pair.** If the last byte is acknowledged now and was not
    before, then all packets are acknowledged, and the pair was not given up. -/
private theorem ends_over {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {header : roce_selective.RoceSelectiveAckHeader} {now : U64} :
    Holds (roce_selective.apply_selective_ack r s header now) fun v => ∀ u, v.1 = .Ok (some u) →
      u.old_snd_una < r.pacer.total_bytes → v.2.1.snd_una ≥ r.pacer.total_bytes → Received v.2.1 v.2.2 ∧ v.2.2.exhausted = false := by
  unfold roce_selective.apply_selective_ack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | (cases eq; intro less more; exact absurd (Nat.lt_of_lt_of_le less more) (lt_irrefl _))
    | cases eq
  all_goals
    intro _ more
    have open' : s.exhausted = false := by simpa using ‹¬s.exhausted = true›
    refine ⟨?_, open'⟩
    have value := ‹roce_selective.frontier_bytes _ _ _ = ok _›
    unfold roce_selective.frontier_bytes at value
    obtain ⟨n, count, value⟩ := bound value
    refine received_iff.mpr ⟨n, count, ?_⟩
    by_contra short
    rw [ite_eq_right (by exact short)] at value
    have starts := ordinal_starts count (not_le.mp short)
    exact absurd (by rw [multiplied value]; exact starts) (Nat.not_lt.mpr more)

/-! ## The whole reaction -/

/-- **What one feedback packet does to the pair**: the first record `r` and the second record `s` become `r'` and `s'`. If the
    pair ends, the receiver has every packet, and the pair was not given up. -/
structure Fed (now : U64) (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState)
    (res : scalar.selective.SelectiveFeedbackResult) (g' : image.FlowGeneratorState) (r' : image.RoceGenerator)
    (s' : roce_selective.RoceSelectiveSenderState) : Prop where
  kind : g'.kind = .Roce r'
  settles : Settles (Received r' s') True g g'
  steps : Steps now r r' s s' res.timers.superseded_ns res.timers.timer_ns
  ends : res.completed_stage ≠ none → Received r' s' ∧ s'.exhausted = false

private theorem silent {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} :
    scalar.selective.snapshot false g r s = ok none := rfl

/-- What a property of all results says about one. -/
private theorem seen {α : Type} {P : α → Prop} {m : Result α} {v : α} (run : m = ok v) (holds : Holds m P) : P v := holds _ run

/-- A step that takes the record of the pair and gives it back. -/
private theorem halted {b : Bool} {s : roce_selective.RoceSelectiveSenderState} {v : roce_selective.RoceSelectiveSenderState × Bool}
    (run : (if b then ok (s, true) else ok (s, s.exhausted)) = ok v) : v.1 = s := by
  split at run <;> (cases Completion.same run; rfl)

/-- The test of the echo gives back the two records of the pair. -/
local macro "echoes" run:ident : tactic => `(tactic| (
  split at $run:ident
  · obtain ⟨_, _, $run:ident⟩ := bound $run
    split at $run:ident
    · cases Completion.same $run; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, inner, $run:ident⟩ := bound $run
      split at inner
      · cases Completion.same inner; cases Completion.same $run; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, inner⟩ := bound inner
        cases Completion.same inner; cases Completion.same $run; exact ⟨rfl, rfl⟩
  · cases Completion.same $run; exact ⟨rfl, rfl⟩))

variable {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
  {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {cls : U8} {stop : U64} {stage full : Bool}
  {res : scalar.selective.SelectiveFeedbackResult} {ctrl ctrl' : Option nscc.NsccSender}

/-- The first step, the rate controller `d` after it, and `settle` make the whole reaction. -/
private theorem fed {g1 : image.FlowGeneratorState} {r1 : image.RoceGenerator} {s1 : roce_selective.RoceSelectiveSenderState}
    {c d : dcqcn.DcqcnController} {ctrl ctrl' : Option nscc.NsccSender} {now : U64} {tick : Option U64}
    (noted : g1.flow = g.flow ∧ g1.bytes_emitted = g.bytes_emitted ∧ g1.next_emission = g.next_emission)
    (steps : Steps now { r with controller := c } r1 s s1 res.timers.superseded_ns res.timers.timer_ns)
    (settle : scalar.selective.settle g1 { r1 with controller := d } s1 ctrl now stop = ok (.Ok tick, g', r', ctrl'))
    (ends : res.completed_stage ≠ none → Received r1 s1 ∧ s1.exhausted = false) : Fed now g r s res g' r' s1 := by
  obtain ⟨_, armed, rfl, kind, S⟩ := selective_settles settle
  have more : ∀ d' p, Received { r1 with controller := d', pacer_armed := p } s1 ↔ Received r1 s1 := fun _ _ => Iff.rfl
  exact ⟨kind, ⟨S.flow.trans noted.1, S.bytes.trans noted.2.1, fun over => S.done over, fun idle => (S.just idle).imp_right fun old => by
      unfold Idle at old ⊢; rw [noted.2.2] at old; exact old, fun _ => trivial⟩,
    ⟨steps.token, steps.mtu, steps.total, steps.rto, steps.flow, steps.high, steps.una, steps.order, steps.timer⟩, ends⟩

set_option maxHeartbeats 1800000 in
/-- **An ACK**, on the shipped `feedback_ack`. -/
theorem ack_parts (kind : (∃ h, packet.kind = .RoceSelectiveAck h) ∨ ∃ h, packet.kind = .RoceNsccAck h)
    (run : scalar.selective.feedback_ack g r s ctrl node a packet cls stop stage full = ok (.Ok res, g', r', s', ctrl')) :
    scalar.selective.feedback_ack g r s ctrl node a packet cls stop stage false =
        ok (.Ok { res with dcqcn := none, record := none }, g', r', s', ctrl') ∧
      ctrl'.isSome = ctrl.isSome ∧ Fed a.key.time_ns g r s res g' r' s' := by
  unfold scalar.selective.feedback_ack at run ⊢
  obtain ⟨⟨r0, g1⟩, note, run⟩ := bound run
  rw [note, bind_ok]
  cases r0 with
  | Err e => simp at run
  | Ok _ =>
  have noted : g1.flow = g.flow ∧ g1.bytes_emitted = g.bytes_emitted ∧ g1.next_emission = g.next_emission := by
    obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
    exact ⟨rfl, rfl, rfl⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  rw [silent, bind_ok]
  obtain ⟨b, whole, run⟩ := bound run
  rw [whole, bind_ok]
  obtain ⟨⟨s0, frozen⟩, pick, run⟩ := bound run
  rw [pick, bind_ok]
  obtain rfl : s = s0 := (halted pick).symm
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨o, c⟩, drawn, run⟩ := bound run
  rw [drawn, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨gained, sum, run⟩ := bound run
  rw [sum, bind_ok]
  rcases kind with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [k] at run ⊢
  case' inl =>
    cases ctrl
    case some => cases same run
    dsimp only at run ⊢
  case' inr =>
    cases ctrl
    case none => cases same run
    dsimp only at run ⊢
    obtain ⟨header, read, run⟩ := bound run
    rw [read, bind_ok]
    obtain ⟨prior, lookup, run⟩ := bound run
    rw [lookup, bind_ok]
  all_goals
    obtain ⟨⟨r1, q1, s1⟩, took, run⟩ := bound run
    rw [took, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases r1 with
    | Err e => cases same run
    | Ok o1 =>
    cases o1 with
    | none => cases same run
    | some u =>
    dsimp only [uncurry] at run ⊢
    have steps := acknowledged _ took u rfl
    have over := ends_over _ took u rfl
    dsimp only at steps over
    first
      | (obtain ⟨⟨q2, s2, froze⟩, p1, run⟩ := bound run
         rw [p1, bind_ok]
         obtain ⟨rfl, rfl⟩ : q1 = q2 ∧ s1 = s2 :=
           seen (P := fun v => q1 = v.1 ∧ s1 = v.2.1) p1 (by follow <;> exact ⟨rfl, rfl⟩))
      | (obtain ⟨next, ack, run⟩ := bound run
         rw [ack, bind_ok]
         obtain ⟨⟨q2, froze⟩, p1, run⟩ := bound run
         rw [p1, bind_ok]
         obtain rfl : q1 = q2 := seen (P := fun v => q1 = v.1) p1 (by follow <;> rfl))
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨q3, advance1⟩, p2, run⟩ := bound run
    rw [p2, bind_ok]
    obtain ⟨d1, rfl⟩ : ∃ d, q3 = { q1 with controller := d } :=
      seen (P := fun v => ∃ d, v.1 = { q1 with controller := d }) p2 (by follow <;> exact ⟨_, rfl⟩)
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨q4, s4, cut⟩, p3, run⟩ := bound run
    rw [p3, bind_ok]
    obtain ⟨rfl, rfl⟩ : q4 = { q1 with controller := d1 } ∧ s1 = s4 := by
      echoes p3
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨q5, advance2⟩, p4, run⟩ := bound run
    rw [p4, bind_ok]
    obtain ⟨d2, rfl⟩ : ∃ d, q5 = { q1 with controller := d } :=
      seen (P := fun v => ∃ d, v.1 = { q1 with controller := d }) p4 (by follow <;> exact ⟨_, rfl⟩)
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨q6, row⟩, p5, run⟩ := bound run
    obtain rfl : q6 = { q1 with controller := d2 } :=
      seen (P := fun v => v.1 = { q1 with controller := d2 }) p5 (by follow <;> rfl)
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨r2, g2, q7, c2⟩, settle, run⟩ := bound run
    rw [settle, bind_ok]
    cases r2 with
    | Err e => simp at run
    | Ok tick =>
    simp only [bind_ok, uncurry] at run ⊢
    first
      | (obtain ⟨⟨g3, q8, s5, ended⟩, p6, run⟩ := bound run
         guard_hyp ended : Option (U64 × U64 × U64)
         rw [p6, bind_ok]
         dsimp only [uncurry] at run ⊢
         have pacer : q7.snd_una = q1.snd_una := by obtain ⟨_, _, rfl, _⟩ := selective_settles settle; rfl
         obtain ⟨rfl, rfl, rfl, last⟩ : g2 = g3 ∧ q7 = q8 ∧ s1 = s5 ∧
             (ended ≠ none → u.old_snd_una < r.pacer.total_bytes ∧ q7.snd_una ≥ r.pacer.total_bytes) := by
           split at p6
           · obtain ⟨⟨g4, pacer, s6, o⟩, inner, p6⟩ := bound p6
             split at inner
             · split at inner
               · obtain ⟨_, _, inner⟩ := bound inner
                 obtain ⟨⟨first, _⟩, sent, inner⟩ := bound inner
                 obtain rfl : s1.first_send_time_ns = first := by split at sent <;> cases same sent <;> first | rfl | assumption
                 cases same inner; cases same p6
                 exact ⟨rfl, rfl, rfl, fun _ => ⟨by assumption, by assumption⟩⟩
               · cases same inner; cases same p6; exact ⟨rfl, rfl, rfl, fun no => absurd rfl no⟩
             · cases same inner; cases same p6; exact ⟨rfl, rfl, rfl, fun no => absurd rfl no⟩
           · cases same p6; exact ⟨rfl, rfl, rfl, fun no => absurd rfl no⟩
         have shape : (none : Option nscc.NsccSender).isSome = false := rfl)
      | (obtain ⟨⟨g3, q8, s5, ended, back⟩, p6, run⟩ := bound run
         rw [p6, bind_ok]
         dsimp only [uncurry] at run ⊢
         have pacer : q7.snd_una = q1.snd_una := by obtain ⟨_, _, rfl, _⟩ := selective_settles settle; rfl
         obtain ⟨rfl, rfl, rfl, shape, last⟩ : g2 = g3 ∧ q7 = q8 ∧ s1 = s5 ∧ back.isSome = true ∧
             (ended ≠ none → u.old_snd_una < r.pacer.total_bytes ∧ q7.snd_una ≥ r.pacer.total_bytes) := by
           split at p6
           · obtain ⟨⟨g4, pacer, s6, o, c4⟩, inner, p6⟩ := bound p6
             split at inner
             · split at inner
               · obtain ⟨_, _, inner⟩ := bound inner
                 obtain ⟨⟨first, _, c5⟩, sent, inner⟩ := bound inner
                 obtain ⟨rfl, some'⟩ : s1.first_send_time_ns = first ∧ c5.isSome = true := by
                   split at sent <;> cases same sent <;> exact ⟨by first | rfl | assumption, rfl⟩
                 cases same inner; cases same p6
                 exact ⟨rfl, rfl, rfl, some', fun _ => ⟨by assumption, by assumption⟩⟩
               · cases same inner; cases same p6; exact ⟨rfl, rfl, rfl, rfl, fun no => absurd rfl no⟩
             · cases same inner; cases same p6; exact ⟨rfl, rfl, rfl, rfl, fun no => absurd rfl no⟩
           · cases same p6; exact ⟨rfl, rfl, rfl, rfl, fun no => absurd rfl no⟩)
    cases before
    case' some =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
    all_goals
      cases same run
      exact ⟨rfl, shape, fed noted steps settle fun some' => over (last some').1 (by rw [← pacer]; exact (last some').2)⟩

/-- **A NACK**, on the shipped `feedback_nack`. It ends no pair. -/
theorem nack_parts {header : image.RoceSelectiveNackHeader}
    (run : scalar.selective.feedback_nack g r s ctrl node a packet header cls stop full = ok (.Ok res, g', r', s', ctrl')) :
    scalar.selective.feedback_nack g r s ctrl node a packet header cls stop false =
        ok (.Ok { res with dcqcn := none, record := none }, g', r', s', ctrl') ∧
      ctrl'.isSome = ctrl.isSome ∧ Fed a.key.time_ns g r s res g' r' s' := by
  unfold scalar.selective.feedback_nack at run ⊢
  obtain ⟨⟨r0, g1⟩, note, run⟩ := bound run
  rw [note, bind_ok]
  cases r0 with
  | Err e => simp at run
  | Ok _ =>
  have noted : g1.flow = g.flow ∧ g1.bytes_emitted = g.bytes_emitted ∧ g1.next_emission = g.next_emission := by
    obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
    exact ⟨rfl, rfl, rfl⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  rw [silent, bind_ok]
  obtain ⟨b, whole, run⟩ := bound run
  rw [whole, bind_ok]
  obtain ⟨⟨s0, frozen⟩, pick, run⟩ := bound run
  rw [pick, bind_ok]
  obtain rfl : s = s0 := (halted pick).symm
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨o, c⟩, drawn, run⟩ := bound run
  rw [drawn, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨gained, sum, run⟩ := bound run
  rw [sum, bind_ok]
  obtain ⟨⟨r1, q1, s1⟩, took, run⟩ := bound run
  rw [took, bind_ok]
  dsimp only [uncurry] at run ⊢
  cases r1 with
  | Err e => cases same run
  | Ok o1 =>
  cases o1 with
  | none => cases same run
  | some u =>
  dsimp only [uncurry] at run ⊢
  have steps := refused _ took u rfl
  dsimp only at steps
  obtain ⟨⟨c1, put⟩, nacked, run⟩ := bound run
  rw [nacked, bind_ok]
  dsimp only [uncurry] at run ⊢
  have shape : ∀ c', (put c').isSome = ctrl.isSome := by
    cases ctrl with
    | none => cases same nacked; exact fun _ => rfl
    | some _ =>
      unfold scalar.selective.nacked at nacked
      dsimp only at nacked
      split at nacked
      · obtain ⟨_, _, nacked⟩ := bound nacked
        cases same nacked; exact fun _ => rfl
      · cases same nacked; exact fun _ => rfl
  obtain ⟨⟨dc1, s2, advance1, froze⟩, p1, run⟩ := bound run
  rw [p1, bind_ok]
  obtain rfl : s1 = s2 := seen (P := fun v => s1 = v.2.1) p1 (by follow <;> rfl)
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨s3, cut⟩, p2, run⟩ := bound run
  rw [p2, bind_ok]
  obtain rfl : s1 = s3 := seen (P := fun v => s1 = v.1) p2 (by follow <;> rfl)
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨dc2, advance2⟩, p3, run⟩ := bound run
  rw [p3, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨packet1, row⟩, p4, run⟩ := bound run
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨r2, g2, q6, c2⟩, settle, run⟩ := bound run
  rw [settle, bind_ok]
  cases r2 with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok, uncurry] at run ⊢
  cases before
  case' some =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
  all_goals
    cases same run
    exact ⟨rfl, shape _, fed noted steps settle fun some' => absurd rfl some'⟩

end DispatchProof.HostArm
