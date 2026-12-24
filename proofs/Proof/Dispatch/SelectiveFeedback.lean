import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.Quiet

/-! # The reaction of a selective pair to its feedback

`SelectiveReacts` is the step on the shipped code. The pair has a second record in the host's
table of selective senders. An ACK moves `una_ord` over the packets that arrived, and a NACK
asks for one packet again. Both may start the retransmission timer again. `SelectiveReacted`
says what the pair keeps, how `una_ord` moves, and what happens to the timer. -/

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
      fresh = some r'.rto_deadline_ns ∧ r'.rto_deadline_ns.val = now.val + r.rto_ns.val) ∨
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

private theorem chosen {α : Type} {c : Prop} [Decidable c] {x y z : α} (run : (if c then ok x else ok y) = ok z) :
    z = if c then x else y := by
  split at run <;> (cases Completion.same run; simp [*])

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
    | (intro no; cases no; done)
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
         have old := chosen ‹(if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none) = ok _›
         refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, up, below, fun timed => ?_⟩
         have runs := timed.2 more
         first
           | (rename_i o1 g1 r1 k1 c1 v1 b1 flies o2 g2 r2 k2 c2 v2 b2
              have flew : s.una_ord < s.high_ord := Nat.lt_of_le_of_lt up flies
              refine ⟨⟨timed.1, fun _ => ⟨fun _ => flies, fun _ => ?_⟩⟩,
                .inr (.inl ⟨runs.mpr flew, old.trans (ite_eq_left flew), ?_, rfl, ?_⟩)⟩
              · exact renumbered b1 k1 g1
              · exact renumbered b1 k1 g1
              · exact sum b2 k2 g2)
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
  have old := chosen ‹(if (_ != 0#u64) = true then ok (r, some r.rto_deadline_ns) else ok (r, none)) = ok _›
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
       have old := chosen ‹(if (s.active_timer_generation != 0#u64) = true then ok (some r.rto_deadline_ns) else ok none) = ok _›
       have low := ‹¬_ ≥ s.high_ord›
       have above := ‹¬_ < s.una_ord›
       have flew : s.una_ord.val < s.high_ord.val := Nat.lt_of_le_of_lt (Nat.le_of_not_lt above) (Nat.lt_of_not_le low)
       rename_i o1 g1 r1 k1 c1 v1 b1 o2 g2 r2 k2 c2 v2 b2
       refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, id, fun timed => ⟨⟨timed.1, fun _ => ⟨fun _ => flew, fun _ => ?_⟩⟩,
         .inr (.inl ⟨(timed.2 more).mpr flew, old.trans (ite_eq_left ?_), ?_, rfl, ?_⟩)⟩⟩
       · exact renumbered b1 k1 g1
       · exact bne_iff_ne.mpr fun eq => (timed.2 more).mpr flew (by rw [eq]; rfl)
       · exact renumbered b1 k1 g1
       · exact sum b2 k2 g2)

/-! ## The trace -/

/-- The result without its records. -/
def bare (res : scalar.selective.SelectiveFeedbackResult) : scalar.selective.SelectiveFeedbackResult :=
  { res with dcqcn := none, record := none }

/-- Walks through a call with a trace and the same call without one. -/
macro "silently" : tactic => `(tactic| (
  repeat' first
    | refine Partnered.pure ?_
    | exact Partnered.fail
    | refine Partnered.back fun _ => ?_
    | refine Partnered.same fun _ _ => ?_
    | refine Partnered.pair ?_
    | refine Partnered.choice (fun _ => ?_) (fun _ => ?_)
    | refine Partnered.noted (γ := image.RoceGenerator) (δ := image.PacketDescriptor) (by follow <;> exact ⟨rfl, rfl⟩) fun _ => ?_
    | refine Partnered.noted' (γ := image.PacketDescriptor) (by follow <;> rfl) fun _ => ?_
    | refine Partnered.skip fun _ _ => ?_
    | refine Partnered.pair' ?_
    | split
  all_goals
    refine ⟨rfl, fun res eq => ?_⟩
    first
      | (cases eq; rfl)
      | (cases eq; done)))

/-- **An ACK does the same with and without a trace.** -/
theorem ack_quiet {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : roce_selective.RoceSelectiveAckHeader}
    {cls : U8} {stop : U64} {stage full : Bool} :
    Partnered (scalar.selective.feedback_ack g r s node a packet header cls stop stage full)
      (scalar.selective.feedback_ack g r s node a packet header cls stop stage false) fun v v' =>
        v'.2 = v.2 ∧ ∀ res, v.1 = .Ok res → v'.1 = .Ok (bare res) := by
  unfold scalar.selective.feedback_ack
  have silent : ∀ g r s, scalar.selective.snapshot false g r s = ok none := fun _ _ _ => rfl
  simp only [silent, bind_ok, Bool.false_eq_true, ite_false]
  silently

/-- **A NACK does the same with and without a trace.** -/
theorem nack_quiet {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader}
    {cls : U8} {stop : U64} {full : Bool} :
    Partnered (scalar.selective.feedback_nack g r s node a packet header cls stop full)
      (scalar.selective.feedback_nack g r s node a packet header cls stop false) fun v v' =>
        v'.2 = v.2 ∧ ∀ res, v.1 = .Ok res → v'.1 = .Ok (bare res) := by
  unfold scalar.selective.feedback_nack
  have silent : ∀ g r s, scalar.selective.snapshot false g r s = ok none := fun _ _ _ => rfl
  simp only [silent, bind_ok, Bool.false_eq_true, ite_false]
  silently

/-! ## The steps after the first one -/

/-- What the later steps keep of the first record: its token, its sizes, its timer and its cumulative
    acknowledgment. -/
def clockOf (r : image.RoceGenerator) : event.PayloadId × U64 × U64 × U64 × U64 × U64 :=
  (r.pacing_timer_payload, r.pacer.mtu_bytes, r.pacer.total_bytes, r.rto_ns, r.rto_deadline_ns, r.snd_una)

/-- What the later steps keep of the second record: all but the time of the first send. -/
def partOf (s : roce_selective.RoceSelectiveSenderState) : roce_selective.RoceSelectiveSenderState :=
  { s with first_send_time_ns := none }

/-- All packets of the pair are acknowledged. -/
def Over (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) : Prop :=
  ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ n.val ≤ s.una_ord.val

theorem Over.of {r r' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
    (clock : clockOf r' = clockOf r) (part : partOf s' = partOf s) : Over r' s' ↔ Over r s := by
  simp only [clockOf, Prod.mk.injEq] at clock
  unfold Over
  rw [clock.2.1, clock.2.2.1, show s'.una_ord = s.una_ord from congrArg (·.una_ord) part]

/-- A packet of the flow starts before its end. -/
theorem ordinal_starts {mtu total n : U64} (run : roce_selective.total_packets mtu total = ok n) {ord : Nat}
    (inside : ord < n.val) : ord * mtu.val < total.val := by
  unfold roce_selective.total_packets core.num.U64.div_ceil UScalar.div_ceil at run
  split at run
  · simp at run
  · rename_i some'
    rw [← same run] at inside
    simp only [UScalar.ofNatCore_val_eq] at inside
    by_contra past
    refine absurd ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero some')).mpr ?_) (Nat.not_le.mpr inside)
    rw [Nat.mul_comm]; exact Nat.not_lt.mp past

private theorem multiplied {x y z : U64} (run : x * y = ok z) : z.val = x.val * y.val := by
  have value := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = ok z from run] at value
  simp only [Result.match.ok] at value
  exact value.2.1

/-- **The acknowledgment that ends the pair.** If the last byte is acknowledged now and was not
    before, then all packets are acknowledged, and the pair was not given up. -/
theorem ends_over {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {header : roce_selective.RoceSelectiveAckHeader} {now : U64} :
    Holds (roce_selective.apply_selective_ack r s header now) fun v => ∀ u, v.1 = .Ok (some u) →
      u.old_snd_una < r.pacer.total_bytes → v.2.1.snd_una ≥ r.pacer.total_bytes → Over v.2.1 v.2.2 ∧ v.2.2.exhausted = false := by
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
    refine ⟨n, count, ?_⟩
    by_contra short
    rw [if_neg (by exact short)] at value
    have starts := ordinal_starts count (not_le.mp short)
    exact absurd (by rw [multiplied value]; exact starts) (Nat.not_lt.mpr more)

/-- The generator after the pair was settled. -/
structure Settles (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState)
    (g' : image.FlowGeneratorState) : Prop where
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  done : Over r s → Idle g'
  just : Idle g' → Over r s ∨ Idle g

/-- The record of a settled pair is written afterwards. -/
theorem Settles.renewed {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {kind : image.FlowGeneratorKind} (settles : Settles g r s g') :
    Settles g r s { g' with kind } := ⟨settles.flow, settles.bytes, settles.done, settles.just⟩

private theorem Holds.step {α β : Type} {P : β → Prop} {Q : α → Prop} {m : Result α} {k : α → Result β} (first : Holds m Q)
    (h : ∀ v, m = ok v → Q v → Holds (k v) P) : Holds (m >>= k) P :=
  Holds.bind fun v eq => h v eq (first v eq)

private theorem armed_busy {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} :
    Holds (roce_selective.selective_armed_status r s) fun status => status ≠ .Finished := by
  unfold roce_selective.selective_armed_status
  follow
  all_goals simp

private theorem settles_pair {g0 g : image.FlowGeneratorState} {r0 r : image.RoceGenerator}
    {s0 s : roce_selective.RoceSelectiveSenderState} {parked : image.GeneratorStatus} (stays : Stays g0 g)
    (clock : clockOf r = clockOf r0) (part : partOf s = partOf s0) (rests : parked = .Finished → Idle g) :
    Holds (scalar.selective.settle_selective_sender g r s parked) (Settles g0 r0 s0) := by
  unfold scalar.selective.settle_selective_sender
  refine Holds.bind fun status settled => Holds.bind fun _ _ => Holds.pure ?_
  suffices (Over r s → status = .Finished) ∧ (status = .Finished → Over r s ∨ parked = .Finished) from
    ⟨stays.flow, stays.bytes, fun over => this.1 ((Over.of clock part).mpr over),
      fun idle => (this.2 idle).imp (Over.of clock part).mp fun over => stays.idle (rests over)⟩
  unfold roce_selective.settled_selective_status at settled
  obtain ⟨b, complete, settled⟩ := bound settled
  unfold roce_selective.is_complete at complete
  obtain ⟨n, count, complete⟩ := bound complete
  have complete := same complete
  split at settled
  · rename_i yes
    cases same settled
    rw [yes, decide_eq_true_eq] at complete
    exact ⟨fun _ => rfl, fun _ => .inl ⟨n, count, complete⟩⟩
  · rename_i no
    have more : ¬ Over r s := by
      rintro ⟨n', count', le⟩
      cases same (count.symm.trans count')
      exact no (complete ▸ decide_eq_true le)
    refine ⟨fun over => absurd over more, fun over => .inr ?_⟩
    split at settled
    · exact absurd over (armed_busy _ settled)
    · split at settled
      · cases same settled; cases over
      · cases same settled; exact over

private theorem halts {g g' : image.FlowGeneratorState} (flow : g'.flow = g.flow)
    (bytes : g'.bytes_emitted = g.bytes_emitted) (status : g'.next_emission.status = .Stopped) : Stays g g' :=
  ⟨flow, bytes, fun idle => by unfold Idle at idle; rw [status] at idle; cases idle⟩

private theorem repaces {g0 g : image.FlowGeneratorState} {r0 r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {now stop : U64} {fed : Bool}
    (stays : Stays g0 g) (clock : clockOf r = clockOf r0) :
    Holds (scalar.selective.restart_selective_pacer g r s now stop fed) fun v =>
      Stays g0 v.2.1 ∧ clockOf v.2.2 = clockOf r0 := by
  unfold scalar.selective.restart_selective_pacer
  follow
  all_goals first
    | exact ⟨stays.trans ⟨rfl, rfl, id⟩, clock⟩
    | exact ⟨stays.trans (halts rfl rfl rfl), clock⟩

private theorem rechecks {g0 g : image.FlowGeneratorState} {r0 r : image.RoceGenerator} {now stop : U64}
    (stays : Stays g0 g) (clock : clockOf r = clockOf r0) :
    Holds (scalar.recheck_window_park_due g r now stop) fun v => Stays g0 v.2.1 ∧ clockOf v.2.2 = clockOf r0 := by
  unfold scalar.recheck_window_park_due
  follow
  all_goals first
    | exact ⟨stays, clock⟩
    | exact ⟨stays.trans (halts rfl rfl rfl), clock⟩

/-- What the second part of the reaction leaves, from the state `g`, `r`, `s` in which the
    first part left the pair. -/
def Lands (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState)
    (released fresh : Option U64)
    (v : core.result.Result scalar.selective.SelectiveFeedbackResult scalar.ExecutionError × image.FlowGeneratorState ×
      image.RoceGenerator × roce_selective.RoceSelectiveSenderState) : Prop :=
  ∀ res, v.1 = .Ok res → Settles g r s v.2.1 ∧ (∃ r', v.2.1.kind = .Roce r' ∧ clockOf r' = clockOf r) ∧
    clockOf v.2.2.1 = clockOf r ∧ partOf v.2.2.2 = partOf s ∧
    res.timers.superseded_ns = released ∧ res.timers.timer_ns = fresh

private theorem noted {g : image.FlowGeneratorState} {node : event.NodeId} :
    Holds (scalar.qp.note_feedback g node) fun v => Stays g v.2 := by
  unfold scalar.qp.note_feedback
  follow
  all_goals exact ⟨rfl, rfl, id⟩

/-- **What the reaction leaves**: `apply`, the step of the pair, leads to `r1` and `s1`, and the
    rest keeps them. A stage is complete only in the case `ended`. -/
def Reaches {β : Type} (ended : β → image.RoceGenerator → Prop) (apply : image.RoceGenerator → roce_selective.RoceSelectiveSenderState →
      Result (core.result.Result (Option β) Unit × image.RoceGenerator × roce_selective.RoceSelectiveSenderState))
    (now : U64) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : roce_selective.RoceSelectiveSenderState)
    (v : core.result.Result scalar.selective.SelectiveFeedbackResult scalar.ExecutionError × image.FlowGeneratorState ×
      image.RoceGenerator × roce_selective.RoceSelectiveSenderState) : Prop :=
  ∀ res, v.1 = .Ok res → ∃ frozen o controller u r1 s1,
    scalar.dcqcn_materialize r.controller frozen now = ok (o, controller) ∧
    apply { r with controller } s = ok (.Ok (some u), r1, s1) ∧
    Steps now r r1 s s1 res.timers.superseded_ns res.timers.timer_ns ∧ (res.completed_stage ≠ none → ended u r1) ∧
    Lands g r1 s1 res.timers.superseded_ns res.timers.timer_ns v

/-- Closes what one step owes: the generator, the first and the second record. -/
macro "settled" : tactic => `(tactic| (
  repeat' apply And.intro
  all_goals first
    | assumption
    | rfl
    | exact Stays.refl _
    | exact id
    | (intro over; cases over; done)
    | (intro over; exact absurd rfl over)
    | (intro _
       refine ⟨by assumption, ?_⟩
       simp only [clockOf, Prod.mk.injEq] at *
       grind)
    | (simp only [clockOf, partOf, Prod.mk.injEq] at *; simp only [*, and_self]; done)))

/-- Walks through the later steps of a reaction that began in `g` and stepped to `r` and `s`. -/
macro "lands" g:term:max r:term:max s:term:max drawn:term:max took:term:max steps:term:max ends:term:max : tactic => `(tactic| (
  repeat' first
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.pair ?_
    | exact Holds.fail
    | refine Holds.step (Q := fun v : roce_selective.RoceSelectiveSenderState × Bool => partOf v.1 = partOf $s) ?_ fun _ _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × Bool => clockOf v.1 = clockOf $r) ?_ fun _ _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × dcqcn.DcqcnAdvance => clockOf v.1 = clockOf $r) ?_ fun _ _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Bool =>
        clockOf v.1 = clockOf $r ∧ partOf v.2.1 = partOf $s) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64) =>
        clockOf v.1 = clockOf $r ∧ partOf v.2.1 = partOf $s ∧ (v.2.2 ≠ none → $ends)) ?_ fun _ _ ⟨_, _, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.RocePacer × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64) =>
        (v.1.mtu_bytes, v.1.total_bytes) = (($r).pacer.mtu_bytes, ($r).pacer.total_bytes) ∧ partOf v.2.1 = partOf $s ∧
          (v.2.2 ≠ none → $ends)) ?_ fun _ _ ⟨_, _, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Option _ =>
        clockOf v.1 = clockOf $r ∧ partOf v.2.1 = partOf $s) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × Bool =>
        Stays $g v.1 ∧ clockOf v.2.1 = clockOf $r) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × _ × Bool =>
        Stays $g v.1 ∧ clockOf v.2.1 = clockOf $r ∧ partOf v.2.2.1 = partOf $s) ?_ fun _ _ ⟨_, _, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × dcqcn.DcqcnAdvance × Option U64 =>
        Stays $g v.1 ∧ clockOf v.2.1 = clockOf $r) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × Option U64 =>
        Stays $g v.1 ∧ clockOf v.2.1 = clockOf $r) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.GeneratorStatus =>
        Stays $g v.1 ∧ (v.2 = .Finished → Idle v.1)) ?_ fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.RocePacer × roce_selective.RoceSelectiveSenderState × Option _ =>
        (v.1.mtu_bytes, v.1.total_bytes) = (($r).pacer.mtu_bytes, ($r).pacer.total_bytes) ∧ partOf v.2.1 = partOf $s) ?_
        fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (repaces (g0 := $g) (r0 := $r) (by settled) (by settled)) fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (rechecks (g0 := $g) (r0 := $r) (by settled) (by settled)) fun _ _ ⟨_, _⟩ => ?_
    | refine Holds.step (settles_pair (g0 := $g) (r0 := $r) (s0 := $s) (by settled) (by settled) (by settled) (by settled))
        fun _ _ _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pure ?_
    | refine either (fun _ => ?_) (fun _ => ?_)
    | split
  all_goals first
    | (intro res eq; cases eq; done)
    | (intro res eq; cases eq
       exact ⟨_, _, _, _, _, _, $drawn, $took, $steps, by settled, fun res eq => by
         cases eq; exact ⟨(‹Settles _ _ _ _›).renewed, ⟨_, rfl, by settled⟩, by settled, by settled, rfl, rfl⟩⟩)
    | (constructor <;> settled; done)
    | (settled; done)))

set_option maxHeartbeats 2000000 in
theorem ack_reaches {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : roce_selective.RoceSelectiveAckHeader}
    {cls : U8} {stop : U64} {stage : Bool} :
    Holds (scalar.selective.feedback_ack g r s node a packet header cls stop stage false)
      (Reaches (fun u r1 => u.old_snd_una < r.pacer.total_bytes ∧ r1.snd_una ≥ r.pacer.total_bytes)
        (fun r s => roce_selective.apply_selective_ack r s header a.key.time_ns) a.key.time_ns g r s) := by
  unfold scalar.selective.feedback_ack
  have silent : ∀ g r s, scalar.selective.snapshot false g r s = ok none := fun _ _ _ => rfl
  simp only [silent, bind_ok, Bool.false_eq_true, ite_false]
  refine Holds.step noted fun first _ stay => Holds.pair ?_
  refine Holds.bind fun flow _ => ?_
  split
  · refine Holds.bind fun over _ => ?_
    refine Holds.step (Q := fun v : roce_selective.RoceSelectiveSenderState × Bool => v.1 = s) ?_
      fun ⟨held, frozen⟩ _ eq => Holds.pair ?_
    · follow <;> rfl
    obtain rfl : held = s := eq
    refine Holds.bind fun ⟨rate, controller⟩ drawn => ?_
    refine Holds.bind fun gained _ => ?_
    refine Holds.step acknowledged fun ⟨out, r1, s1⟩ took steps => ?_
    cases out with
    | Err e => exact Holds.pure fun res eq => nomatch eq
    | Ok o =>
      cases o with
      | none => exact Holds.pure fun res eq => nomatch eq
      | some u =>
        replace steps := (steps u rfl).controlled
        lands g r1 s1 drawn took steps (u.old_snd_una < r.pacer.total_bytes ∧ r1.snd_una ≥ r.pacer.total_bytes)
  · refine Holds.back fun _ => ?_
    exact Holds.pure fun res eq => nomatch eq

set_option maxHeartbeats 2000000 in
theorem nack_reaches {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader}
    {cls : U8} {stop : U64} :
    Holds (scalar.selective.feedback_nack g r s node a packet header cls stop false)
      (Reaches (fun _ _ => False) (fun r s => roce_selective.apply_selective_nack r s header.acknowledgment a.key.time_ns) a.key.time_ns g r s) := by
  unfold scalar.selective.feedback_nack
  have silent : ∀ g r s, scalar.selective.snapshot false g r s = ok none := fun _ _ _ => rfl
  simp only [silent, bind_ok, Bool.false_eq_true, ite_false]
  refine Holds.step noted fun first _ stay => Holds.pair ?_
  refine Holds.bind fun flow _ => ?_
  split
  · refine Holds.bind fun over _ => ?_
    refine Holds.step (Q := fun v : roce_selective.RoceSelectiveSenderState × Bool => v.1 = s) ?_
      fun ⟨held, frozen⟩ _ eq => Holds.pair ?_
    · follow <;> rfl
    obtain rfl : held = s := eq
    refine Holds.bind fun ⟨rate, controller⟩ drawn => ?_
    refine Holds.bind fun gained _ => ?_
    refine Holds.step refused fun ⟨out, r1, s1⟩ took steps => ?_
    cases out with
    | Err e => exact Holds.pure fun res eq => nomatch eq
    | Ok o =>
      cases o with
      | none => exact Holds.pure fun res eq => nomatch eq
      | some u =>
        replace steps := (steps u rfl).controlled
        lands g r1 s1 drawn took steps False
  · refine Holds.back fun _ => ?_
    exact Holds.pure fun res eq => nomatch eq

end DispatchProof.HostArm
