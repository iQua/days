import Proof.Selective.Facts
import Proof.Roce.Settle

/-!
# What a sender with selective recovery does next

`selective::settle` ends every step of such a sender. It is `settle` of the specification.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate)
open CardProof (needOf pacerOf Kept ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s : RoceSelectiveSenderState}

theorem need_refines (ack : Nat) (h : SenderInv g r s) :
    ∃ n, roce_selective.need r s = ok n ∧
      needOf n = need (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) := by
  unfold roce_selective.need need
  rw [is_complete_refines (ackSize := ack) h, has_send_work_refines (ackSize := ack) h,
    selective_window_bound_refines (ackSize := ack) h]
  have ended : (selectiveSenderState g r s).exhausted = s.exhausted := rfl
  simp only [bind_ok, rate, ended]
  rcases Bool.eq_false_or_eq_true (isComplete (selectiveConfig r s ack) (selectiveSenderState g r s)) with a | a <;>
    rcases Bool.eq_false_or_eq_true s.exhausted with b | b <;>
    rcases Bool.eq_false_or_eq_true (hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s)) with c | c <;>
    rcases Bool.eq_false_or_eq_true (selectiveWindowBound (selectiveConfig r s ack) r.controller.current_rate_bps.val
      (selectiveSenderState g r s)) with d | d <;>
    simp [a, b, c, d, needOf]

/-- A sender has the need `exhausted` just if it has given up. -/
theorem need_exhausted {ack rate_ : Nat} (h : SenderInv g r s) :
    need (selectiveConfig r s ack) rate_ (selectiveSenderState g r s) = .exhausted ↔ s.exhausted = true := by
  have open' := h.facts.ended
  unfold need
  simp only [isComplete, show (selectiveSenderState g r s).unaOrd = s.una_ord.val from rfl,
    show (selectiveConfig r s ack).sender.mtuBytes = r.pacer.mtu_bytes.val from rfl,
    show (selectiveConfig r s ack).sender.totalBytes = r.pacer.total_bytes.val from rfl,
    show (selectiveSenderState g r s).exhausted = s.exhausted from rfl]
  cases on : s.exhausted
  · split
    · simp
    · simp only [Bool.false_eq_true, ite_false]
      split <;> simp
  · have := (open' on).2.2.2
    rw [ite_eq_right (by simp; omega)]
    simp

/-- What a step leaves as it was: the flow, the configuration, the timer token, and the numbers of the generator. -/
structure Settled (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (g' : FlowGeneratorState)
    (r' : RoceGenerator) : Prop where
  sender : r' = { r with pacer_armed := r'.pacer_armed }
  generator : g' = { g with
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Roce r' }
  outstanding : g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  departure : g'.next_emission.departure_time_ns.val =
    (selectiveSenderState g' r' s).pacer.departure g.next_emission.departure_time_ns.val

/-- A new packet has left just if a byte has. -/
theorem sent_some (h : SenderInv g r s) : (g.bytes_emitted != 0#u64) = (s.high_ord.val != 0) := by
  have f := h.facts
  have bytes : g.bytes_emitted.val = min (s.high_ord.val * r.pacer.mtu_bytes.val) r.pacer.total_bytes.val :=
    f.bytes.trans f.next
  have mtu := f.mtu
  have total := f.total
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, bytes, show (0#u64).val = 0 from rfl]
  rcases Nat.eq_zero_or_pos s.high_ord.val with zero | pos
  · simp [zero]
  · have := Nat.mul_pos pos mtu
    omega

/-- **The end of a step, for any rule `need_` of what the sender can do.** Without NSCC the rule is `need`. With NSCC it is
`NsccSpec.need`, which has the congestion window. `was` says whether the sender had given up before the step. `live` is about a sender
that is not at its end. It holds after `card::release`, and it holds between two steps (`Stands.live`). The controller stays. -/
theorem settle_by {byNs stop : U64} {tick : Option U64} {was : Bool} {control control' : Option nscc.NsccSender}
    {need_ : LeanGuard.Days.Turn.Need} (ack : Nat) (h : SenderInv g r s)
    (asks : ∃ n, (match control with
      | none => roce_selective.need r s
      | some c => nscc.need r s c) = ok n ∧ needOf n = need_)
    (ended : need_ = .exhausted ↔ s.exhausted = true)
    (more : need_ = .rest ∨ need_ = .send →
      s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∧ s.exhausted = false)
    (sticks : was = true → s.exhausted = true)
    (live : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val → s.exhausted = false →
      g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.selective.settle g r s control byNs stop = ok (.Ok tick, g', r', control')) :
    let c := selectiveConfig r s ack
    let turn := turnNs c (rate r) (selectiveSenderState g r s)
    let before := pacerOf was g.next_emission r.pacer_armed
    control' = control ∧
      selectiveSenderState g' r' s =
        { selectiveSenderState g r s with pacer := before.next need_ turn turn byNs.val stop.val } ∧
      Kept need_ g'.next_emission r'.pacer_armed ∧
      tick.map (·.val) = before.scheduled (selectiveSenderState g' r' s).pacer ∧ Settled g r s g' r' := by
  obtain ⟨n, asked, alike⟩ := asks
  unfold scalar.selective.settle at run
  obtain ⟨n', again, run⟩ := ran run
  obtain rfl : n = n' := by cases control <;> exact CardProof.same (asked.symm.trans again)
  obtain ⟨⟨res, g1, r1⟩, chosen, run⟩ := ran run
  unfold scalar.qp.decide at chosen
  obtain ⟨⟨res', next, armed⟩, decided, chosen⟩ := ran chosen
  cases CardProof.same chosen
  pass run as found
  obtain ⟨g2, installed, run⟩ := ran run
  cases CardProof.same run
  unfold scalar.qp.install at installed
  obtain ⟨left, sub, installed⟩ := ran installed
  cases CardProof.same installed
  obtain ⟨-, value⟩ := CardProof.less sub
  replace more : n = .Rest ∨ n = .Send → _ := fun which =>
    more (by rw [← alike]; rcases which with rfl | rfl <;> simp [needOf])
  have turn : n = .Send → ∀ o, scalar.qp.decide.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
      (r.pacer, g.bytes_emitted != 0#u64, r.controller.current_rate_bps) () = ok (some o) →
        o.val = turnNs (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) ∧
          min o.val core.num.U64.MAX.val = turnNs (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) := by
    intro _ o call
    rw [sent_some h] at call
    have value := CardProof.turn_ns_spec (p := r.pacer) (sent := s.high_ord.val != 0) (bytes := r.pacer.mtu_bytes)
      (rate := r.controller.current_rate_bps) (o := o) call
    have top : o.val ≤ core.num.U64.MAX.val := U64.le_max o
    exact ⟨value, by rw [min_eq_left top]; exact value⟩
  have step := CardProof.decide_spec (was := was)
    (fun yes => by
      have := ended.mpr (sticks yes)
      rw [← alike] at this
      cases n <;> first | rfl | cases this)
    (fun which => live (more which).1 (more which).2) turn decided
  rw [alike] at step
  obtain ⟨pacer, kept, timer, payload, departure⟩ := step
  have shown : decide (need_ = .exhausted) = s.exhausted := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ended
  rw [shown] at pacer timer departure
  refine ⟨rfl, ?_, kept, timer, ⟨rfl, ?_, value, departure⟩⟩
  · exact congrArg (fun p => ({ selectiveSenderState g r s with pacer := p } : SelectiveSenderState)) pacer
  · simp only [← payload]

/-- **`selective::settle` is `settle`** for a pair without NSCC. See `settle_by` for `was` and `live`. -/
theorem settle_spec {byNs stop : U64} {tick : Option U64} {was : Bool} {control : Option nscc.NsccSender} (ack : Nat)
    (h : SenderInv g r s)
    (sticks : was = true → s.exhausted = true)
    (live : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val → s.exhausted = false →
      g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.selective.settle g r s none byNs stop = ok (.Ok tick, g', r', control)) :
    let c := selectiveConfig r s ack
    let before := { selectiveSenderState g r s with pacer := pacerOf was g.next_emission r.pacer_armed }
    control = none ∧ selectiveSenderState g' r' s = settle c (rate r) byNs.val stop.val before ∧
      Kept (need c (rate r) before) g'.next_emission r'.pacer_armed ∧
      tick.map (·.val) = before.pacer.scheduled (selectiveSenderState g' r' s).pacer ∧ Settled g r s g' r' := by
  refine settle_by (need_ := need (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s)) ack h (need_refines ack h)
    (need_exhausted h) (fun which => ⟨?_, ?_⟩) sticks live run
  · by_contra done
    have : need (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) = .finished := by
      unfold need
      exact ite_eq_left (decide_eq_true (Nat.le_of_not_lt done))
    rw [this] at which
    rcases which with x | x <;> cases x
  · have ended := need_exhausted (ack := ack) (rate_ := rate r) h
    rcases which with x | x <;> rw [x] at ended <;> simpa using ended

end SelectiveProof
