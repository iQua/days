import Proof.Roce.Window

/-!
# What a sender does next

`qp::settle` ends every step of a sender with Go-back-N. It is `settle` of the specification.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (needOf statusOf pacerOf Kept Decided ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- A variable window comes with a maximum rate. -/
def Scaled (r : RoceGenerator) : Prop := r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val

theorem need_refines (g : FlowGeneratorState) (scaled : Scaled r) :
    ∃ n, roce.need r = ok n ∧ needOf n = need (senderConfig r) (rate r) (senderState g r) ∧ n ≠ .Exhausted := by
  unfold roce.need need
  simp only [ge_iff_le, UScalar.le_equiv, show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderState g r).sndUna = r.snd_una.val from rfl, show (senderState g r).nextPsn = r.next_psn.val from rfl]
  by_cases done : r.pacer.total_bytes.val ≤ r.snd_una.val
  · exact ⟨_, by simp only [done, ite_true]; rfl, by simp [done, needOf], by simp⟩
  by_cases sent : r.pacer.total_bytes.val ≤ r.next_psn.val
  · exact ⟨_, by simp only [done, sent, ite_true, ite_false]; rfl, by simp [done, sent, needOf], by simp⟩
  have bound := window_bound_refines g r (boundDomain_pending r scaled (Nat.lt_of_not_le sent))
  simp only [done, sent, ite_false, bound, bind_ok, decide_false, Bool.false_or, rate]
  cases windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)
  · exact ⟨_, rfl, rfl, by simp⟩
  · exact ⟨_, rfl, rfl, by simp⟩

/-- What a step leaves as it was: the flow, the configuration, the timer token, and the numbers of the generator. -/
structure Settled (g : FlowGeneratorState) (r : RoceGenerator) (g' : FlowGeneratorState) (r' : RoceGenerator) : Prop where
  sender : r' = { r with pacer_armed := r'.pacer_armed }
  generator : g' = { g with
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Roce r' }
  order : r.snd_una.val ≤ g.bytes_emitted.val
  outstanding : g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  departure : g'.next_emission.departure_time_ns.val =
    (senderState g' r').pacer.departure g.next_emission.departure_time_ns.val

/-- **`qp::settle` is `settle`.** `live` is about a sender that is not at its end. It holds after `card::release`, and it holds
between two steps (`Stands.live`). -/
theorem settle_spec {byNs stop : U64} {tick : Option U64} (scaled : Scaled r)
    (live : r.snd_una.val < r.pacer.total_bytes.val →
      g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.qp.settle g r byNs stop = ok (.Ok tick, g', r')) :
    senderState g' r' = settle (senderConfig r) (rate r) byNs.val stop.val (senderState g r) ∧
      Kept (need (senderConfig r) (rate r) (senderState g r)) g'.next_emission r'.pacer_armed ∧
      tick.map (·.val) = (senderState g r).pacer.scheduled (senderState g' r').pacer ∧
      Settled g r g' r' := by
  obtain ⟨n, asked, alike, never⟩ := need_refines g scaled
  unfold scalar.qp.settle at run
  obtain ⟨n', again, run⟩ := ran run
  obtain rfl : n = n' := by simpa [asked] using again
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
  obtain ⟨order, value⟩ := CardProof.less sub
  have more : n = .Rest ∨ n = .Send → r.snd_una.val < r.pacer.total_bytes.val := by
    intro h
    by_contra done
    have : need (senderConfig r) (rate r) (senderState g r) = .finished := by
      simp only [need, show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
        show (senderState g r).sndUna = r.snd_una.val from rfl, Nat.le_of_not_lt done, ite_true]
    rw [this] at alike
    rcases h with rfl | rfl <;> cases alike
  have turn : n = .Send → ∀ o, scalar.qp.decide.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
      (r.pacer, g.bytes_emitted != 0#u64, r.controller.current_rate_bps) () = ok (some o) →
        o.val = turnNs (senderConfig r) (rate r) (senderState g r) ∧
          min o.val core.num.U64.MAX.val = turnNs (senderConfig r) (rate r) (senderState g r) := by
    intro _ o call
    have value := CardProof.turn_ns_spec (p := r.pacer) (sent := g.bytes_emitted != 0#u64) (bytes := r.pacer.mtu_bytes)
      (rate := r.controller.current_rate_bps) (o := o) call
    have same : o.val = turnNs (senderConfig r) (rate r) (senderState g r) := by
      rw [value]
      simp only [turnNs, rate, senderConfig, senderState]
      congr 1
    have top : o.val ≤ core.num.U64.MAX.val := U64.le_max o
    exact ⟨same, by rw [min_eq_left top, same]⟩
  have step := CardProof.decide_spec (was := false) (by simp) (fun h => live (more h)) turn decided
  rw [alike] at step
  have calm : need (senderConfig r) (rate r) (senderState g r) ≠ .exhausted := by
    rw [← alike]
    intro h
    cases n <;> first | exact never rfl | cases h
  obtain ⟨pacer, kept, timer, payload, departure⟩ := step
  simp only [calm, decide_false] at pacer timer departure
  refine ⟨?_, kept, timer, ⟨rfl, ?_, order, value, departure⟩⟩
  · simp only [settle, senderState]
    exact congrArg _ pacer
  · simp only [← payload]

end RoceProof
