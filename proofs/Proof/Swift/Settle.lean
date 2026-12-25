import Proof.Card.Decide
import Proof.Card.Time
import Proof.Swift.Sender

/-!
# What a Swift sender does next

`swift::settle` ends every step of a Swift sender. It is `SwiftSpec.settle`.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open CardProof (needOf Kept ran)
open SwiftSpec (SenderConfig SenderState)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

/-- A Swift sender of a host, between two calls and also between the parts of a call. -/
def senderOf (g : FlowGeneratorState) (q : SwiftGenerator) : SenderState :=
  senderStateOf q g.bytes_emitted g.packets_emitted (CardProof.pacerOf false g.next_emission q.pacer_armed)

theorem window_open_same : RustSwift.swift.window_open = swift.window_open := by with_unfolding_all rfl

theorem need_refines (g : FlowGeneratorState) (q : SwiftGenerator) :
    ∃ n, swift.need q = ok n ∧ needOf n = SwiftSpec.need (senderConfigOf q) (senderOf g q) ∧ n ≠ .Exhausted := by
  have window := window_open_refines q g.bytes_emitted g.packets_emitted (CardProof.pacerOf false g.next_emission q.pacer_armed)
  rw [window_open_same] at window
  unfold swift.need SwiftSpec.need
  simp only [ge_iff_le, UScalar.le_equiv, window, bind_ok, show (senderConfigOf q).totalBytes = q.total_bytes.val from rfl,
    show (senderOf g q).sndUna = q.snd_una.val from rfl, show (senderOf g q).nextPsn = q.next_psn.val from rfl]
  by_cases done : q.total_bytes.val ≤ q.snd_una.val
  · exact ⟨_, by simp only [done, ite_true]; rfl, by simp [done, needOf], by simp⟩
  by_cases sent : q.total_bytes.val ≤ q.next_psn.val
  · exact ⟨_, by simp only [done, sent, ite_true, ite_false]; rfl, by simp [done, sent, needOf], by simp⟩
  simp only [done, sent, ite_false, decide_false, Bool.false_or]
  change ∃ n, (if SwiftSpec.windowOpen (senderConfigOf q) (senderOf g q) = true then _ else _) = _ ∧ _ ∧ _
  cases SwiftSpec.windowOpen (senderConfigOf q) (senderOf g q)
  · exact ⟨_, rfl, rfl, by simp⟩
  · exact ⟨_, rfl, rfl, by simp⟩

/-- A Swift sender sends lost packets again as often as needed. -/
theorem never_exhausted (c : SenderConfig) (s : SenderState) : SwiftSpec.need c s ≠ .exhausted := by
  unfold SwiftSpec.need
  split
  · simp
  · split <;> simp

/-- What `swift::settle` leaves as it was: all of the sender but its tick, and the numbers of the generator. -/
structure Settled (g : FlowGeneratorState) (q : SwiftGenerator) (g' : FlowGeneratorState) (q' : SwiftGenerator) : Prop where
  sender : q' = { q with pacer_armed := q'.pacer_armed }
  generator : g' = { g with
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Swift q' }
  order : q.snd_una.val ≤ g.bytes_emitted.val
  outstanding : g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  departure : g'.next_emission.departure_time_ns.val =
    (senderOf g' q').pacer.departure g.next_emission.departure_time_ns.val

/-- **`swift::settle` is `SwiftSpec.settle`.** `live` is about a sender that is not at its end. It holds after `card::release`, and it
holds between two steps (`Stands.live`). -/
theorem settle_spec {by_ stop : U64} {tick : Option U64}
    (live : q.snd_una.val < q.total_bytes.val →
      g.next_emission.status ≠ .Finished ∧ (q.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.swift.settle g q by_ stop = ok (.Ok tick, g', q')) :
    senderOf g' q' = SwiftSpec.settle (senderConfigOf q) by_.val stop.val (senderOf g q) ∧
      Kept (SwiftSpec.need (senderConfigOf q) (senderOf g q)) g'.next_emission q'.pacer_armed ∧
      tick.map (·.val) = (senderOf g q).pacer.scheduled (senderOf g' q').pacer ∧ Settled g q g' q' := by
  obtain ⟨n, asked, alike, never⟩ := need_refines g q
  unfold scalar.swift.settle at run
  obtain ⟨n', again, run⟩ := ran run
  obtain rfl : n = n' := CardProof.same (asked.symm.trans again)
  obtain ⟨turn, timed, run⟩ := ran run
  obtain ⟨⟨res, next, armed⟩, decided, run⟩ := ran run
  pass run as found
  obtain ⟨left, sub, run⟩ := ran run
  cases CardProof.same run
  obtain ⟨order, value⟩ := CardProof.less sub
  have more : n = .Rest ∨ n = .Send → q.snd_una.val < q.total_bytes.val := by
    intro h
    by_contra done
    have : SwiftSpec.need (senderConfigOf q) (senderOf g q) = .finished := by
      simp only [SwiftSpec.need, show (senderConfigOf q).totalBytes = q.total_bytes.val from rfl,
        show (senderOf g q).sndUna = q.snd_una.val from rfl, Nat.le_of_not_lt done, ite_true]
    rw [this] at alike
    rcases h with rfl | rfl <;> cases alike
  have at_ : n = .Send → ∀ o, scalar.swift.settle.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once turn () = ok (some o) →
      o.val = SwiftSpec.turnNs (senderOf g q) ∧ min o.val core.num.U64.MAX.val = SwiftSpec.turnNs (senderOf g q) := by
    intro _ o call
    have call : turn = some o := CardProof.same call
    subst call
    have value : o.val = SwiftSpec.turnNs (senderOf g q) := by
      unfold swift.turn_ns at timed
      rw [show SwiftSpec.turnNs (senderOf g q) = if q.has_sent then q.last_send_ns.val + q.inter_packet_gap_ns.val else 0 from rfl]
      split at timed
      · rename_i before
        rw [ite_eq_left before]
        exact CardProof.checked_add_spec (CardProof.same timed)
      · rename_i first
        cases CardProof.same timed
        rw [ite_eq_right first]
        rfl
    have top : o.val ≤ 2 ^ 64 - 1 := U64.le_max o
    have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
    exact ⟨value, by omega⟩
  have step := CardProof.decide_spec (was := false) (by simp) (fun h => live (more h)) at_ decided
  rw [alike] at step
  obtain ⟨pacer, kept, timer, payload, departure⟩ := step
  simp only [never_exhausted, decide_false] at pacer timer departure
  refine ⟨?_, kept, timer, ⟨rfl, ?_, order, value, departure⟩⟩
  · simp only [SwiftSpec.settle, senderOf, senderStateOf]
    exact congrArg _ pacer
  · simp only [← payload]

end SwiftProof
