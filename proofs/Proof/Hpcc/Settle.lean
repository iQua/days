import Proof.Hpcc.View

/-!
# What an HPCC sender does next

`hpcc::settle` ends every step of an HPCC sender. It is `Sender.settle` of the specification.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open HpccSpec (Flow Sender)
open CardProof (needOf Kept ran)

variable {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

theorem need_refines (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) :
    ∃ n, scalar.hpcc.need q = ok n ∧ needOf n = (senderOf g q history).need (flowOf q) ∧ n ≠ .Exhausted := by
  unfold scalar.hpcc.need Sender.need Sender.closed
  simp only [ge_iff_le, UScalar.le_equiv, window_bound_refines, bind_ok, show (flowOf q).total = q.pacer.total_bytes.val from rfl,
    show (senderOf g q history).una = q.snd_una.val from rfl, show (senderOf g q history).next = q.next_psn.val from rfl,
    show (senderOf g q history).control.windowBytes = q.window_bytes.val from rfl]
  by_cases done : q.pacer.total_bytes.val ≤ q.snd_una.val
  · exact ⟨_, by simp only [done, ite_true]; rfl, by simp [done, needOf], by simp⟩
  by_cases sent : q.pacer.total_bytes.val ≤ q.next_psn.val
  · exact ⟨_, by simp only [done, sent, ite_true, ite_false]; rfl, by simp [done, sent, needOf], by simp⟩
  simp only [done, sent, ite_false, decide_false, Bool.false_or]
  cases HpccSpec.windowBound q.next_psn.val q.snd_una.val q.window_bytes.val
  · exact ⟨_, rfl, rfl, by simp⟩
  · exact ⟨_, rfl, rfl, by simp⟩

/-- What `hpcc::settle` leaves as it was: the flow, the configuration, the timer token, and the numbers of the generator. -/
structure Settled (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  sender : q' = { q with pacer_armed := q'.pacer_armed }
  generator : g' = { g with
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Hpcc q' }
  order : q.snd_una.val ≤ g.bytes_emitted.val
  outstanding : g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  departure : g'.next_emission.departure_time_ns.val =
    (senderOf g' q' []).pacer.departure g.next_emission.departure_time_ns.val

/-- **`hpcc::settle` is `Sender.settle`.** `live` is about a sender that is not at its end. It holds after `card::release`, and it
holds between two steps (`Stands.live`). -/
theorem settle_spec {now by_ stop : U64} {tick : Option U64}
    (live : q.snd_una.val < q.pacer.total_bytes.val →
      g.next_emission.status ≠ .Finished ∧ (q.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.hpcc.settle g q now by_ stop = ok (.Ok tick, g', q')) :
    senderOf g' q' history = (senderOf g q history).settle (flowOf q) now.val by_.val stop.val ∧
      Kept ((senderOf g q history).need (flowOf q)) g'.next_emission q'.pacer_armed ∧
      tick.map (·.val) = (senderOf g q history).pacer.scheduled (senderOf g' q' history).pacer ∧
      Settled g q g' q' := by
  obtain ⟨n, asked, alike, never⟩ := need_refines g q history
  unfold scalar.hpcc.settle at run
  obtain ⟨wire, sum_, run⟩ := ran run
  obtain ⟨n', again, run⟩ := ran run
  obtain rfl : n = n' := CardProof.same (asked.symm.trans again)
  simp only [scalar.hpcc.look_ns, lift, bind_ok] at run
  obtain ⟨⟨res, next, armed⟩, decided, run⟩ := ran run
  pass run as found
  obtain ⟨left, sub, run⟩ := ran run
  cases CardProof.same run
  obtain ⟨order, value⟩ := CardProof.less sub
  have more : n = .Rest ∨ n = .Send → q.snd_una.val < q.pacer.total_bytes.val := by
    intro h
    by_contra done
    have : (senderOf g q history).need (flowOf q) = .finished := by
      simp only [Sender.need, show (flowOf q).total = q.pacer.total_bytes.val from rfl,
        show (senderOf g q history).una = q.snd_una.val from rfl, Nat.le_of_not_lt done, ite_true]
    rw [this] at alike
    rcases h with rfl | rfl <;> cases alike
  have turn : n = .Send → ∀ o, scalar.hpcc.settle.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
      (q.pacer, g.bytes_emitted != 0#u64, wire, q.current_rate_bps) () = ok (some o) →
        o.val = (senderOf g q history).turn (flowOf q) ∧
          min o.val (core.num.U64.saturating_add now q.config.base_rtt_ns).val =
            min ((senderOf g q history).turn (flowOf q)) (now.val + (flowOf q).look) := by
    intro _ o call
    have value := CardProof.turn_ns_spec (p := q.pacer) (sent := g.bytes_emitted != 0#u64) (bytes := wire)
      (rate := q.current_rate_bps) (o := o) call
    have same : o.val = (senderOf g q history).turn (flowOf q) := by
      rw [value, CardProof.more sum_]
      simp only [Sender.turn, Sender.gap, senderOf, flowOf, controlOf]
      congr 1
    have look : (flowOf q).look = q.config.base_rtt_ns.val := by unfold Flow.look; rfl
    have top : o.val ≤ 2 ^ 64 - 1 := U64.le_max o
    have latest : (core.num.U64.saturating_add now q.config.base_rtt_ns).val =
        min (2 ^ 64 - 1) (now.val + q.config.base_rtt_ns.val) := CardProof.saturating_add_spec _ _
    exact ⟨same, by rw [look, ← same, latest]; omega⟩
  have step := CardProof.decide_spec (was := false) (by simp) (fun h => live (more h)) turn decided
  rw [alike] at step
  have calm : (senderOf g q history).need (flowOf q) ≠ .exhausted := by
    rw [← alike]
    intro h
    cases n <;> first | exact never rfl | cases h
  obtain ⟨pacer, kept, timer, payload, departure⟩ := step
  simp only [calm, decide_false] at pacer timer departure
  refine ⟨?_, kept, timer, ⟨rfl, ?_, order, value, departure⟩⟩
  · simp only [Sender.settle, senderOf]
    exact congrArg _ pacer
  · simp only [← payload]

end HpccProof
