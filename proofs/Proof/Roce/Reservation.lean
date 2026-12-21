import Proof.Roce.Timeline
import Proof.Roce.Allocate

/-! Connect the per-pair origin reservation to the checked return
values at the validation call site. The timer credit subtracted by
the PFC host reservation remains available even at a partial cut. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate RustTime.event
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState limit)

def importedDeadline (g : FlowGeneratorState) (r : RoceGenerator) :=
  if r.snd_una.val < g.bytes_emitted.val then some r.rto_deadline_ns else none

variable {g : FlowGeneratorState} {r : RoceGenerator} {i : Inventory}
  {ticks replies extra timers subtotal total oldData oldReplies data : U64} {bill : Usage}
  {answers : List (PayloadId × Option PayloadId)}

private theorem value_of_add {x y z : U64} (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

/-- Every ordinary opportunity and each received DATA packet supplies
at most one descriptor. The channel inventory partitions descriptors
into delivered and remaining or discarded, in arbitrary order. -/
def Routed (bill : Usage) (oldData oldReplies : U64)
    (answers : List (PayloadId × Option PayloadId)) : Prop :=
  ∃ (initial pending resident unused received : List PayloadId) (sends : List (Option PayloadId)),
    initial.length = oldData.val ∧ resident.length = oldReplies.val ∧
    sends.length = bill.ordinary ∧ received.length = bill.replies ∧
    (answers.map Prod.fst ++ pending).Perm (initial ++ sends.filterMap id) ∧
    (received ++ unused).Perm (resident ++ answers.filterMap Prod.snd)

theorem Routed.bounds (trace : Routed bill oldData oldReplies answers)
    (issued : bill.ordinary ≤ ticks.val)
    (sent : U64.checked_add oldData ticks = some data)
    (echo : U64.checked_add oldReplies data = some replies) :
    answers.length ≤ data.val ∧ bill.replies ≤ replies.val := by
  obtain ⟨initial, pending, resident, unused, received, sends, old, live, count, seen, a, b⟩ := trace
  have forward := a.length_eq
  have reverse := b.length_eq
  have maxData := List.length_filterMap_le (f := id) (l := sends)
  have maxReplies := List.length_filterMap_le (f := Prod.snd) (l := answers)
  simp only [List.length_append, List.length_map] at forward reverse
  rw [value_of_add echo, value_of_add sent]
  omega

theorem charged_timers
    (run : roce_timer_installations i.stop i.first r.rto_ns (importedDeadline g r)
      ticks replies = ok (some timers)) :
    timers.val = RoceSpec.installations (i.first.map UScalar.val) (initialState g r).timer
      i.stop.val r.rto_ns.val ticks.val replies.val := by
  obtain ⟨n, hn, value⟩ :=
    timer_installations_refines i.stop i.first r.rto_ns (importedDeadline g r) ticks replies
  rw [run, ok.injEq] at hn
  subst n
  rw [Option.map_some, limit] at value
  split at value
  · have charge := Option.some.inj value
    rw [charge]
    by_cases off : r.rto_ns.val = 0
    · cases i.first <;> simp [RoceSpec.installations, off]
    · simp only [initialState, clocksOf, senderState, off, ne_eq, not_false_eq_true,
        true_and, importedDeadline]
      split <;> rfl
  · contradiction

/-- The same three values counted by validation cover the initial
tick (if due), new pacing requests, every installed timeout, and
the amount already credited toward host wake events. -/
theorem Admitted.reserved_events (entry : Admitted g r i)
    (hist : Timeline g r i bill) (trace : Routed bill oldData oldReplies answers)
    (sent : U64.checked_add oldData ticks = some data)
    (echo : U64.checked_add oldReplies data = some replies)
    (ordinary : qp.opportunities g r i.gated i.stop i.first = ok (.Ok ticks))
    (deadlines : roce_timer_installations i.stop i.first r.rto_ns (importedDeadline g r)
      ticks replies = ok (some timers))
    (restarts : roce_restart_ticks r ticks = ok extra)
    (add : U64.checked_add ticks timers = some subtotal)
    (sum : U64.checked_add subtotal extra = some total) :
    Funded (senderConfig r) (initialState g r) i.stop.val (i.first.map UScalar.val)
      ticks.val replies.val r.window_parked bill ∧
    answers.length ≤ data.val ∧
    bill.pacing + booked i.stop.val (initialState g r) + bill.timers +
        wakeCredit (senderConfig r) ticks.val ≤ total.val := by
  obtain ⟨x, hx, value⟩ := restart_ticks_refines r ticks
  rw [restarts, ok.injEq] at hx
  subst x
  rw [opportunities_refines _ _ _ _ _ entry.state.period, ok.injEq, checked_slots_ok] at ordinary
  have spec := value_of_add sum
  rw [value_of_add add] at spec
  have fit : ticks.val + extra.val ≤ maxU64 := by
    have bound : total.val ≤ maxU64 := U64.le_max total
    omega
  rw [value, ordinary] at fit
  have issued := (entry.cover hist (le_refl bill.replies) fit).data
  rw [← ordinary] at issued
  obtain ⟨bound, feedback⟩ := trace.bounds issued sent echo
  have covered := entry.cover hist feedback fit
  have cost := charged_timers deadlines
  rw [ordinary] at cost value spec ⊢
  have pace := covered.pacing
  have alarm := covered.timeout
  change bill.pacing + booked i.stop.val (initialState g r) ≤
    opportunityCount g r i.gated i.stop i.first + _ at pace
  refine ⟨covered, bound, ?_⟩
  simp only [senderConfig, initialState, clocksOf, senderState] at value cost pace alarm ⊢
  omega

end RoceProof
