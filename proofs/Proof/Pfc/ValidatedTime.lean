import Proof.Pfc.ValidatedOrigin
import Proof.Pfc.ValidatedCollect

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- Ordinary service charges exclude the reverse channels. Each
remaining control can spend one full reverse-lane delay. -/
def reverseTime (channels : List RemoteChannel) (work : List ControlWork) : Nat :=
  ((channels.zip work).map fun pair => pair.1.min_delay_ns.val * pair.2.frames.val).sum

private theorem last_time {events : Slice Event} {t : U64}
    (ordered : Chronological events.val)
    (run : (if events.val.length = 0 then ok 0#u64 else do
      let i ← events.len - 1#usize
      let e ← events.index_usize i
      ok e.key.time_ns) = ok t) :
    ∀ e ∈ events.val, e.key.time_ns.val ≤ t.val := by
  rcases List.eq_nil_or_concat' events.val with empty | ⟨before, last, full⟩
  · simp [empty]
  have nonempty : events.val.length ≠ 0 := by simp [full]
  rw [ite_eq_right nonempty] at run
  obtain ⟨i, sub, run⟩ := bound run
  obtain ⟨e, row, finish⟩ := bound run
  obtain ⟨j, eq, diff, _⟩ :=
    Protocols.success (Usize.sub_spec (x := events.len) (y := 1#usize) (by scalar_tac))
  have atEnd := read row
  rw [eq, ok.injEq] at sub
  subst i
  simp only [Slice.len_val, Slice.length, show (1#usize).val = 1 by rfl, full,
    List.length_append, List.length_singleton, Nat.add_sub_cancel] at diff
  rw [diff, full, List.getElem?_append_right le_rfl] at atEnd
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at atEnd
  rw [full, ← ok.injEq.mp finish, ← atEnd]
  rw [Chronological, full, List.pairwise_append] at ordered
  intro event member
  rcases List.mem_append.mp member with earlier | singleton
  · exact ordered.2.2 _ earlier _ (.head _)
  · rw [List.mem_singleton.mp singleton]

variable {channels : Slice RemoteChannel} {work : Slice ControlWork} {events : Slice Event}
  {stop timers : U64} {atTime : Nat}

private theorem time_from
    (aligned : channels.val.length = work.val.length) (ordered : Chronological events.val)
    (base : atTime ≤ stop.val ∨ ∃ e ∈ events.val, atTime ≤ e.key.time_ns.val)
    (service : U64) (i : Usize)
    (run : time_loop channels work events stop service timers i = ok (.Ok ())) :
    atTime + service.val + reverseTime (channels.val.drop i.val) (work.val.drop i.val) +
      timers.val < 2^64 := by
  rw [time_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stopHere =>
    simp only [core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq, lift, bind_ok] at run
    obtain ⟨last, readLast, run⟩ := bound run
    have lower : atTime ≤ (core.cmp.impls.OrdU64.max stop last).val := by
      rw [core.cmp.impls.OrdU64.max_val]
      rcases base with early | ⟨e, mem, before⟩
      · omega
      · have seen := last_time ordered readLast e mem
        omega
    cases first : U64.checked_add (core.cmp.impls.OrdU64.max stop last) service with
    | none => simp [first] at run
    | some t =>
      cases second : U64.checked_add t timers with
      | none => simp [first, second, core.option.Option.is_none] at run
      | some endTime =>
        have serviceTime := added first
        have timerTime := added second
        have limit : endTime.val < 2^64 := by scalar_tac
        rw [List.drop_eq_nil_of_le (show channels.val.length ≤ i.val by omega)]
        simp [reverseTime]
        omega
  case isTrue more =>
    have inside : i.val < channels.val.length := by omega
    let c := channels.val[i.val]
    let w := work.val[i.val]
    obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more,
      List.getElem?_eq_getElem inside, bind_ok, inc, lift, bne_iff_ne, ← show c = channels.val[i.val] from rfl,
      ← show w = work.val[i.val] from rfl] at run
    rw [List.drop_eq_getElem_cons inside, List.drop_eq_getElem_cons more, ← succ]
    change atTime + service.val + (c.min_delay_ns.val * w.frames.val +
      reverseTime (channels.val.drop next.val) (work.val.drop next.val)) + timers.val < _
    suffices step : ∃ total, total.val = service.val + c.min_delay_ns.val * w.frames.val ∧
        time_loop channels work events stop total timers next = ok (.Ok ()) by
      obtain ⟨total, cost, rest⟩ := step
      have boundTime := time_from aligned ordered base total next rest
      omega
    split at run
    case isFalse zero =>
      exact ⟨service, by simp [not_ne_iff.mp zero], run⟩
    case isTrue =>
      cases product : U64.checked_mul c.min_delay_ns w.frames with
      | none =>
        simp [product, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at run
      | some delay =>
        simp only [product, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok] at run
        cases sum : U64.checked_add service delay with
        | none =>
          simp [sum,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at run
        | some total =>
          simp only [sum, bind_ok] at run
          exact ⟨total, by rw [added sum, multiplied product], run⟩
termination_by work.val.length - i.val
decreasing_by omega

/-- The checked horizon covers both the stop and *every* imported event,
including a save with pending work beyond the stop. -/
theorem time_valid {service : U64}
    (aligned : channels.val.length = work.val.length) (ordered : Chronological events.val)
    (run : time channels work events stop service timers = ok (.Ok ()))
    (base : atTime ≤ stop.val ∨ ∃ e ∈ events.val, atTime ≤ e.key.time_ns.val) :
    atTime + service.val + reverseTime channels.val work.val + timers.val < 2^64 := by
  simpa using time_from aligned ordered base service 0#usize run

end PfcControl.Validated
