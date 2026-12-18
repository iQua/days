import Proof.TcpTimer.Scan

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer RustTcpTimer.event RustTcpTimer.scalar

def reply (t : SupersededTimer) : Option Entry → core.result.Result Event ExecutionError
  | none => .Err (.SupersededTimerMissing t.target t.payload t.deadline_ns)
  | some x => .Ok x.2

/-- Only the earliest eligible key is removed. Other entries retain their
    order, even if several timeout events have identical timer identities. -/
theorem remove_where (t : SupersededTimer) (xs : List Entry) (p : Entry → Bool)
    (hs : Ordered xs) (hp : ∀ x ∈ xs, eligible t x = p x) :
    remove_superseded_timer xs t = ok (reply t (xs.find? p), xs.eraseP p) := by
  have hit : ((xs.filter fun x => window t x.1).find? fun x => candidate t x.2) = xs.find? p := by
    rw [List.find?_filter]
    apply List.find?_congr
    intro x hx
    rw [← hp x hx]
    apply Bool.eq_iff_iff.mpr
    simp [eligible]
  simp [remove_superseded_timer, (key_bounds_refines t).1, core.ops.range.RangeInclusive.new]
  rw [range_refines t xs]
  simp [find_refines, hit]
  cases h : xs.find? p with
  | none =>
    rw [List.eraseP_of_forall_not (List.find?_eq_none.mp h)]
    simp [reply, core.option.Option.map, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | some x =>
    obtain ⟨hx, pre, post, rfl, before⟩ := List.find?_eq_some_iff_append.mp h
    have first : ∀ y ∈ pre, key y.1 < key x.1 := fun y hy =>
      (List.pairwise_append.mp hs).2.2 y hy x (by simp)
    have miss : ∀ y ∈ pre, ¬ p y := by simpa using before
    rw [List.eraseP_append_right _ miss, List.eraseP_cons_of_pos hx]
    rcases x with ⟨k, e⟩
    have rm := erase_hit (k, e) pre post first
    simp [reply, core.option.Option.map, core.option.Option.ok_or,
      remove_superseded_timer.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1EventKeyShared2EventEventKey.call_once,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [rm]
    simp [core.option.Option.expect, Result.ofOption]

theorem remove_refines (t : SupersededTimer) (xs : List Entry) (hs : Ordered xs) :
    remove_superseded_timer xs t =
      ok (reply t (xs.find? (eligible t)), xs.eraseP (eligible t)) := by
  exact remove_where t xs (eligible t) hs (fun _ _ => rfl)

/-- Every other matching event still present after a successful removal
    has a strictly greater key. -/
theorem least_key (p : Entry → Bool) {xs : List Entry} {x : Entry}
    (hs : Ordered xs) (found : xs.find? p = some x) :
    p x = true ∧ x ∈ xs ∧ Ordered (xs.eraseP p) ∧
      ∀ y ∈ xs.eraseP p, p y = true → key x.1 < key y.1 := by
  obtain ⟨hx, pre, post, rfl, before⟩ := List.find?_eq_some_iff_append.mp found
  refine ⟨hx, by simp, List.Pairwise.eraseP p hs, ?_⟩
  have miss : ∀ y ∈ pre, ¬ p y := by simpa using before
  rw [List.eraseP_append_right _ miss, List.eraseP_cons_of_pos hx]
  intro y hy hit
  have later := (List.mem_append.mp hy).resolve_left (fun h => miss y h hit)
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 y later

end TcpTimerProof
