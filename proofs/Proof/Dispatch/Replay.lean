import Proof.Dispatch.Production

/-! # Replay and uniqueness of the raw observations

Successful calls determine the return of the actual fixed point. They
also determine all intermediate snapshots, including the ones used for
the storage bounds. This permits checking those bounds on just one log.
-/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime FelProof.Live EventProof
open private DispatchProof.exhausted DispatchProof.advance from Proof.Dispatch.Drains

variable {H M A X Y : Type} {c : Containers H M A} {d : Driver A X Y}
    {q last : Queue H M} {x final : X} {y : Y} {old : Children} {ts : Timers}
    {log : List (Visit H M X)}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private theorem insert_loop {xs : Slice Raw} {i : Usize} {todo : List Raw}
    (rest : xs.val.drop i.val = todo) (calls : Drain c q todo last) :
    scalar.insert_children_loop c.store.heap c.store.map c.alloc q xs c.env i =
      ok (.Ok (), last) := by
  induction calls generalizing i with
  | nil =>
    rw [scalar.insert_children_loop.eq_def]
    simp only [DispatchProof.exhausted xs i rest, ↓reduceIte]
  | cons add _ ih =>
    obtain ⟨guard, read, j, inc, suffix⟩ := DispatchProof.advance xs i rest
    rw [scalar.insert_children_loop.eq_def]
    simp only [guard, ↓reduceIte, read, bind_ok, add, uncurry,
      core.result.Result.Insts.CoreOpsTry.branch, inc]
    exact ih suffix

private theorem retire_loop {xs : Slice scalar.SupersededTimer} {i : Usize}
    {todo : List scalar.SupersededTimer}
    (rest : xs.val.drop i.val = todo) (calls : Retirements c q todo last) :
    scalar.retire_timers_loop c.search.ops q xs i = ok (.Ok (), last) := by
  induction calls generalizing i with
  | nil =>
    rw [scalar.retire_timers_loop.eq_def]
    simp only [DispatchProof.exhausted xs i rest, ↓reduceIte]
  | cons remove _ ih =>
    obtain ⟨guard, read, j, inc, suffix⟩ := DispatchProof.advance xs i rest
    obtain ⟨_, take⟩ := remove
    rw [scalar.retire_timers_loop.eq_def]
    simp only [guard, ↓reduceIte, read, bind_ok, take, uncurry,
      core.result.Result.Insts.CoreOpsTry.branch, inc]
    exact ih suffix

set_option maxHeartbeats 1200000 in
private theorem replay_loop (calls : Calls c d q x y old ts log last final) :
    scalar.drive_loop d.hot c.store.heap c.store.map c.search.ops d.ops c.storage d.callback
      d.copy c.alloc q d.nodes d.stop d.horizon x y c.env old ts = ok (.Ok (), last, final) := by
  induction calls with
  | done check =>
    obtain ⟨_, peek, guard⟩ := check
    rw [scalar.drive_loop.eq_def, peek, bind_ok, drive_guard c d, bind_ok]
    simp only [guard, Bool.false_eq_true, ↓reduceIte]
  | @step q x y old ts a popped n h shown children y' next req mid out rest last final
      check pop target dispatch observe take retire insert tail ih =>
    obtain ⟨_, peek, guard⟩ := check
    have takeAll : scalar.retire_timers c.search.ops popped req.deref = ok (.Ok (), mid) :=
      retire_loop (xs := req.deref) (i := 0#usize) (by simp [alloc.vec.Vec.deref]) retire
    have giveAll : scalar.insert_children c.store.heap c.store.map d.copy c.alloc mid children.deref c.env =
        ok (.Ok (), out) :=
      insert_loop (xs := children.deref) (i := 0#usize) (by simp [alloc.vec.Vec.deref]) insert
    unfold Pop at pop
    rw [scalar.drive_loop.eq_def, peek, bind_ok, drive_guard c d, bind_ok]
    simp only [guard, ↓reduceIte, same_pop c, ite_self, pop, uncurry, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.expect, ofOption,
      target, dispatch, observe, take, takeAll, giveAll]
    exact ih

theorem Calls.replay (calls : Calls c d q x y (alloc.vec.Vec.new Raw)
    (alloc.vec.Vec.new scalar.SupersededTimer) log last final) :
    execute c d q x y = ok (.Ok (), last, final) :=
  replay_loop calls

theorem Retirements.unique {other : Queue H M} {requests : List scalar.SupersededTimer}
    (left : Retirements c q requests last) (right : Retirements c q requests other) :
    last = other := by
  induction left generalizing other with
  | nil => cases right; rfl
  | cons remove _ ih =>
    cases right with
    | cons second tail => cases remove.unique second; exact ih tail

private theorem conflict {stop cut} (yes : Check c q stop cut true)
    (no : Check c q stop cut false) : False := by
  obtain ⟨_, first, allowed⟩ := yes
  obtain ⟨_, second, refused⟩ := no
  cases ok_injective (first.symm.trans second)
  cases allowed.symm.trans refused

theorem Calls.unique {other : List (Visit H M X)} {finish state}
    (left : Calls c d q x y old ts log last final)
    (right : Calls c d q x y old ts other finish state) : log = other := by
  induction left generalizing other with
  | done check =>
    cases right with
    | done => rfl
    | step guard => exact (conflict guard check).elim
  | step guard pop target dispatch observe take removed inserted _ ih =>
    cases right with
    | done check => exact (conflict guard check).elim
    | step _ pop' target' dispatch' observe' take' removed' inserted' tail =>
      cases ok_injective (pop.symm.trans pop')
      cases ok_injective (target.symm.trans target')
      cases ok_injective (dispatch.symm.trans dispatch')
      cases ok_injective (observe.symm.trans observe')
      cases ok_injective (take.symm.trans take')
      cases removed.unique removed'
      cases inserted.unique inserted'
      rw [ih tail]

theorem Calls.storage (calls : Calls c d q x y (alloc.vec.Vec.new Raw)
    (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) : LiveStorage c d q x y last final := by
  intro other ran
  rw [calls.unique ran] at memory
  exact memory

end DispatchProof
