import Proof.Pfc.Effects

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.stage_index
open RustTime.scalar.pfc.resume

theorem at_index (s : Table) (i : Usize) (g : FlowGeneratorState)
    (atSlot : s.val[i.val]? = some g) :
    ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index ⟨s⟩ i = ok g ∧ s.set i g = s ∧
    ∀ t, ProbedTable.set ⟨s⟩ i t = ok (⟨s.set i t⟩, fun table => table) := by
  have get : s.index_usize i = ok g := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, atSlot]
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp atSlot
  have same : s.set i g = s := by
    rw [← eq, Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
  refine ⟨get, same, fun t => ?_⟩
  simp only [ProbedTable.set, Slice.index_mut_usize, get, bind_ok, bind_tc_ok, uncurry, same, Slice.update, atSlot]
  rfl

variable {S T : Type} {next : Positions S} {read : Priority T} {ctx : T}
  {it : S} {qs : List Pair} {parent : event.Event}

private theorem carry (timers : Timers) (token : Option Timer)
    (room : timers.val.length < Usize.max) :
    ∃ carried, (match token with
      | none => ok timers
      | some entry => alloc.vec.Vec.push timers entry) = ok carried ∧
      carried.val = timers.val ++ token.toList := by
  cases token with
  | none => exact ⟨_, rfl, by simp⟩
  | some entry => exact Protocols.success (alloc.vec.Vec.push_spec timers entry room)

private theorem traverse (s : Table) (stop : U64) (records : Records) (timers : Timers)
    (positions : Enumerates next it qs) (view : PairTable read ctx parent.key.time_ns.val s qs)
    (nr : records.val.length + 2 * qs.length ≤ Usize.max)
    (nt : timers.val.length + qs.length ≤ Usize.max) :
    ∃ status out ts final,
      restart_all_loop next read (fun t => t) parent stop s none it ctx records timers =
        ok (status, out, ts, final) ∧
      Batch parent s records timers (qs.map fun q => q.resume parent.key.time_ns.val stop.val)
        status final out ts := by
  induction qs generalizing s it records timers with
  | nil =>
    obtain ⟨last, endOfSet⟩ := positions
    refine ⟨.Ok (), records, timers, s, ?_, [], .nil _, by simp, rfl, by simp⟩
    rw [restart_all_loop.eq_def]
    simp [endOfSet]
  | cons q qs ih =>
    obtain ⟨i, rest, position, ix, more⟩ := positions
    obtain ⟨g, r, entry, pair, priority⟩ := view.atIndex q (.head _)
    obtain ⟨index, same, write⟩ := at_index s i g (by rw [ix, entry])
    simp only [List.length_cons] at nr nt
    obtain ⟨result, t, mid, run, outcome⟩ :=
      restart_one_refines stop records pair priority (by omega)
    let e := q.resume parent.key.time_ns.val stop.val
    rw [restart_all_loop.eq_def]
    simp [position, index, run, write]
    split at outcome
    · rename_i fits
      obtain ⟨token, rows, success, schedule, appended, count, installed⟩ := outcome
      obtain ⟨carried, update, val⟩ := carry timers token (by omega)
      have room : carried.val.length + qs.length ≤ Usize.max := by
        rw [val, List.length_append]
        cases token <;> simp <;> omega
      obtain ⟨status, out, ts, final, loop, post⟩ :=
        ih (s.set i t) mid carried more (view.tail i ix t)
          (by rw [appended, List.length_append]; omega) room
      refine ⟨status, out, ts, final, ?_,
        Batch.prepend (e := e) i ix entry fits installed appended ?_ post⟩
      · subst result
        cases token with
        | none =>
          change ok timers = ok carried at update
          rw [ok.injEq] at update
          subst carried
          simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using loop
        | some timer =>
          change alloc.vec.Vec.push timers timer = ok carried at update
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, update]
          exact loop
      · rw [val, List.map_append, ← schedule]
        cases token <;> rfl
    · rename_i huge
      obtain ⟨failure, unchanged⟩ := outcome
      have bad : maxWord < (q.resume parent.key.time_ns.val stop.val).restart.tick := Nat.lt_of_not_ge huge
      refine ⟨.Err (.GeneratorTimeOverflow g.flow), mid, timers, s, ?_, ?_⟩
      · simp [failure, unchanged, same, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp only [Batch, List.map_cons, List.takeWhile_cons, huge, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.find?_cons, bad, decide_true]
        exact ⟨[], .nil _, by simp, g.flow, pair.parked.flow, rfl⟩

/-- On every selected class the actual indexed loop terminates, leaves the
complement untouched and reports the first failing grid in iterator order. -/
theorem restart_all_refines (table : ProbedTable FlowGeneratorState) (stop : U64)
    (positions : Enumerates next it qs)
    (view : PairTable read ctx parent.key.time_ns.val table.items qs)
    (room : 2 * qs.length ≤ Usize.max) :
    ∃ status final out timers, restart_all next read parent stop table none it ctx
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (status, final, out, timers) ∧
      Batch parent table.items (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
        (qs.map fun q => q.resume parent.key.time_ns.val stop.val) status final.items out timers := by
  obtain ⟨status, out, timers, s, run, post⟩ :=
    traverse table.items stop (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) positions view
      (by simpa using room) (by simp; omega)
  exact ⟨status, ⟨s⟩, out, timers, by simp [restart_all, run], post⟩

end PfcControl.Host
