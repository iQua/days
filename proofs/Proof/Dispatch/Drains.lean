import Proof.Dispatch.Run

/-! # What the two batch loops actually remove and insert

Both loops visit every element in order. In particular no bound on
the number of timer requests is needed to recover the raw calls. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime FelProof.Live

theorem success_bind {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (ran : (m >>= f) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using ran⟩
  | vis | div => simp at ran

variable {H M A : Type} (c : Containers H M A)

inductive Retirements : Queue H M → List scalar.SupersededTimer → Queue H M → Prop
  | nil (q) : Retirements q [] q
  | cons {q t mid ts out} (remove : Retire c q (some t) mid)
      (rest : Retirements mid ts out) : Retirements q (t :: ts) out

theorem Retirements.one {c : Containers H M A} {q out : Queue H M}
    {request : Option scalar.SupersededTimer} {ts : List scalar.SupersededTimer}
    (calls : Retirements c q ts out) (batch : ts = request.toList) : Retire c q request out := by
  subst ts
  cases request with
  | none => cases calls; rfl
  | some t => cases calls with | cons h rest => cases rest; exact h

private theorem exhausted {α : Type} (xs : Slice α) (i : Usize)
    (rest : xs.val.drop i.val = []) : ¬ i < xs.len := by
  have := congrArg List.length rest
  simp only [List.length_drop, List.length_nil] at this
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  omega

private theorem advance {α : Type} (xs : Slice α) (i : Usize) {x : α} {tail : List α}
    (rest : xs.val.drop i.val = x :: tail) :
    i < xs.len ∧ xs.index_usize i = ok x ∧
    ∃ j, i + 1#usize = ok j ∧ xs.val.drop j.val = tail := by
  have available : i.val < xs.val.length := by
    have := congrArg List.length rest
    simp only [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons available] at rest
  obtain ⟨head, suffix⟩ := List.cons.inj rest
  obtain ⟨_, read, rfl⟩ := Protocols.success (Slice.index_usize_spec xs i available)
  have cap := xs.property
  obtain ⟨j, step, val⟩ := Protocols.success
    (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  have inc : j.val = i.val + 1 := by simpa using val
  exact ⟨available, read.trans (congrArg ok head), j, step, by rw [inc, suffix]⟩

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private theorem insert_loop (q out : Queue H M) (xs : Slice Raw) (i : Usize) (todo : List Raw)
    (rest : xs.val.drop i.val = todo)
    (ran : scalar.insert_children_loop c.store.heap c.store.map c.alloc q xs c.env i =
      ok (.Ok (), out)) : Drain c q todo out := by
  induction todo generalizing q i with
  | nil =>
    rw [scalar.insert_children_loop.eq_def] at ran
    simp only [exhausted xs i rest, ↓reduceIte] at ran
    cases ok_injective ran
    exact .nil _
  | cons x tail ih =>
    obtain ⟨guard, read, j, add, suffix⟩ := advance xs i rest
    rw [scalar.insert_children_loop.eq_def] at ran
    simp only [guard, ↓reduceIte, read, bind_ok] at ran
    obtain ⟨⟨r, mid⟩, put, ran⟩ := success_bind ran
    cases r with
    | Err => simp [uncurry] at ran
    | Ok =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, add] at ran
      exact .cons put (ih mid j suffix ran)

theorem inserted (copy : core.marker.Copy A) (q out : Queue H M) (xs : Slice Raw)
    (ran : scalar.insert_children c.store.heap c.store.map copy c.alloc q xs c.env =
      ok (.Ok (), out)) : Drain c q xs.val out :=
  insert_loop c q out xs 0#usize _ rfl ran

private theorem retire_loop (q out : Queue H M) (xs : Slice scalar.SupersededTimer)
    (i : Usize) (todo : List scalar.SupersededTimer) (rest : xs.val.drop i.val = todo)
    (ran : scalar.retire_timers_loop c.search.ops q xs i = ok (.Ok (), out)) :
    Retirements c q todo out := by
  induction todo generalizing q i with
  | nil =>
    rw [scalar.retire_timers_loop.eq_def] at ran
    simp only [exhausted xs i rest, ↓reduceIte] at ran
    cases ok_injective ran
    exact .nil _
  | cons x tail ih =>
    obtain ⟨guard, read, j, add, suffix⟩ := advance xs i rest
    rw [scalar.retire_timers_loop.eq_def] at ran
    simp only [guard, ↓reduceIte, read, bind_ok] at ran
    obtain ⟨⟨r, mid⟩, take, ran⟩ := success_bind ran
    cases r with
    | Err => simp [uncurry] at ran
    | Ok event =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, add] at ran
      exact .cons ⟨event, take⟩ (ih mid j suffix ran)

theorem retired (q out : Queue H M) (xs : Slice scalar.SupersededTimer)
    (ran : scalar.retire_timers c.search.ops q xs = ok (.Ok (), out)) :
    Retirements c q xs.val out :=
  retire_loop c q out xs 0#usize _ rfl ran

end DispatchProof
