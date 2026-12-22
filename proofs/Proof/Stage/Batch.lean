import Proof.Stage.Loop

/-! Compose the two loops for one event. The initial queues may already
contain observations or children from earlier operations of the host. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event
open TcpProof.Host (tagged)

inductive Spends : List Cause → List Release → List Cause → Prop where
  | nil {xs} : Spends xs [] xs
  | cons {xs ys zs r rs} (one : StageSpec.Spent r.cause xs ys)
      (rest : Spends ys rs zs) : Spends xs (r :: rs) zs

theorem Spends.balance {xs ys : List Cause} {rs : List Release} (spent : Spends xs rs ys) :
    xs.length = rs.length + ys.length := by
  induction spent with
  | nil => simp
  | cons one _ ih =>
    obtain ⟨l, r, a, b⟩ := one
    rw [a]
    rw [b, List.length_append] at ih
    simp only [List.length_append, List.length_cons]
    omega

variable {p : Event} {full : Bool} {x y : Host} {n m : Nat} {is : List Nat} {rs : List Release}

theorem Moves.trace (steps : Moves p full x y n m is rs) :
    ReleaseTrace x.generators (view x.stages) is := by
  induction steps with
  | stop empty => exact .stop empty
  | step first _ rest =>
    obtain ⟨s, slot, flag⟩ := first.retired
    refine .step first.scan slot flag ?_ rest
    intro j ne
    obtain ⟨same, gen⟩ := first.frame j ne
    exact ⟨by simp only [view, same], by simp only [blocked, gen]⟩

/-- Preserve the association of a successful release with its original
generator even across intervening TCP or RoCE writes. -/
theorem Moves.flows (steps : Moves p full x y n m is rs) :
    is.length = rs.length ∧ ∀ (k i : Nat) (r : Release), is[k]? = some i → rs[k]? = some r →
      ∃ g, x.generators.val[i]? = some g ∧ r.cause.flow = g.flow := by
  induction steps with
  | stop => simp
  | @step x y z n m i r is rs first rest ih =>
    have sorted := (release_order (Moves.step first rest).trace).1
    have lt := (List.pairwise_cons.mp sorted).1
    refine ⟨by simp [ih.1], ?_⟩
    intro k j v hj hv
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hv
      subst j v
      exact first.flow
    | succ k =>
      have later := lt j (List.mem_of_getElem? (l := is) (i := k) hj)
      rw [← (first.frame j later.ne').2]
      exact ih.2 k j v hj hv

theorem Moves.frame (steps : Moves p full x y n m is rs) :
    ∀ j, j ∉ is → y.stages.val[j]? = x.stages.val[j]? ∧
      y.generators.val[j]? = x.generators.val[j]? := by
  induction steps with
  | stop => exact fun _ _ => ⟨rfl, rfl⟩
  | step first _ ih =>
    intro j absent
    simp only [List.mem_cons, not_or] at absent
    obtain ⟨ne, out⟩ := absent
    obtain ⟨a, b⟩ := first.frame j ne
    obtain ⟨c, d⟩ := ih j out
    exact ⟨c.trans a, d.trans b⟩

private theorem Moves.effects (steps : Moves p full x y n m is rs) :
    Spends (pending x.causes) rs (pending y.causes) ∧ m = n + rs.length ∧
    logRows y.rows = logRows x.rows ++
      (if full then (rs.map fun r => (r.cause, true)).zipIdx n else []) ∧
    y.queue.val.map tagged = x.queue.val.map tagged ++ rs.flatMap StageSpec.Release.children ∧
    y.cursor.val = x.cursor.val + (rs.flatMap StageSpec.Release.children).length := by
  induction steps with
  | stop => exact ⟨.nil, by simp⟩
  | step first _ ih =>
    obtain ⟨spent, inc, row, append, next⟩ := ih
    refine ⟨.cons first.spent spent, by rw [List.length_cons]; omega, ?_, ?_, ?_⟩
    · rw [row, first.recorded]
      cases full <;> simp [List.zipIdx_cons, List.append_assoc]
    · simp [append, first.published, List.append_assoc]
    · simp [next, first.cursor, Nat.add_assoc]

/-- The output of the shipped release loop followed by its remainder
iterator. Moving the remaining causes into the iterator changes only the
cause storage. The two loops need no shared representation of that storage. -/
theorem host_batch {S T : Type} {spray : Bool} {ops : stage.Batch S} {host : S → stage.Work → Host}
    {p : Event} (calls : Calls spray ops host p full)
    (read : Feed T Cause) (s : T) (start mid detached finish : S)
    (start' mid' detached' finish' : stage.Work) (ordinal : U64)
    (released : stage.activate spray ops start start' = ok (.Ok ordinal, mid, mid'))
    (moved : host detached detached' = { host mid mid' with causes := (host detached detached').causes })
    (remaining : Reads read s (pending (host mid mid').causes))
    (finished : stage.finish_progress ops read detached detached' ordinal s =
      ok (.Ok (), finish, finish')) :
    let a := host start start'
    let b := host finish finish'
    let rest := pending (host mid mid').causes
    ∃ is rs, Moves p full a (host mid mid') 0 ordinal.val is rs ∧
      is.Pairwise (· < ·) ∧ (∀ i, i ∈ is ↔ Eligible a.generators (view a.stages) i) ∧
      Spends (pending a.causes) rs rest ∧ ordinal.val = rs.length ∧
      (pending a.causes).length = rs.length + rest.length ∧
      (∀ j, j ∉ is → b.stages.val[j]? = a.stages.val[j]? ∧
        b.generators.val[j]? = a.generators.val[j]?) ∧
      logRows b.rows = logRows a.rows ++ (StageSpec.batch rs rest 0 full).1 ∧
      b.queue.val.map tagged = a.queue.val.map tagged ++ (StageSpec.batch rs rest 0 full).2 ∧
      b.cursor.val = a.cursor.val + (StageSpec.batch rs rest 0 full).2.length := by
  obtain ⟨is, rs, steps⟩ := activation_loop calls start mid start' mid' ordinal released
  obtain ⟨rows, queue, cursor, gens, slots⟩ := unused_progress calls read s _ detached finish detached' finish' ordinal
    remaining finished
  rw [moved] at rows queue cursor gens slots
  obtain ⟨sorted, eligible⟩ := release_order steps.trace
  obtain ⟨spent, inc, prefixRows, sent, next⟩ := steps.effects
  rw [Nat.zero_add] at inc
  refine ⟨is, rs, steps, sorted, eligible, spent, inc, spent.balance, ?_, ?_, ?_, ?_⟩
  · rw [slots, gens]; exact steps.frame
  · rw [rows, prefixRows, inc]
    cases full <;> simp [StageSpec.batch, StageSpec.rows, List.zipIdx_append, List.append_assoc]
  · rw [queue]; exact sent
  · rw [cursor]; exact next

end StageProof
