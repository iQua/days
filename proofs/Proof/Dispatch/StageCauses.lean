import Proof.Dispatch.StageProgress

/-! # The causes of a release

A delivery that moves the counters of a stage leaves a cause under the flow of that stage's
sender. A release takes the cause of its sender. `Keyed` says that a cause is found under its
own flow (`StageProgress.lean`), so the stage that is ready and the sender that starts belong
together. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private theorem insert_perm {T : Type} {cmp : T → T → Result Ordering} {x : T} : ∀ {l r : List T},
    Sorted.insert cmp x l = ok r → r.Perm (x :: l)
  | [], r, run => by cases same run; exact .refl _
  | y :: rest, r, run => by
    unfold Sorted.insert at run
    obtain ⟨order, _, run⟩ := bound run
    split at run
    · cases same run; exact .refl _
    · obtain ⟨tail, insert, run⟩ := bound run
      cases same run
      exact ((insert_perm insert).cons y).trans (.swap x y rest)

private theorem of_perm {T : Type} {cmp : T → T → Result Ordering} : ∀ {l done r : List T},
    Sorted.of cmp done l = ok r → r.Perm (done ++ l)
  | [], done, r, run => by cases same run; simp
  | x :: rest, done, r, run => by
    unfold Sorted.of at run
    obtain ⟨next, insert, run⟩ := bound run
    exact (of_perm run).trans (((insert_perm insert).append_right rest).trans List.perm_middle.symm)

/-- Sorting keeps the elements. -/
private theorem sorted_perm {T : Type} {ord : core.cmp.Ord T} {s r : Slice T}
    (run : core.slice.Slice.sort_unstable ord s = ok r) : r.val.Perm s.val := by
  unfold core.slice.Slice.sort_unstable at run
  obtain ⟨l, sort, run⟩ := bound run
  unfold sliceOf at run
  split at run
  · cases same run; simpa using of_perm sort
  · simp at run

/-- The search takes the first cause under `flow` and leaves the others. -/
private theorem take_loop {flow : event.FlowId} {causes after : Slice (Option scalar.PendingCollectiveProgress)}
    {next : scalar.PendingCauses.take.closure} {n m : Usize} {o : Option scalar.PendingCollectiveProgress}
    {keys : alloc.vec.Vec (event.FlowId × Usize)} (from' : next.2 = keys)
    (keyed : ∀ k ∈ keys.val, k.2.val < causes.val.length ∧ ∀ c, causes.val[k.2.val]? = some (some c) → c.flow = k.1)
    (run : scalar.stage.take_loop
      scalar.PendingCauses.take.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairFlowIdUsize causes flow next n =
        ok (o, m, after)) :
    (∀ c ∈ o, c.flow = flow) ∧
      ∀ k ∈ keys.val, k.2.val < after.val.length ∧ ∀ c, after.val[k.2.val]? = some (some c) → c.flow = k.1 := by
  have all : ∀ (causes : Slice (Option scalar.PendingCollectiveProgress)) (next : scalar.PendingCauses.take.closure) n,
      Holds (scalar.stage.take_loop
        scalar.PendingCauses.take.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairFlowIdUsize causes flow next n)
        fun res => next.2 = keys →
          (∀ k ∈ keys.val, k.2.val < causes.val.length ∧ ∀ c, causes.val[k.2.val]? = some (some c) → c.flow = k.1) →
          (∀ c ∈ res.1, c.flow = flow) ∧
            ∀ k ∈ keys.val, k.2.val < res.2.2.val.length ∧ ∀ c, res.2.2.val[k.2.val]? = some (some c) → c.flow = k.1 := by
    refine scalar.stage.take_loop.fixpoint_induct
      scalar.PendingCauses.take.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairFlowIdUsize flow
      (fun loop => ∀ causes (next : scalar.PendingCauses.take.closure) n, Holds (loop causes next n) fun res =>
      next.2 = keys →
        (∀ k ∈ keys.val, k.2.val < causes.val.length ∧ ∀ c, causes.val[k.2.val]? = some (some c) → c.flow = k.1) →
        (∀ c ∈ res.1, c.flow = flow) ∧
          ∀ k ∈ keys.val, k.2.val < res.2.2.val.length ∧ ∀ c, res.2.2.val[k.2.val]? = some (some c) → c.flow = k.1) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step causes next n res run from' keyed
      beta_reduce at run
      obtain ⟨⟨p, next1⟩, call, run1⟩ := bound run
      clear run
      have kept : next1.2 = keys ∧ ∀ k ∈ p, k ∈ keys.val := by
        obtain ⟨i, v⟩ := next
        dsimp only at from'
        subst from'
        change scalar.PendingCauses.take.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairFlowIdUsize.call_mut (i, v) () = _ at call
        unfold scalar.PendingCauses.take.closure.Insts.CoreOpsFunctionFnMutTupleOptionPairFlowIdUsize.call_mut at call
        change (if i = v.len then _ else _) = _ at call
        split at call
        · cases same call; exact ⟨rfl, by simp⟩
        · obtain ⟨_, _, call⟩ := bound call
          obtain ⟨_, _, call⟩ := bound call
          obtain ⟨k, look, call⟩ := bound call
          cases same call
          exact ⟨rfl, fun k' mem => by cases mem; exact List.mem_of_getElem? (looked look)⟩
      cases p with
      | none => cases same run1; exact ⟨by simp, keyed⟩
      | some k =>
      obtain ⟨key, position⟩ := k
      dsimp only at run1
      obtain ⟨b, differ, run2⟩ := bound run1
      clear run1
      cases b with
      | true => cases same run2; exact ⟨by simp, keyed⟩
      | false =>
        have eq : key = flow := by
          simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, bind_ok, ok.injEq] at differ
          exact UScalar.eq_of_val_eq (by simpa [UScalar.eq_equiv] using differ)
        simp only [Bool.false_eq_true, ite_false] at run2
        subst eq
        obtain ⟨⟨o1, put⟩, lend, run3⟩ := bound run2
        clear run2
        have here := kept.2 _ rfl
        obtain ⟨inside, own⟩ := keyed _ here
        obtain ⟨⟨_, _⟩, get, rfl, rfl⟩ := Protocols.success (Slice.index_mut_usize_spec causes position inside)
        cases same (get.symm.trans lend)
        have after : ∀ k ∈ keys.val, k.2.val < (causes.set position none).val.length ∧
            ∀ c, (causes.set position none).val[k.2.val]? = some (some c) → c.flow = k.1 := by
          intro k mem
          obtain ⟨inside', own'⟩ := keyed k mem
          refine ⟨by simpa using inside', fun c at' => own' c ?_⟩
          rw [Slice.set_val_eq, List.getElem?_set] at at'
          split at at'
          · simp at at'
          · exact at'
        simp only [core.option.Option.take, uncurry] at run3
        cases taken : causes.val[position.val] with
        | none =>
          rw [taken] at run3
          obtain ⟨_, _, run4⟩ := bound run3
          exact step _ _ _ res run4 kept.1 after
        | some c =>
          rw [taken] at run3
          cases same run3
          refine ⟨fun c' mem => ?_, after⟩
          cases mem
          exact own c (by rw [List.getElem?_eq_getElem inside, taken])
  exact all causes next n _ run from' keyed

/-- **A release takes a cause of its own sender**, and the other causes stay where they are found.
    The probe is only observation. -/
theorem cause_taken {p q : scalar.PendingCauses} {flow : event.FlowId} {probe probe' : stage_index.StageScanProbe}
    {o : Option scalar.PendingCollectiveProgress} (keyed : Keyed p)
    (run : scalar.PendingCauses.take p flow probe = ok (o, q, probe')) : (∀ c ∈ o, c.flow = flow) ∧ Keyed q := by
  unfold scalar.PendingCauses.take at run
  obtain ⟨⟨keys, b⟩, sort, run⟩ := bound run
  have perm : keys.val.Perm p.by_flow.val := by
    split at sort
    · cases same sort; exact .refl _
    · simp only [lift, bind_ok, uncurry] at sort
      obtain ⟨s, sorted, sort⟩ := bound sort
      cases same sort
      exact sorted_perm sorted
  try simp only [uncurry] at run
  obtain ⟨first, _, run⟩ := bound run
  simp only [lift, bind_ok, uncurry] at run
  obtain ⟨⟨⟨cause, examined⟩, s2⟩, take, run⟩ := bound run
  try simp only [uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  unfold scalar.stage.take at take
  obtain ⟨⟨o1, i1, c1⟩, loop, take⟩ := bound take
  cases same take
  exact take_loop rfl (fun k mem => keyed k (perm.mem_iff.mp mem)) loop

/-- The probe does not matter for what a release takes. -/
theorem take_blind {p q : scalar.PendingCauses} {flow : event.FlowId} {probe probe' : stage_index.StageScanProbe}
    {o : Option scalar.PendingCollectiveProgress} (other : stage_index.StageScanProbe)
    (run : scalar.PendingCauses.take p flow probe = ok (o, q, probe')) :
    scalar.PendingCauses.take p flow other = ok (o, q, other) := by
  unfold scalar.PendingCauses.take at run ⊢
  obtain ⟨⟨keys, b⟩, sort, run⟩ := bound run
  rw [sort, bind_ok]
  try simp only [uncurry] at run ⊢
  obtain ⟨first, find, run⟩ := bound run
  rw [find, bind_ok]
  simp only [lift, bind_ok, uncurry] at run ⊢
  obtain ⟨⟨⟨cause, examined⟩, s2⟩, take, run⟩ := bound run
  rw [take, bind_ok]
  try simp only [uncurry, stage_index.StageScanProbe.note, bind_ok] at run ⊢
  cases same run
  rfl

end DispatchProof.HostArm
