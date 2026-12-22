import Proof.Dispatch.Drains

/-! # Resolving a popped event in the production node table

This includes the legacy linear search. Successful lookup identifies a
real entry even when its numeric ID is not a usable array index. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime EventProof FelProof.Live DaysExecutor

abbrev Descriptor := RustTime.image.NodeDescriptor

def descriptor (n : Descriptor) : NodeDescriptor where
  id := n.id.val
  kind := role n.kind
  stateSlot := n.state_slot.val

private theorem index_read {T : Type} {xs : Slice T} {i : Usize} {n : T}
    (guard : i < xs.len) (read : xs.index_usize i = ok n) :
    xs.val[i.val]? = some n := by
  have good : i.val < xs.val.length := guard
  obtain ⟨_, actual, rfl⟩ := Protocols.success (Slice.index_usize_spec xs i good)
  rw [← ok_injective (actual.symm.trans read)]
  exact List.getElem?_eq_getElem good

/-- The three continuations of the fast check share this loop invariant.
    Only a matching entry can terminate the scan in bounds. -/
private theorem fallback {T F : Type} (ops : core.ops.function.Fn F T Bool)
    (xs : Slice T) (f : F) (loop : Usize → Result Usize)
    (step : ∀ i, loop i = (do
      if i < xs.len then
        let t ← Slice.index_usize xs i
        let found ← ops.call f t
        if found then ok i else
          let j ← i + 1#usize
          loop j
      else ok i))
    (i endPos : Usize) (n : T) (run : loop i = ok endPos)
    (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) xs endPos =
      ok (some n)) : n ∈ xs.val ∧ ops.call f n = ok true := by
  have read : xs.val[endPos.val]? = some n := ok_injective get
  have endIn := List.getElem?_eq_some_iff.mp read
  rw [step] at run
  split at run
  next guard =>
    obtain ⟨t, atIndex, run⟩ := success_bind run
    obtain ⟨b, matchId, run⟩ := success_bind run
    cases b with
    | true =>
      simp only [↓reduceIte] at run
      cases ok_injective run
      have same := Option.some.inj ((index_read guard atIndex).symm.trans read)
      exact ⟨List.mem_of_getElem? read, same ▸ matchId⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      have available : i.val < xs.val.length := guard
      have cap := xs.property
      obtain ⟨j, add, inc⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      rw [add, bind_ok] at run
      have move : j.val = i.val + 1 := by simpa using inc
      exact fallback ops xs f loop step j endPos n run get
  next outside =>
    cases ok_injective run
    exact False.elim (outside endIn.choose)
termination_by xs.val.length - i.val
decreasing_by omega

theorem indexed {T F : Type} (ops : core.ops.function.Fn F T Bool)
    (xs : Slice T) (id : U64) (f : F) (n : T)
    (found : scalar.indexed_lookup ops xs id f = ok (some n)) :
    n ∈ xs.val ∧ ops.call f n = ok true := by
  unfold scalar.indexed_lookup at found
  obtain ⟨r, _, found⟩ := success_bind found
  cases r with
  | Err =>
    obtain ⟨endPos, scan, get⟩ := success_bind found
    exact fallback ops xs f _ (scalar.indexed_lookup_loop2.eq_def ops xs f) _ endPos n scan get
  | Ok i =>
    dsimp only at found
    split at found
    next guard =>
      obtain ⟨t, atIndex, found⟩ := success_bind found
      obtain ⟨b, matchId, found⟩ := success_bind found
      cases b with
      | true =>
        cases Option.some.inj (ok_injective found)
        exact ⟨List.mem_of_getElem? (index_read guard atIndex), matchId⟩
      | false =>
        obtain ⟨endPos, scan, get⟩ := success_bind found
        exact fallback ops xs f _ (scalar.indexed_lookup_loop0.eq_def ops xs f) _ endPos n scan get
    next =>
      obtain ⟨endPos, scan, get⟩ := success_bind found
      exact fallback ops xs f _ (scalar.indexed_lookup_loop1.eq_def ops xs f) _ endPos n scan get

theorem node_lookup {nodes : Slice Descriptor} {id : U64} {n : Descriptor}
    (found : scalar.node_descriptor nodes id = ok (.Ok n)) :
    n ∈ nodes.val ∧ n.id = id := by
  unfold scalar.node_descriptor at found
  obtain ⟨o, hit, found⟩ := success_bind found
  cases o with
  | none => simp at found
  | some v =>
    cases core.result.Result.Ok.inj (ok_injective found)
    obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ hit
    exact ⟨mem, of_decide_eq_true (ok_injective eq)⟩

theorem dispatch_target {nodes : Slice Descriptor} {a : Raw} {n : Descriptor}
    {h : model.TransitionHandler}
    (ran : scalar.dispatch_target nodes a = ok (.Ok (n, h))) :
    n ∈ nodes.val ∧ (descriptor n).id = a.target.val ∧
    model.resolve_transition (rustRole (descriptor n).kind) a.kind = ok (some h) ∧
    handler h = ((descriptor n).kind, kind a.kind) := by
  unfold scalar.dispatch_target at ran
  obtain ⟨r, got, ran⟩ := success_bind ran
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
  | Ok node =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨o, resolved, ran⟩ := success_bind ran
    cases o with
    | none => simp [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    | some chosen =>
      simp [core.option.Option.ok_or] at ran
      obtain ⟨rfl, rfl⟩ := ran
      obtain ⟨mem, id⟩ := node_lookup got
      have roleEq : rustRole (descriptor node).kind = node.kind := by
        simp only [descriptor]
        cases node.kind <;> rfl
      exact ⟨mem, congrArg UScalar.val id, by rw [roleEq]; exact resolved,
        (handler_iff ..).mp resolved⟩

end DispatchProof
