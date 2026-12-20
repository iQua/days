import Proof.Collective.Follow
import Proof.Collective.FlowSpec

/-! The single-server fold (`plan::fold`): a collective with a fold delay becomes a compute group
with its name (or the internal one), its hosts in rank order, the delay and its `after` list;
the others stay, in order. This is `FlowSpec.fold`. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

/-- The keys' contract (`vec::IntoIter::next`): each call returns the next collective of the
list the state stands for. -/
def KeysOk {T : Type} (KI : scenario.compile.plan.Keys T)
    (R : T → List scenario.compile.CollectiveKey → Prop) : Prop :=
  ∀ t k ks, R t (k :: ks) → ∃ t', KI.next t = ok (k, t') ∧ R t' ks

/-- A compute group as the fold specification states it. -/
def foldedOf (ck : scenario.compile.ComputeKey) : FlowSpec.Folded :=
  ⟨ck.name, ulist ck.hosts.val, ck.duration_ns.val, afterNamesOf ck.after⟩

/-- The fold delays as naturals, by index. -/
def delayAt (delays : List (Option U64)) (i : Nat) : Option Nat := (delays[i]?.getD none).map (·.val)

/-- The fold specification over the compiler's keys, with the fresh names `fresh`. -/
def foldSpec (fresh : Nat → String) (cs : List scenario.compile.CollectiveKey)
    (delays : List (Option U64)) :=
  FlowSpec.fold (·.name) (fun c => ulist c.sources.val) (fun c => afterNamesOf c.after) fresh cs
    (delayAt delays)

/-- The fold of the first `k` collectives. -/
def foldUpTo (fresh : Nat → String) (cs : List scenario.compile.CollectiveKey)
    (delays : List (Option U64)) (k : Nat) :
    List scenario.compile.CollectiveKey × List FlowSpec.Folded :=
  ((List.range k).filterMap fun i => if delayAt delays i = none then cs[i]? else none,
   (List.range k).filterMap fun i => (delayAt delays i).bind fun d => cs[i]?.map fun c =>
     ⟨c.name.getD (fresh i), ulist c.sources.val, d, afterNamesOf c.after⟩)

theorem foldUpTo_full (fresh : Nat → String) (cs : List scenario.compile.CollectiveKey)
    (delays : List (Option U64)) : foldUpTo fresh cs delays cs.length = foldSpec fresh cs delays :=
  rfl

theorem foldUpTo_none (fresh : Nat → String) (cs : List scenario.compile.CollectiveKey)
    (delays : List (Option U64)) (k : Nat) (hk : k < cs.length) (h : delayAt delays k = none) :
    foldUpTo fresh cs delays (k + 1) =
      ((foldUpTo fresh cs delays k).1 ++ [cs[k]], (foldUpTo fresh cs delays k).2) := by
  simp [foldUpTo, List.range_succ, List.filterMap_append, h, List.getElem?_eq_getElem hk]

theorem foldUpTo_some (fresh : Nat → String) (cs : List scenario.compile.CollectiveKey)
    (delays : List (Option U64)) (k : Nat) (hk : k < cs.length) (d : Nat)
    (h : delayAt delays k = some d) :
    foldUpTo fresh cs delays (k + 1) =
      ((foldUpTo fresh cs delays k).1, (foldUpTo fresh cs delays k).2 ++
        [⟨cs[k].name.getD (fresh k), ulist cs[k].sources.val, d, afterNamesOf cs[k].after⟩]) := by
  simp [foldUpTo, List.range_succ, List.filterMap_append, h, List.getElem?_eq_getElem hk]

theorem fold_loop_spec {T0 T1 : Type} (KI : scenario.compile.plan.Keys T0)
    (FI : scenario.compile.plan.Fresh T1) (fresh : T1) (freshName : Nat → String)
    (hF : ∀ i : Usize, FI.«name» fresh i = ok (freshName i.val))
    {R : T0 → List scenario.compile.CollectiveKey → Prop} (hK : KeysOk KI R)
    (cs : List scenario.compile.CollectiveKey) (delays : Slice (Option U64))
    (hlen : delays.val.length = cs.length)
    (base : List scenario.compile.ComputeKey)
    (hroom : base.length + cs.length < Usize.max) :
    ∀ (index : Usize) (keys : T0) (computes : alloc.vec.Vec scenario.compile.ComputeKey)
      (remaining : alloc.vec.Vec scenario.compile.CollectiveKey),
      index.val ≤ cs.length → R keys (cs.drop index.val) →
      remaining.val = (foldUpTo freshName cs delays.val index.val).1 →
      (∃ extra, computes.val = base ++ extra ∧
        extra.map foldedOf = (foldUpTo freshName cs delays.val index.val).2) →
      ∃ rem keys' comps, scenario.compile.plan.fold_loop KI FI keys delays fresh computes
          remaining index = ok (rem, keys', comps) ∧
        rem.val = (foldSpec freshName cs delays.val).1 ∧
        ∃ extra, comps.val = base ++ extra ∧
          extra.map foldedOf = (foldSpec freshName cs delays.val).2 := by
  intro index keys computes remaining hi hR hrem hcomp
  rw [scenario.compile.plan.fold_loop.eq_def]
  by_cases hl : index < Slice.len delays
  · have hl' : index.val < cs.length := by
      have : index.val < delays.val.length := by simpa [Slice.len] using hl
      omega
    simp only [hl, ite_true]
    rw [List.drop_eq_getElem_cons hl'] at hR
    obtain ⟨keys1, hk1, hR1⟩ := hK keys _ _ hR
    obtain ⟨d, hd, dv⟩ := success (Slice.index_usize_spec delays index (by
      simp [Slice.length]; omega))
    simp only [hk1, hd, bind_ok, uncurry_apply_pair]
    have dget : delayAt delays.val index.val = d.map (·.val) := by
      unfold delayAt; rw [List.getElem?_eq_getElem (by omega)]; simp [dv]
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := delays.property; simp [Slice.len] at hl; scalar_tac))
    have i1e : i1.val = index.val + 1 := by simpa using i1v
    obtain ⟨extra, hcv, hextra⟩ := hcomp
    have remlen : remaining.val.length ≤ index.val := by
      rw [hrem]; unfold foldUpTo
      exact (List.length_filterMap_le _ _).trans (by simp)
    have extralen : extra.length ≤ index.val := by
      have := congrArg List.length hextra
      rw [List.length_map] at this; rw [this]; unfold foldUpTo
      exact (List.length_filterMap_le _ _).trans (by simp)
    cases d with
    | none =>
      have hsucc := foldUpTo_none freshName cs delays.val index.val hl' (by rw [dget]; rfl)
      obtain ⟨rem1, hpush, rv⟩ := success (alloc.vec.Vec.push_spec remaining
        cs[index.val] (by scalar_tac))
      simp only [hpush, bind_ok, hi1, uncurry_apply_pair]
      refine fold_loop_spec KI FI fresh freshName hF hK cs delays hlen base hroom i1 keys1
        computes rem1 (by omega) (by rw [i1e]; exact hR1) ?_ ?_
      · rw [rv, i1e, hsucc, ← hrem]
      · exact ⟨extra, hcv, by rw [i1e, hsucc]; exact hextra⟩
    | some dur =>
      have hsucc := foldUpTo_some freshName cs delays.val index.val hl' dur.val (by rw [dget]; rfl)
      have hn := hF index
      unfold scenario.compile.plan.named
      cases hname : cs[index.val].name with
      | none =>
        simp only [hname, hn, bind_ok]
        obtain ⟨c1, hpush, cv⟩ := success (alloc.vec.Vec.push_spec computes
          ({ «name» := freshName index.val, hosts := cs[index.val].sources, duration_ns := dur,
             after := cs[index.val].after } : scenario.compile.ComputeKey) (by
            rw [hcv]; simp; omega))
        simp only [hpush, bind_ok, hi1, uncurry_apply_pair]
        refine fold_loop_spec KI FI fresh freshName hF hK cs delays hlen base hroom i1 keys1
          c1 remaining (by omega) (by rw [i1e]; exact hR1) ?_ ?_
        · rw [i1e, hsucc]; exact hrem
        · refine ⟨extra ++ [_], by rw [cv, hcv, List.append_assoc], ?_⟩
          rw [i1e, hsucc, List.map_append, hextra]
          simp [foldedOf, hname]
      | some nam =>
        simp only [hname, bind_ok]
        obtain ⟨c1, hpush, cv⟩ := success (alloc.vec.Vec.push_spec computes
          ({ «name» := nam, hosts := cs[index.val].sources, duration_ns := dur,
             after := cs[index.val].after } : scenario.compile.ComputeKey) (by
            rw [hcv]; simp; omega))
        simp only [hpush, bind_ok, hi1, uncurry_apply_pair]
        refine fold_loop_spec KI FI fresh freshName hF hK cs delays hlen base hroom i1 keys1
          c1 remaining (by omega) (by rw [i1e]; exact hR1) ?_ ?_
        · rw [i1e, hsucc]; exact hrem
        · refine ⟨extra ++ [_], by rw [cv, hcv, List.append_assoc], ?_⟩
          rw [i1e, hsucc, List.map_append, hextra]
          simp [foldedOf, hname]
  · have hend : index.val = cs.length := by
      have : ¬ index.val < delays.val.length := by simpa [Slice.len] using hl
      omega
    simp only [hl, ite_false]
    rw [hend, foldUpTo_full] at hrem hcomp
    exact ⟨_, _, _, rfl, hrem, hcomp⟩
termination_by index => cs.length - index.val
decreasing_by all_goals (simp_wf; omega)

/-- **The single-server fold.** For collectives `cs` and fold delays `delays` (one per
collective), `fold` returns the collectives without a delay, in order, and appends to
`computes`, in order, one compute group per folded ring: its name or the internal one, its hosts
in rank order, its delay and its `after` list (`FlowSpec.fold`). -/
theorem fold_spec {T0 T1 : Type} (KI : scenario.compile.plan.Keys T0)
    (FI : scenario.compile.plan.Fresh T1) (fresh : T1) (freshName : Nat → String)
    (hF : ∀ i : Usize, FI.«name» fresh i = ok (freshName i.val))
    {R : T0 → List scenario.compile.CollectiveKey → Prop} (hK : KeysOk KI R)
    (cs : List scenario.compile.CollectiveKey) (keys : T0) (hR : R keys cs)
    (delays : Slice (Option U64)) (hlen : delays.val.length = cs.length)
    (computes : alloc.vec.Vec scenario.compile.ComputeKey)
    (hroom : computes.val.length + cs.length < Usize.max) :
    ∃ rem keys' comps, scenario.compile.plan.fold KI FI keys delays fresh computes =
        ok (rem, keys', comps) ∧
      rem.val = (foldSpec freshName cs delays.val).1 ∧
      ∃ extra, comps.val = computes.val ++ extra ∧
        extra.map foldedOf = (foldSpec freshName cs delays.val).2 := by
  unfold scenario.compile.plan.fold
  simp only
  apply fold_loop_spec KI FI fresh freshName hF hK cs delays hlen computes.val hroom 0#usize
    keys computes _ (by simp) (by simpa using hR)
  · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, foldUpTo]
  · exact ⟨[], by simp, by simp [foldUpTo]⟩

end CollectiveProof
