import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.EcmpEventLog
import Proof.Endpoints.Stride

/-! Bridge between LeanGuard's random flow-pair sampler (`sampleCanonicalFlowPairs` in
`lean/LeanGuard/Days/EcmpEventLog.lean`) and the endpoint specification (`EndpointSpec`).

On any unique host list fitting in `u32`, `sampleCanonicalFlowPairs` accepts if and only if
`EndpointSpec.refusal` is `none`, and its output satisfies `EndpointSpec.Distinct` (in
distinct-source shuffle mode) or `EndpointSpec.Samples` and `EndpointSpec.Batch` (in
independent pair-draw mode) for LeanGuard's deterministic `Xoshiro256` draw and shuffle
relations. -/

namespace EndpointGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog EndpointSpec
open private Xoshiro256 Xoshiro256.nextU64 Xoshiro256.nextU32 randomRangeU32 calcBoundU32
  sampleCanonicalFlowPairs from LeanGuard.Days.EcmpEventLog

private theorem range'_concat (a k : Nat) :
    List.range' a (k + 1) = List.range' a k ++ [a + k] := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append]
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem forIn_range_step {α : Type} (n : Nat) (init : α)
    (step : Nat → α → Id (ForInStep α)) (P : Nat → α → Prop)
    (base : P 0 init)
    (ind : ∀ i < n, ∀ s, P i s →
      (∃ s', step i s = pure (.yield s') ∧ P (i + 1) s') ∨
      (∃ s', step i s = pure (.done s') ∧ ∀ j, i ≤ j → j ≤ n → P j s')) :
    P n (forIn [0:n] init step : Id α) := by
  have loop (m i : Nat) (s : α) (len : i + m = n) (hs : P i s) :
      P n (forIn (List.range' i m) s step : Id α) := by
    induction m generalizing i s with
    | zero =>
      have : i = n := by omega
      subst i
      exact hs
    | succ m ih =>
      rw [List.range'_succ, List.forIn_cons]
      rcases ind i (by omega) s hs with ⟨s', hstep, hp⟩ | ⟨s', hstep, hdone⟩
      · rw [hstep]
        exact ih (i + 1) s' (by omega) hp
      · rw [hstep]
        exact hdone n (by omega) (Nat.le_refl _)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using loop n 0 init (by omega) base

private theorem forIn_except_eq_id {α β : Type} (xs : List α) (init : β)
    (step : α → β → ForInStep β) :
    (forIn xs init (fun x s => (pure (step x s) : Except String (ForInStep β)))) =
      .ok (forIn xs init (fun x s => (pure (step x s) : Id (ForInStep β)))) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    cases h : step x init with
    | done b => rfl
    | yield b => exact ih b

theorem nextU32_lt (r : Xoshiro256) : (Xoshiro256.nextU32 r).1 < 2 ^ 32 := by
  unfold Xoshiro256.nextU32
  dsimp only
  have h : ((Xoshiro256.nextU64 r).1 >>> 32).toNat = (Xoshiro256.nextU64 r).1.toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [h]
  have hlt : (Xoshiro256.nextU64 r).1.toNat < 2 ^ 64 := (Xoshiro256.nextU64 r).1.toBitVec.isLt
  omega

theorem randomRangeU32_lt (r : Xoshiro256) {bound : Nat} (pos : 0 < bound) (lt : bound < 2 ^ 32) :
    (randomRangeU32 r bound).1 < bound := by
  unfold randomRangeU32
  have hraw : (Xoshiro256.nextU32 r).1 < 2 ^ 32 := nextU32_lt r
  have hb0 : (bound == 0) = false := beq_false_of_ne (by omega)
  have hb32 : (bound == 2 ^ 32) = false := beq_false_of_ne (by omega)
  simp only [hb0, hb32, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have haux : ∀ (raw : Nat), raw < 2 ^ 32 →
      raw * bound / 2 ^ 32 < bound ∧
      (raw * bound % 2 ^ 32 > (2 ^ 32 - bound) % 2 ^ 32 →
        raw * bound / 2 ^ 32 + 1 < bound) := by
    intro raw hraw'
    have hneg : (2 ^ 32 - bound) % 2 ^ 32 = 2 ^ 32 - bound := Nat.mod_eq_of_lt (by omega)
    have hdivmod : raw * bound / 2 ^ 32 * 2 ^ 32 + raw * bound % 2 ^ 32 = raw * bound := by
      rw [Nat.mul_comm _ (2 ^ 32)]
      exact Nat.div_add_mod (raw * bound) (2 ^ 32)
    have hmul : raw * bound ≤ (2 ^ 32 - 1) * bound := Nat.mul_le_mul_right bound (by omega)
    have hbound : (2 ^ 32 - 1) * bound = (bound - 1) * 2 ^ 32 + (2 ^ 32 - bound) := by
      have h1 : (2 ^ 32 - 1) * bound + bound = 2 ^ 32 * bound := by
        rw [← Nat.succ_mul]
      have h2 : (bound - 1) * 2 ^ 32 + 2 ^ 32 = bound * 2 ^ 32 := by
        rw [← Nat.succ_mul, show (bound - 1).succ = bound by omega]
      rw [Nat.mul_comm (2 ^ 32) bound] at h1
      omega
    have hres : raw * bound / 2 ^ 32 < bound := by
      refine Nat.lt_of_not_le fun hge => ?_
      have h1 : bound * 2 ^ 32 ≤ raw * bound / 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_le_mul_right (2 ^ 32) hge
      have h2 : (bound - 1) * 2 ^ 32 + 2 ^ 32 = bound * 2 ^ 32 := by
        rw [← Nat.succ_mul, show (bound - 1).succ = bound by omega]
      omega
    refine ⟨hres, fun hgt => ?_⟩
    refine Nat.lt_of_not_le fun hge => ?_
    have heq : raw * bound / 2 ^ 32 = bound - 1 := by omega
    rw [heq] at hdivmod
    omega
  obtain ⟨hres, hinc⟩ := haux (Xoshiro256.nextU32 r).1 hraw
  split
  · rename_i hgt
    have := hinc hgt
    split <;> dsimp only <;> omega
  · exact hres

theorem calcBoundU32_spec {m : Nat} (pos : 1 ≤ m) (lt : m < 2 ^ 32) :
    let bc := calcBoundU32 m
    1 ≤ bc.2 ∧ 0 < bc.1 ∧ bc.1 < 2 ^ 32 ∧ bc.1 = (List.range' m bc.2).prod := by
  have inv : ∀ (s : Nat × Nat),
      (m < s.2 ∧ s.1 < 2 ^ 32 ∧ s.1 = (List.range' m (s.2 - m)).prod) →
      1 ≤ s.2 - m ∧ 0 < s.1 ∧ s.1 < 2 ^ 32 ∧ s.1 = (List.range' m (s.2 - m)).prod := by
    rintro ⟨p, c⟩ ⟨hmc, hlt, hprod⟩
    refine ⟨by omega, ?_, hlt, hprod⟩
    rw [hprod]
    have : ∀ a k, 1 ≤ a → 0 < (List.range' a k).prod := by
      intro a k ha
      induction k generalizing a with
      | zero => simp
      | succ k ih =>
        rw [List.range'_succ, List.prod_cons]
        exact Nat.mul_pos (by omega) (ih (a + 1) (by omega))
    exact this m (c - m) pos
  have hloop :
      let s := (forIn [0:16] (m, m + 1) fun _ (s : Nat × Nat) =>
        if s.1 * s.2 < 2 ^ 32 then pure (.yield (s.1 * s.2, s.2 + 1))
        else pure (.done s) : Id (Nat × Nat))
      m < s.2 ∧ s.1 < 2 ^ 32 ∧ s.1 = (List.range' m (s.2 - m)).prod := by
    refine forIn_range_step 16 (m, m + 1) _ (fun _ s =>
      m < s.2 ∧ s.1 < 2 ^ 32 ∧ s.1 = (List.range' m (s.2 - m)).prod) ?_ ?_
    · refine ⟨by omega, lt, ?_⟩
      simp [show m + 1 - m = 1 by omega]
    · intro i _ ⟨p, c⟩ ⟨hmc, hlt, hprod⟩
      by_cases h : p * c < 2 ^ 32
      · left
        refine ⟨(p * c, c + 1), by simp [h], by omega, h, ?_⟩
        have hsub : c + 1 - m = (c - m) + 1 := by omega
        dsimp only at hprod ⊢
        rw [hsub, range'_concat, List.prod_append, List.prod_singleton,
          show m + (c - m) = c by omega, hprod]
      · right
        exact ⟨(p, c), by simp [h], fun _ _ _ => ⟨hmc, hlt, hprod⟩⟩
  have hdef : calcBoundU32 m =
      let s := (forIn [0:16] (m, m + 1) fun _ (s : Nat × Nat) =>
        if s.1 * s.2 < 2 ^ 32 then pure (.yield (s.1 * s.2, s.2 + 1))
        else pure (.done s) : Id (Nat × Nat))
      (s.1, s.2 - m) := by
    unfold calcBoundU32
    rfl
  rw [hdef]
  exact inv _ hloop

/-! ## Independent two-index sampling (`distinctSource = false`) -/

/-- One Floyd two-index draw in `sampleCanonicalFlowPairs`. -/
def guardDrawStep (r : Xoshiro256) (len : Nat) : (Nat × Nat) × Xoshiro256 :=
  let (t0, r1) := randomRangeU32 r (len - 1)
  let (t1, r2) := randomRangeU32 r1 len
  let i0 := if t0 == t1 then len - 1 else t0
  ((i0, t1), r2)

/-- LeanGuard's deterministic two-index draw relation for `EndpointSpec.Samples`. -/
def guardDraw (r : Xoshiro256) (len i j : Nat) (r' : Xoshiro256) : Prop :=
  2 ≤ len ∧ len < 2 ^ 32 ∧ guardDrawStep r len = ((i, j), r')

theorem guardDraw_valid {r r' : Xoshiro256} {len i j : Nat} (h : guardDraw r len i j r') :
    i < len ∧ j < len ∧ i ≠ j := by
  obtain ⟨h2, hlt, hstep⟩ := h
  unfold guardDrawStep at hstep
  have ht0 : (randomRangeU32 r (len - 1)).1 < len - 1 :=
    randomRangeU32_lt r (by omega) (by omega)
  have ht1 : (randomRangeU32 (randomRangeU32 r (len - 1)).2 len).1 < len :=
    randomRangeU32_lt _ (by omega) hlt
  simp only [Prod.mk.injEq] at hstep
  obtain ⟨⟨rfl, rfl⟩, _⟩ := hstep
  split <;> rename_i heq
  · simp only [beq_iff_eq] at heq
    omega
  · simp only [beq_iff_eq] at heq
    omega

private def indepStep (hostIds : Array Nat) (_ : Nat) (s : Xoshiro256 × Array (Nat × Nat)) :
    ForInStep (Xoshiro256 × Array (Nat × Nat)) :=
  let ((i0, t1), r2) := guardDrawStep s.1 hostIds.size
  .yield (r2, s.2.push (hostIds[i0]!, hostIds[t1]!))

private def indepRec (hostIds : Array Nat) :
    Nat → Xoshiro256 → List (Nat × Nat) × Xoshiro256
  | 0, r => ([], r)
  | k + 1, r =>
    let ((i0, t1), r2) := guardDrawStep r hostIds.size
    let (rest, rEnd) := indepRec hostIds k r2
    ((hostIds[i0]!, hostIds[t1]!) :: rest, rEnd)

private theorem array_push_append {α : Type} (a : Array α) (x : α) (xs : List α) :
    a.push x ++ xs.toArray = a ++ (x :: xs).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem indep_forIn_eq (hostIds : Array Nat) (start k : Nat)
    (r : Xoshiro256) (acc : Array (Nat × Nat)) :
    (forIn (List.range' start k) (r, acc) (fun i s => (pure (indepStep hostIds i s) : Id _))) =
      let res := indepRec hostIds k r
      (res.2, acc ++ res.1.toArray) := by
  induction k generalizing start r acc with
  | zero => simp [indepRec]; rfl
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    change (forIn (List.range' (start + 1) k)
      ((guardDrawStep r hostIds.size).2,
        acc.push (hostIds[(guardDrawStep r hostIds.size).1.1]!,
          hostIds[(guardDrawStep r hostIds.size).1.2]!))
      (fun i s => (pure (indepStep hostIds i s) : Id _))) = _
    rw [ih]
    dsimp only [indepRec]
    exact congrArg (Prod.mk _) (array_push_append _ _ _)

private theorem indepRec_samples (hostIds : Array Nat) (count : Nat) (rng : Xoshiro256)
    (nodup : hostIds.toList.Nodup) (h2 : 2 ≤ hostIds.size) (hlt : hostIds.size < 2 ^ 32) :
    let res := indepRec hostIds count rng
    Samples guardDraw hostIds.toList rng res.1 res.2 ∧
    Batch hostIds.toList count res.1 := by
  induction count generalizing rng with
  | zero => exact ⟨.empty, ⟨rfl, by simp [indepRec]⟩⟩
  | succ k ih =>
    dsimp only [indepRec]
    have hdraw : guardDraw rng hostIds.size
        (guardDrawStep rng hostIds.size).1.1
        (guardDrawStep rng hostIds.size).1.2
        (guardDrawStep rng hostIds.size).2 :=
      ⟨h2, hlt, rfl⟩
    obtain ⟨hi0, ht1, hne⟩ := guardDraw_valid hdraw
    have hi0' : (guardDrawStep rng hostIds.size).1.1 < hostIds.toList.length := by simpa using hi0
    have ht1' : (guardDrawStep rng hostIds.size).1.2 < hostIds.toList.length := by simpa using ht1
    obtain ⟨hsamp, hbatch⟩ := ih (guardDrawStep rng hostIds.size).2
    have hget0 : hostIds.toList[(guardDrawStep rng hostIds.size).1.1]? =
        some hostIds[(guardDrawStep rng hostIds.size).1.1]! := by
      rw [List.getElem?_eq_getElem hi0', getElem!_pos hostIds _ hi0]
      rfl
    have hget1 : hostIds.toList[(guardDrawStep rng hostIds.size).1.2]? =
        some hostIds[(guardDrawStep rng hostIds.size).1.2]! := by
      rw [List.getElem?_eq_getElem ht1', getElem!_pos hostIds _ ht1]
      rfl
    refine ⟨.next (by simpa using hdraw) hget0 hget1 hsamp, ?_⟩
    refine ⟨by simp [hbatch.count], ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨List.mem_of_getElem? hget0, List.mem_of_getElem? hget1, ?_⟩
      intro heq
      have h0 : hostIds.toList[(guardDrawStep rng hostIds.size).1.1]'hi0' =
          hostIds[(guardDrawStep rng hostIds.size).1.1]! := by
        rw [getElem!_pos hostIds _ hi0]; rfl
      have h1 : hostIds.toList[(guardDrawStep rng hostIds.size).1.2]'ht1' =
          hostIds[(guardDrawStep rng hostIds.size).1.2]! := by
        rw [getElem!_pos hostIds _ ht1]; rfl
      rw [← h0, ← h1] at heq
      exact hne (nodup.getElem_inj.mp heq)
    · exact hbatch.valid p hp

theorem samples_unique {hosts : List Nat} {rng rng1 rng2 : Xoshiro256}
    {ps1 ps2 : List Pair} (hlen : ps1.length = ps2.length)
    (h1 : Samples guardDraw hosts rng ps1 rng1)
    (h2 : Samples guardDraw hosts rng ps2 rng2) :
    ps1 = ps2 ∧ rng1 = rng2 := by
  induction h1 generalizing ps2 rng2 with
  | empty =>
    cases h2 with
    | empty => exact ⟨rfl, rfl⟩
    | next => simp at hlen
  | next hd1 hs1 ht1 rest1 ih =>
    cases h2 with
    | empty => simp at hlen
    | next hd2 hs2 ht2 rest2 =>
      have hstep := hd1.2.2.symm.trans hd2.2.2
      simp only [Prod.mk.injEq] at hstep
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hstep
      rw [hs1] at hs2
      rw [ht1] at ht2
      cases hs2
      cases ht2
      obtain ⟨hps, hr⟩ := ih (by simpa using hlen) rest2
      exact ⟨congrArg _ hps, hr⟩

/-! ## Distinct-source shuffle (`distinctSource = true`) -/

private abbrev ShuffleState := Xoshiro256 × Array Nat × Nat × Nat × Nat

private def shuffleStepPure (i : Nat) (s : ShuffleState) : ForInStep ShuffleState :=
  let (r, sources, n, chunk, rem) := s
  let nextN := n + 1
  let (r, chunk, rem) :=
    if rem == 0 then
      let (bound, cnt) := calcBoundU32 nextN
      let (c, r') := randomRangeU32 r bound
      (r', c, cnt - 1)
    else
      (r, chunk, rem - 1)
  let idx := if rem == 0 then chunk else chunk % nextN
  let chunk := if rem != 0 then chunk / nextN else chunk
  let n := nextN
  let tmp := sources[i]!
  let sources := sources.set! i sources[idx]!
  let sources := sources.set! idx tmp
  .yield (r, sources, n, chunk, rem)

/-- LeanGuard's deterministic Fisher–Yates / `IncreasingUniform` shuffle. -/
def guardShuffle (hostIds : Array Nat) (rng : Xoshiro256) : List Nat × Xoshiro256 :=
  let s : ShuffleState := forIn (m := Id) [0:hostIds.size] ((rng, hostIds, 0, 0, 1) : ShuffleState)
    (fun i s => pure (shuffleStepPure i s))
  (s.2.1.toList, s.1)

/-- LeanGuard's shuffle relation for `FlowSpec.Calls`. -/
def guardShuffleRel (rng : Xoshiro256) (hosts : List Nat)
    (rng' : Xoshiro256) (order : List Nat) : Prop :=
  guardShuffle hosts.toArray rng = (order, rng')

private theorem list_swap_perm (xs : List Nat) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  have swap_lt : ∀ (ys : List Nat) (a b : Nat) (ha : a < ys.length) (hb : b < ys.length),
      a < b → ((ys.set a ys[b]).set b ys[a]).Perm ys := by
    intro ys a b ha hb hab
    have hsplit : ys = ys.take a ++ ys[a] :: ys.drop (a + 1) := by
      have := List.take_append_drop a ys
      rw [List.drop_eq_getElem_cons ha] at this
      exact this.symm
    have hd_len : b - (a + 1) < (ys.drop (a + 1)).length := by
      rw [List.length_drop]; omega
    have hysb : (ys.drop (a + 1))[b - (a + 1)] = ys[b] := by
      rw [List.getElem_drop]
      congr 1; omega
    have hdrop : ys.drop (a + 1) =
        (ys.drop (a + 1)).take (b - (a + 1)) ++ ys[b] :: (ys.drop (a + 1)).drop (b - a) := by
      have := List.take_append_drop (b - (a + 1)) (ys.drop (a + 1))
      rw [List.drop_eq_getElem_cons hd_len, hysb, show b - (a + 1) + 1 = b - a by omega] at this
      exact this.symm
    let p := ys.take a
    let m := (ys.drop (a + 1)).take (b - (a + 1))
    let q := (ys.drop (a + 1)).drop (b - a)
    have hp : p.length = a := List.length_take_of_le (by omega)
    have hm : m.length = b - (a + 1) := List.length_take_of_le (by rw [List.length_drop]; omega)
    have hdecomp : ys = p ++ ys[a] :: (m ++ ys[b] :: q) := by
      have := hsplit
      rw [hdrop] at this
      exact this
    have hset1 : ys.set a ys[b] = p ++ ys[b] :: (m ++ ys[b] :: q) := by
      have h := congrArg (fun l => l.set a ys[b]) hdecomp
      rw [List.set_append, ite_eq_right (by omega), hp, Nat.sub_self, List.set_cons_zero] at h
      exact h
    have hset2 : (ys.set a ys[b]).set b ys[a] = p ++ ys[b] :: (m ++ ys[a] :: q) := by
      rw [hset1, List.set_append, ite_eq_right (by omega), hp,
        show b - a = (b - (a + 1)) + 1 by omega, List.set_cons_succ,
        List.set_append, ite_eq_right (by omega), hm, Nat.sub_self, List.set_cons_zero]
    rw [hset2]
    have hmid : (p ++ ys[b] :: (m ++ ys[a] :: q)).Perm (p ++ ys[a] :: (m ++ ys[b] :: q)) := by
      apply List.Perm.append_left
      have h1 : (ys[b] :: (m ++ ys[a] :: q)).Perm (m ++ ys[b] :: ys[a] :: q) :=
        List.perm_middle.symm
      have h2 : (ys[a] :: (m ++ ys[b] :: q)).Perm (m ++ ys[a] :: ys[b] :: q) :=
        List.perm_middle.symm
      exact h1.trans ((List.Perm.append_left m (List.Perm.swap _ _ _)).trans h2.symm)
    exact hmid.trans (by rw [← hdecomp])
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · exact swap_lt xs i j hi hj hij
  · simp [List.set_getElem_self hi]
  · have hcomm : (xs.set i xs[j]).set j xs[i] = (xs.set j xs[i]).set i xs[j] :=
      List.set_comm xs[j] xs[i] (Nat.ne_of_gt hji)
    rw [hcomm]
    exact swap_lt xs j i hj hi hji

private theorem swap_perm (a : Array Nat) {i j : Nat} (hi : i < a.size) (hj : j < a.size) :
    ((a.setIfInBounds i a[j]!).setIfInBounds j a[i]!).toList.Perm a.toList := by
  have hi' : i < a.toList.length := by simpa using hi
  have hj' : j < a.toList.length := by simpa using hj
  rw [Array.toList_setIfInBounds, Array.toList_setIfInBounds,
    getElem!_pos a j hj, getElem!_pos a i hi]
  exact list_swap_perm a.toList hi' hj'

theorem guardShuffle_perm (hostIds : Array Nat) (rng : Xoshiro256) (hlt : hostIds.size < 2 ^ 32) :
    (guardShuffle hostIds rng).1.Perm hostIds.toList := by
  let P (i : Nat) (s : ShuffleState) : Prop :=
    let (_, sources, n, chunk, rem) := s
    sources.size = hostIds.size ∧
    sources.toList.Perm hostIds.toList ∧
    n = i ∧
    (rem = 0 ∨ chunk < (List.range' (i + 1) rem).prod)
  have hrun : P hostIds.size
      (forIn (m := Id) [0:hostIds.size] ((rng, hostIds, 0, 0, 1) : ShuffleState)
        (fun i s => pure (shuffleStepPure i s))) := by
    refine forIn_range_step hostIds.size _ (fun i s => (pure (shuffleStepPure i s) : Id _)) P ?_ ?_
    · refine ⟨rfl, List.Perm.refl _, rfl, Or.inr ?_⟩
      simp
    · rintro i hi ⟨r, sources, n, chunk, rem⟩ ⟨hsz, hperm, hn, hrem⟩
      subst n
      left
      refine ⟨_, rfl, ?_⟩
      dsimp only [shuffleStepPure]
      have hprod_step : ∀ (a k : Nat), 1 ≤ k →
          (List.range' a k).prod = a * (List.range' (a + 1) (k - 1)).prod := by
        intro a k hk
        cases k with
        | zero => omega
        | succ k' => simp [List.range'_succ]
      have hstep :
          let st :=
            if rem == 0 then
              let (bound, cnt) := calcBoundU32 (i + 1)
              let (c, r') := randomRangeU32 r bound
              (r', c, cnt - 1)
            else
              (r, chunk, rem - 1)
          (if st.2.2 == 0 then st.2.1 else st.2.1 % (i + 1)) < i + 1 ∧
          (st.2.2 = 0 ∨
            (if st.2.2 != 0 then st.2.1 / (i + 1) else st.2.1) < (List.range' (i + 2) st.2.2).prod) := by
        by_cases hz : rem = 0
        · simp only [hz, beq_self_eq_true, ↓reduceIte]
          have hcb := calcBoundU32_spec (m := i + 1) (by omega) (by omega)
          have hltc : (randomRangeU32 r (calcBoundU32 (i + 1)).1).1 <
              (i + 1) * (List.range' (i + 2) ((calcBoundU32 (i + 1)).2 - 1)).prod := by
            have h1 := randomRangeU32_lt r hcb.2.1 hcb.2.2.1
            have h2 := hcb.2.2.2.trans (hprod_step (i + 1) (calcBoundU32 (i + 1)).2 hcb.1)
            exact Nat.lt_of_lt_of_eq h1 h2
          by_cases hc1 : (calcBoundU32 (i + 1)).2 - 1 = 0
          · simp only [hc1, beq_self_eq_true, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true]
            rw [hc1, List.range'_zero, List.prod_nil, Nat.mul_one] at hltc
            exact ⟨hltc, Or.inl trivial⟩
          · have hbeq : ((calcBoundU32 (i + 1)).2 - 1 == 0) = false := beq_false_of_ne hc1
            have hbne : ((calcBoundU32 (i + 1)).2 - 1 != 0) = true := by simp [hc1]
            simp only [hbeq, hbne, Bool.false_eq_true, ↓reduceIte]
            refine ⟨Nat.mod_lt _ (by omega), Or.inr ?_⟩
            exact Nat.div_lt_of_lt_mul (Nat.mul_comm (i + 1) _ ▸ hltc)
        · have hbeq : (rem == 0) = false := beq_false_of_ne hz
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have hltc : chunk < (i + 1) * (List.range' (i + 2) (rem - 1)).prod := by
            have h1 : chunk < (List.range' (i + 1) rem).prod := hrem.resolve_left hz
            exact Nat.lt_of_lt_of_eq h1 (hprod_step (i + 1) rem (by omega))
          by_cases hr1 : rem - 1 = 0
          · simp only [hr1, beq_self_eq_true, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true]
            rw [hr1, List.range'_zero, List.prod_nil, Nat.mul_one] at hltc
            exact ⟨hltc, Or.inl trivial⟩
          · have hbeq1 : (rem - 1 == 0) = false := beq_false_of_ne hr1
            have hbne1 : (rem - 1 != 0) = true := by simp [hr1]
            simp only [hbeq1, hbne1, Bool.false_eq_true, ↓reduceIte]
            refine ⟨Nat.mod_lt _ (by omega), Or.inr ?_⟩
            exact Nat.div_lt_of_lt_mul (Nat.mul_comm (i + 1) _ ▸ hltc)
      have hidx_lt :
          (let st :=
            if rem == 0 then
              let (bound, cnt) := calcBoundU32 (i + 1)
              let (c, r') := randomRangeU32 r bound
              (r', c, cnt - 1)
            else
              (r, chunk, rem - 1)
           if st.2.2 == 0 then st.2.1 else st.2.1 % (i + 1)) < sources.size :=
        Nat.lt_of_lt_of_le hstep.1 (by omega)
      have hi_lt : i < sources.size := by omega
      exact ⟨by simp [hsz], (swap_perm sources hi_lt hidx_lt).trans hperm, rfl, hstep.2⟩
  exact hrun.2.1

private theorem stride_loop_eq (sources : Array Nat) (count : Nat) (hcount : count ≤ sources.size) :
    (forIn [0:count] (#[] : Array (Nat × Nat)) fun i pairs =>
      (pure (ForInStep.yield (pairs.push (sources[i]!,
        sources[(i + sources.size / 2) % sources.size]!))) : Id _)).toList =
    stride sources.toList count := by
  exact forIn_range_step count (#[] : Array (Nat × Nat))
    (fun i pairs => (pure (ForInStep.yield (pairs.push (sources[i]!,
      sources[(i + sources.size / 2) % sources.size]!))) : Id _))
    (fun k pairs => pairs.toList = stride sources.toList k)
    (by simp [stride])
    (fun i hi pairs hinv => by
      left
      refine ⟨_, rfl, ?_⟩
      have his : i < sources.toList.length := by simpa using Nat.lt_of_lt_of_le hi hcount
      have hmod : (i + sources.size / 2) % sources.size < sources.size :=
        Nat.mod_lt _ (by omega)
      rw [Array.toList_push, hinv, stride_succ his]
      congr 1
      simp only [List.cons.injEq, Prod.mk.injEq, and_true]
      rw [getElem!_pos sources i (by omega), getElem!_pos sources _ hmod]
      exact ⟨rfl, rfl⟩)

private theorem sample_lt2_err (hostIds : Array Nat) (distinctSource : Bool)
    (rng : Xoshiro256) (count : Nat) (h2 : hostIds.size < 2) :
    sampleCanonicalFlowPairs hostIds distinctSource rng count =
      .error "flow sets require at least two configured host attachments" := by
  unfold sampleCanonicalFlowPairs
  simp only [h2, ↓reduceIte]
  rfl

private theorem sample_ge32_err (hostIds : Array Nat) (distinctSource : Bool)
    (rng : Xoshiro256) (count : Nat) (h2 : ¬ hostIds.size < 2) (h32 : hostIds.size ≥ 2 ^ 32) :
    sampleCanonicalFlowPairs hostIds distinctSource rng count =
      .error "flow-set host count exceeds u32" := by
  unfold sampleCanonicalFlowPairs
  simp only [h2, h32, ↓reduceIte]
  rfl

private theorem sample_gt_err (hostIds : Array Nat) (rng : Xoshiro256) (count : Nat)
    (h2 : ¬ hostIds.size < 2) (h32 : ¬ hostIds.size ≥ 2 ^ 32) (hc : count > hostIds.size) :
    sampleCanonicalFlowPairs hostIds true rng count =
      .error s!"flow count {count} exceeds the {hostIds.size} distinct source hosts available" := by
  unfold sampleCanonicalFlowPairs
  simp only [h2, h32, hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  rfl

private theorem sample_indep_eq (hostIds : Array Nat) (rng : Xoshiro256) (count : Nat)
    (h2 : 2 ≤ hostIds.size) (hlt : hostIds.size < 2 ^ 32) :
    sampleCanonicalFlowPairs hostIds false rng count =
      let res := indepRec hostIds count rng
      .ok (res.1.toArray, res.2) := by
  unfold sampleCanonicalFlowPairs
  have hlt2 : ¬ hostIds.size < 2 := by omega
  have hge32 : ¬ hostIds.size ≥ 2 ^ 32 := by omega
  simp only [hlt2, hge32, ↓reduceIte, Bool.not_false]
  change (do
    let s ← forIn [0:count] (rng, (#[] : Array (Nat × Nat)))
      (fun i s => (pure (indepStep hostIds i s) : Except String _))
    pure (s.2, s.1)) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_except_eq_id]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [indep_forIn_eq]
  simp only [Array.empty_append, pure, Except.pure, bind, Except.bind]

private theorem shuffle_step_match (i : Nat) (s : ShuffleState) :
    (let (r, sources, n, chunk, rem) := s
     let nextN := n + 1
     (do
       let (r, chunk, rem) ←
         if (rem == 0) = true then
           let (bound, cnt) := calcBoundU32 nextN
           let (c, r') := randomRangeU32 r bound
           pure (r', c, cnt - 1)
         else pure (r, chunk, rem - 1)
       let idx := if (rem == 0) = true then chunk else chunk % nextN
       let chunk ← if (rem != 0) = true then pure (chunk / nextN) else pure chunk
       let tmp := sources[i]!
       let sources := sources.set! i sources[idx]!
       let sources := sources.set! idx tmp
       pure (ForInStep.yield (r, sources, nextN, chunk, rem))) : Except String (ForInStep ShuffleState)) =
    pure (shuffleStepPure i s) := by
  rcases s with ⟨r, sources, n, chunk, rem⟩
  dsimp only [shuffleStepPure]
  split <;> simp only [bind, Except.bind, pure, Except.pure] <;> split <;> rfl

private theorem sample_distinct_eq (hostIds : Array Nat) (rng : Xoshiro256) (count : Nat)
    (h2 : 2 ≤ hostIds.size) (hlt : hostIds.size < 2 ^ 32) (hc : count ≤ hostIds.size) :
    sampleCanonicalFlowPairs hostIds true rng count =
      let (order, r') := guardShuffle hostIds rng
      .ok ((stride order count).toArray, r') := by
  unfold sampleCanonicalFlowPairs
  have hlt2 : ¬ hostIds.size < 2 := by omega
  have hge32 : ¬ hostIds.size ≥ 2 ^ 32 := by omega
  have hgt : ¬ count > hostIds.size := by omega
  simp only [hlt2, hge32, hgt, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  let shufId : ShuffleState :=
    forIn (m := Id) [0:hostIds.size] ((rng, hostIds, 0, 0, 1) : ShuffleState)
      (fun i s => pure (shuffleStepPure i s))
  have hshuf :
      (forIn [0:hostIds.size] ((rng, hostIds, 0, 0, 1) : ShuffleState) fun i s =>
        let (r, sources, n, chunk, rem) := s
        let nextN := n + 1
        (do
          let (r, chunk, rem) ←
            if (rem == 0) = true then
              let (bound, cnt) := calcBoundU32 nextN
              let (c, r') := randomRangeU32 r bound
              pure (r', c, cnt - 1)
            else pure (r, chunk, rem - 1)
          let idx := if (rem == 0) = true then chunk else chunk % nextN
          let chunk ← if (rem != 0) = true then pure (chunk / nextN) else pure chunk
          let tmp := sources[i]!
          let sources := sources.set! i sources[idx]!
          let sources := sources.set! idx tmp
          pure (ForInStep.yield (r, sources, nextN, chunk, rem)) :
            Except String (ForInStep ShuffleState))) =
      .ok shufId := by
    have hfun : (fun i s =>
        let (r, sources, n, chunk, rem) := s
        let nextN := n + 1
        (do
          let (r, chunk, rem) ←
            if (rem == 0) = true then
              let (bound, cnt) := calcBoundU32 nextN
              let (c, r') := randomRangeU32 r bound
              pure (r', c, cnt - 1)
            else pure (r, chunk, rem - 1)
          let idx := if (rem == 0) = true then chunk else chunk % nextN
          let chunk ← if (rem != 0) = true then pure (chunk / nextN) else pure chunk
          let tmp := sources[i]!
          let sources := sources.set! i sources[idx]!
          let sources := sources.set! idx tmp
          pure (ForInStep.yield (r, sources, nextN, chunk, rem)) :
            Except String (ForInStep ShuffleState))) =
        (fun i s => (pure (shuffleStepPure i s) : Except String (ForInStep ShuffleState))) := by
      funext i s
      exact shuffle_step_match i s
    rw [hfun, Std.Legacy.Range.forIn_eq_forIn_range']
    change _ = Except.ok (forIn (m := Id) [0:hostIds.size] _ _)
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact forIn_except_eq_id _ _ _
  have hbind :
      (do
        let s ← forIn [0:hostIds.size] ((rng, hostIds, 0, 0, 1) : ShuffleState) fun i s =>
          let (r, sources, n, chunk, rem) := s
          let nextN := n + 1
          (do
            let (r, chunk, rem) ←
              if (rem == 0) = true then
                let (bound, cnt) := calcBoundU32 nextN
                let (c, r') := randomRangeU32 r bound
                pure (r', c, cnt - 1)
              else pure (r, chunk, rem - 1)
            let idx := if (rem == 0) = true then chunk else chunk % nextN
            let chunk ← if (rem != 0) = true then pure (chunk / nextN) else pure chunk
            let tmp := sources[i]!
            let sources := sources.set! i sources[idx]!
            let sources := sources.set! idx tmp
            pure (ForInStep.yield (r, sources, nextN, chunk, rem)) :
              Except String (ForInStep ShuffleState))
        let pairs ← forIn [0:count] (#[] : Array (Nat × Nat)) fun i pairs =>
          (pure (ForInStep.yield (pairs.push (s.2.1[i]!,
            s.2.1[(i + hostIds.size / 2) % hostIds.size]!))) : Except String _)
        pure (pairs, s.1)) =
      let (order, r') := guardShuffle hostIds rng
      .ok ((stride order count).toArray, r') := by
    rw [hshuf]
    simp only [bind, Except.bind, pure, Except.pure]
    have hperm : shufId.2.1.toList.Perm hostIds.toList := guardShuffle_perm hostIds rng hlt
    have hsz : shufId.2.1.size = hostIds.size := by simpa using hperm.length_eq
    change (do
      let pairs ← forIn [0:count] (#[] : Array (Nat × Nat)) fun i pairs =>
        (pure (ForInStep.yield (pairs.push (shufId.2.1[i]!,
          shufId.2.1[(i + hostIds.size / 2) % hostIds.size]!))) : Except String _)
      pure (pairs, shufId.1)) = .ok ((stride shufId.2.1.toList count).toArray, shufId.1)
    rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_except_eq_id]
    have hloop :
        (forIn (m := Id) (List.range' 0 count) (#[] : Array (Nat × Nat)) fun i pairs =>
          pure (ForInStep.yield (pairs.push (shufId.2.1[i]!,
            shufId.2.1[(i + hostIds.size / 2) % hostIds.size]!)))) =
        (stride shufId.2.1.toList count).toArray := by
      apply Array.toList_inj.mp
      rw [List.toList_toArray]
      have hl := stride_loop_eq shufId.2.1 count (hsz ▸ hc)
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hl
      simpa [hsz] using hl
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [hloop]
    rfl
  exact hbind

/-! ## Bidirectional bridge theorems for `sampleCanonicalFlowPairs` -/

/-- On unique hosts fitting in `u32`, LeanGuard's independent-pair sampler succeeds if and only if
`EndpointSpec.refusal` is `none` and the result matches `EndpointSpec.Samples` and `Batch`. -/
theorem sample_independent_iff (hostIds : Array Nat) (rng : Xoshiro256) (count : Nat)
    (nodup : hostIds.toList.Nodup) (fit : hostIds.size < 2 ^ 32)
    (pairs : Array (Nat × Nat)) (rng' : Xoshiro256) :
    sampleCanonicalFlowPairs hostIds false rng count = .ok (pairs, rng') ↔
      refusal hostIds.size count false = none ∧
      Samples guardDraw hostIds.toList rng pairs.toList rng' ∧
      Batch hostIds.toList count pairs.toList := by
  by_cases h2 : hostIds.size < 2
  · rw [sample_lt2_err hostIds false rng count h2]
    simp [refusal, h2]
  · have h2' : 2 ≤ hostIds.size := by omega
    rw [sample_indep_eq hostIds rng count h2' fit]
    have href : refusal hostIds.size count false = none := by simp [refusal, h2]
    obtain ⟨hsamp, hbatch⟩ := indepRec_samples hostIds count rng nodup h2' fit
    constructor
    · intro hok
      injection hok with hpair
      have hp : pairs = (indepRec hostIds count rng).1.toArray := (congrArg Prod.fst hpair).symm
      have hr : rng' = (indepRec hostIds count rng).2 := (congrArg Prod.snd hpair).symm
      subst hp hr
      exact ⟨href, by simpa using hsamp, by simpa using hbatch⟩
    · rintro ⟨_, hs, hb⟩
      have hlen : (indepRec hostIds count rng).1.length = pairs.toList.length := by
        rw [hbatch.count, hb.count]
      obtain ⟨hl, hr⟩ := samples_unique hlen hsamp hs
      have ha : (indepRec hostIds count rng).1.toArray = pairs := by
        apply Array.toList_inj.mp
        simpa using hl
      exact congrArg Except.ok (Prod.ext ha hr)

/-- On unique hosts fitting in `u32`, LeanGuard's distinct-source sampler succeeds if and only if
`EndpointSpec.refusal` is `none` and the result satisfies `EndpointSpec.Distinct` for the
shuffled permutation. -/
theorem sample_distinct_iff (hostIds : Array Nat) (rng : Xoshiro256) (count : Nat)
    (nodup : hostIds.toList.Nodup) (fit : hostIds.size < 2 ^ 32)
    (pairs : Array (Nat × Nat)) (rng' : Xoshiro256) :
    sampleCanonicalFlowPairs hostIds true rng count = .ok (pairs, rng') ↔
      refusal hostIds.size count true = none ∧
      ∃ order, guardShuffleRel rng hostIds.toList rng' order ∧
        Distinct hostIds.toList order count pairs.toList := by
  by_cases h2 : hostIds.size < 2
  · rw [sample_lt2_err hostIds true rng count h2]
    simp [refusal, h2]
  · by_cases hc : count > hostIds.size
    · have hge32 : ¬ hostIds.size ≥ 2 ^ 32 := by omega
      rw [sample_gt_err hostIds rng count h2 hge32 hc]
      simp [refusal, h2, hc]
    · have h2' : 2 ≤ hostIds.size := by omega
      have hc' : count ≤ hostIds.size := by omega
      rw [sample_distinct_eq hostIds rng count h2' fit hc']
      have href : refusal hostIds.size count true = none := by simp [refusal, h2, hc]
      have hperm := guardShuffle_perm hostIds rng fit
      have hdist := distinct_stride nodup hperm (by simpa using h2') (by simpa using hc')
      constructor
      · intro hok
        injection hok with hpair
        have hp : pairs = (stride (guardShuffle hostIds rng).1 count).toArray :=
          (congrArg Prod.fst hpair).symm
        have hr : rng' = (guardShuffle hostIds rng).2 := (congrArg Prod.snd hpair).symm
        subst hp hr
        refine ⟨href, (guardShuffle hostIds rng).1, ?_, ?_⟩
        · unfold guardShuffleRel
          simp [Array.toArray_toList]
        · simpa using hdist
      · rintro ⟨_, order, hshuf, hd⟩
        unfold guardShuffleRel at hshuf
        simp only [Array.toArray_toList] at hshuf
        have ho : order = (guardShuffle hostIds rng).1 := (congrArg Prod.fst hshuf).symm
        have hr : rng' = (guardShuffle hostIds rng).2 := (congrArg Prod.snd hshuf).symm
        have hpat : pairs = (stride (guardShuffle hostIds rng).1 count).toArray := by
          apply Array.toList_inj.mp
          simpa [ho] using hd.pattern
        subst hpat hr
        rfl

/-- Refusal domain: `sampleCanonicalFlowPairs` rejects exactly when the host count exceeds `u32`
or `EndpointSpec.refusal` rejects. -/
theorem sample_refusal_iff (hostIds : Array Nat) (distinctSource : Bool)
    (rng : Xoshiro256) (count : Nat) :
    (sampleCanonicalFlowPairs hostIds distinctSource rng count).isOk = false ↔
      2 ^ 32 ≤ hostIds.size ∨ (refusal hostIds.size count distinctSource).isSome := by
  by_cases h2 : hostIds.size < 2
  · rw [sample_lt2_err hostIds distinctSource rng count h2]
    simp [refusal, h2, Except.isOk, Except.toBool]
  · by_cases hfit : hostIds.size < 2 ^ 32
    · cases distinctSource with
      | false =>
        rw [sample_indep_eq hostIds rng count (by omega) hfit]
        simp [refusal, h2, Except.isOk, Except.toBool, show ¬ 2 ^ 32 ≤ hostIds.size by omega]
      | true =>
        by_cases hc : count > hostIds.size
        · rw [sample_gt_err hostIds rng count h2 (by omega) hc]
          simp [refusal, h2, hc, Except.isOk, Except.toBool]
        · rw [sample_distinct_eq hostIds rng count (by omega) hfit (by omega)]
          simp [refusal, h2, hc, Except.isOk, Except.toBool, show ¬ 2 ^ 32 ≤ hostIds.size by omega]
    · rw [sample_ge32_err hostIds distinctSource rng count h2 (by omega)]
      simp [Except.isOk, Except.toBool, show 2 ^ 32 ≤ hostIds.size by omega]

end EndpointGuard
