import Proof.Endpoints.Funs
import Proof.Seeded.Spec
import Proof.Words

/-! The all-to-all pair walker that lowering, its stage reservation and the
completion sets share. Each theorem holds for every consumer of the stages. -/

namespace AllToAllProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

variable {S E : Type}

/-- Feed stages to the consumer in order. Stop at the first error and return it
with the consumer state at that point. -/
def run (St : scenario.compile.all_to_all.Stages S E) :
    S → List (U32 × U32 × U32 × U64) → Result (core.result.Result Unit E × S)
  | s, [] => ok (.Ok (), s)
  | s, (a, b, c, d) :: rest => do
    let (r, s') ← St.send s a b c d
    match r with
    | .Ok _ => run St s' rest
    | .Err e => ok (.Err e, s')

/-- Replace a successful unit payload with `b`. -/
def flag (b : Bool) : core.result.Result Unit E × S → core.result.Result Bool E × S
  | (.Ok _, s) => (.Ok b, s)
  | (.Err e, s) => (.Err e, s)

/-- The natural-number projection of the stages fed to the consumer. -/
def proj (xs : List (U32 × U32 × U32 × U64)) : List (Nat × Nat × Nat × Nat) :=
  xs.map fun x => (x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val)

/-- Row-major pair sizes as natural numbers. -/
def vals (P : Slice U64) : List Nat := P.val.map (·.val)

/-- The stage at `step` of `rank`'s sends, if its pair has bytes. -/
def sendStep (P : List Nat) (n rank step : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let target := (rank + step) % n
  let b := P[rank * n + target]!
  if b = 0 then none else some (rank, step, target, b)

/-- The stage at `step` delivering to `rank`, if its pair has bytes. -/
def receiptStep (P : List Nat) (n rank step : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let source := (rank + n - step) % n
  let b := P[source * n + rank]!
  if b = 0 then none else some (source, step, rank, b)

theorem sends_eq (P : List Nat) (n rank : Nat) :
    SeededSpec.sends P n rank = (List.range' 1 (n - 1)).filterMap (sendStep P n rank) := rfl

theorem receipts_eq (P : List Nat) (n rank : Nat) :
    SeededSpec.receipts P n rank = (List.range' 1 (n - 1)).filterMap (receiptStep P n rank) := rfl

private theorem read (P : Slice U64) (i : Nat) (h : i < P.length) :
    (vals P)[i]! = (P.val[i]'h).val := by
  simp [vals, Slice.length] at h ⊢
  simp [List.getElem?_eq_getElem h]

private theorem slice_read (P : Slice U64) (i : Usize) (h : i.val < P.length) :
    P.index_usize i = ok (P.val[i.val]'h) := by
  simp [Slice.index_usize, Slice.length] at h ⊢
  simp [List.getElem?_eq_getElem h]

private theorem range'_step (k n : Nat) (h : k < n) :
    List.range' k (n - k) = k :: List.range' (k + 1) (n - (k + 1)) := by
  rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ]

private theorem lt_square {a b n : Nat} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem slice_bound (P : Slice U64) : P.length ≤ Usize.max := by
  have := P.property
  simp [Slice.length]

private theorem u32_max : U32.max = 4294967295 := U32.max_eq

/-- The words of a forward pair: target and row-major index. -/
private theorem forward (P : Slice U64) (n rank step : U32) (hlen : P.length = n.val * n.val)
    (hr : rank.val < n.val) (hn : n.val ≤ 2 ^ 31) (hs : step.val < n.val) :
    ∃ i target j k, rank + step = ok i ∧ i % n = ok target ∧
      UScalar.cast .Usize rank * UScalar.cast .Usize n = ok j ∧
      j + UScalar.cast .Usize target = ok k ∧
      target.val = (rank.val + step.val) % n.val ∧ k.val = rank.val * n.val + target.val ∧
      k.val < P.length := by
  obtain ⟨i, hi, iv⟩ := success (U32.add_spec (x := rank) (y := step) (by rw [u32_max]; omega))
  obtain ⟨t, ht, tv⟩ := success (U32.rem_spec i (y := n) (by omega))
  have tlt : t.val < n.val := by rw [tv]; exact Nat.mod_lt _ (by omega)
  have big := lt_square hr tlt
  obtain ⟨j, hj, jv⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize rank)
    (y := UScalar.cast .Usize n) (by
      rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
      have := slice_bound P
      have : rank.val * n.val ≤ rank.val * n.val + t.val := Nat.le_add_right _ _
      omega))
  rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq] at jv
  obtain ⟨k, hk, kv⟩ := success (Usize.add_spec (x := j) (y := UScalar.cast .Usize t) (by
    rw [U32.cast_Usize_val_eq, jv]
    have := slice_bound P
    omega))
  rw [U32.cast_Usize_val_eq, jv] at kv
  refine ⟨i, t, j, k, hi, ht, hj, hk, ?_, kv, ?_⟩
  · rw [tv, iv]
  · rw [kv, hlen]; exact big

/-- The words of a receiving pair: source and row-major index. -/
private theorem backward (P : Slice U64) (n rank step : U32) (hlen : P.length = n.val * n.val)
    (hr : rank.val < n.val) (hn : n.val ≤ 2 ^ 31) (hs : step.val < n.val) :
    ∃ i i1 source j k, rank + n = ok i ∧ i - step = ok i1 ∧ i1 % n = ok source ∧
      UScalar.cast .Usize source * UScalar.cast .Usize n = ok j ∧
      j + UScalar.cast .Usize rank = ok k ∧
      source.val = (rank.val + n.val - step.val) % n.val ∧
      k.val = source.val * n.val + rank.val ∧ k.val < P.length := by
  obtain ⟨i, hi, iv⟩ := success (U32.add_spec (x := rank) (y := n) (by rw [u32_max]; omega))
  obtain ⟨i1, hi1, i1v, _⟩ := success (U32.sub_spec (x := i) (y := step) (by omega))
  obtain ⟨src, hsrc, srcv⟩ := success (U32.rem_spec i1 (y := n) (by omega))
  have slt : src.val < n.val := by rw [srcv]; exact Nat.mod_lt _ (by omega)
  have big := lt_square slt hr
  obtain ⟨j, hj, jv⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src)
    (y := UScalar.cast .Usize n) (by
      rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
      have := slice_bound P
      have : src.val * n.val ≤ src.val * n.val + rank.val := Nat.le_add_right _ _
      omega))
  rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq] at jv
  obtain ⟨k, hk, kv⟩ := success (Usize.add_spec (x := j) (y := UScalar.cast .Usize rank) (by
    rw [U32.cast_Usize_val_eq, jv]
    have := slice_bound P
    omega))
  rw [U32.cast_Usize_val_eq, jv] at kv
  refine ⟨i, i1, src, j, k, hi, hi1, hsrc, hj, hk, ?_, kv, ?_⟩
  · rw [srcv, i1v, iv]
  · rw [kv, hlen]; exact big

private theorem next_step (n step : U32) (hn : n.val ≤ 2 ^ 31) (hs : step.val < n.val) :
    ∃ step1, step + 1#u32 = ok step1 ∧ step1.val = step.val + 1 :=
  success (U32.add_spec (x := step) (y := 1#u32) (by simp; rw [u32_max]; omega))

theorem sends_loop_refines (St : scenario.compile.all_to_all.Stages S E) (P : Slice U64)
    (n rank : U32) (hlen : P.length = n.val * n.val) (hr : rank.val < n.val)
    (hn : n.val ≤ 2 ^ 31) (step : U32) (h1 : 1 ≤ step.val) (hle : step.val ≤ n.val) :
    ∃ xs, proj xs = (List.range' step.val (n.val - step.val)).filterMap
        (sendStep (vals P) n.val rank.val) ∧
      ∀ (s : S) (any : Bool),
        scenario.compile.all_to_all.sends_loop St P n rank s any step =
          (do let p ← run St s xs; ok (flag (any || !xs.isEmpty) p)) := by
  by_cases hs : step.val < n.val
  · obtain ⟨i, t, j, k, hi, ht, hj, hk, tv, kv, klt⟩ := forward P n rank step hlen hr hn hs
    obtain ⟨step1, hstep1, s1v⟩ := next_step n step hn hs
    obtain ⟨xs, hxs, hrun⟩ := sends_loop_refines St P n rank hlen hr hn step1
      (by omega) (by omega)
    rw [s1v] at hxs
    have hb := read P k.val klt
    rw [range'_step _ _ hs, List.filterMap_cons]
    have lt : step < n := by scalar_tac
    by_cases zero : P.val[k.val]'klt = 0#u64
    · refine ⟨xs, ?_, ?_⟩
      · have : sendStep (vals P) n.val rank.val step.val = none := by
          simp only [sendStep, ← tv, ← kv, hb, zero]
          simp
        rw [this, hxs]
      · intro s any
        rw [scenario.compile.all_to_all.sends_loop.eq_def]
        simp only [lt, ↓reduceIte, hi, ht, lift, hj, hk, bind_ok, slice_read P k klt, zero,
          bne_self_eq_false, Bool.false_eq_true, hstep1, hrun]
    · refine ⟨(rank, step, t, P.val[k.val]'klt) :: xs, ?_, ?_⟩
      · have : sendStep (vals P) n.val rank.val step.val =
            some (rank.val, step.val, t.val, (P.val[k.val]'klt).val) := by
          have nz : (P.val[k.val]'klt).val ≠ 0 := by
            intro h; apply zero; scalar_tac
          simp only [sendStep, ← tv, ← kv, hb, nz, ↓reduceIte]
        rw [this, proj, List.map_cons, ← proj, hxs]
      · intro s any
        rw [scenario.compile.all_to_all.sends_loop.eq_def]
        have nz : (P.val[k.val]'klt != 0#u64) = true := by simpa using zero
        simp only [lt, ↓reduceIte, hi, ht, lift, hj, hk, bind_ok, slice_read P k klt, nz]
        rw [run]
        rw [Aeneas.Std.bind_assoc]
        congr 1
        funext p
        obtain ⟨r, s1⟩ := p
        cases r with
        | Ok u =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, hstep1, hrun, flag]
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, flag]
  · have : step.val = n.val := by omega
    refine ⟨[], ?_, ?_⟩
    · rw [this, Nat.sub_self]; rfl
    · intro s any
      rw [scenario.compile.all_to_all.sends_loop.eq_def]
      have : ¬ step < n := by scalar_tac
      simp [this, run, flag]
termination_by n.val - step.val
decreasing_by omega

/-- The shipped `sends` feeds exactly the specified stages of `rank` to every
consumer, and reports whether there was any. -/
theorem sends_refines (St : scenario.compile.all_to_all.Stages S E) (P : Slice U64)
    (n rank : U32) (hlen : P.length = n.val * n.val) (hr : rank.val < n.val)
    (hn : n.val ≤ 2 ^ 31) :
    ∃ xs, proj xs = SeededSpec.sends (vals P) n.val rank.val ∧
      ∀ s : S, scenario.compile.all_to_all.sends St P n rank s =
        (do let p ← run St s xs; ok (flag (!xs.isEmpty) p)) := by
  obtain ⟨xs, hxs, hrun⟩ := sends_loop_refines St P n rank hlen hr hn 1#u32 (by simp)
    (by simp; omega)
  refine ⟨xs, by rw [sends_eq]; simpa using hxs, fun s => ?_⟩
  simpa using hrun s false

theorem receipts_loop_refines (St : scenario.compile.all_to_all.Stages S E) (P : Slice U64)
    (n rank : U32) (hlen : P.length = n.val * n.val) (hr : rank.val < n.val)
    (hn : n.val ≤ 2 ^ 31) (step : U32) (h1 : 1 ≤ step.val) (hle : step.val ≤ n.val) :
    ∃ xs, proj xs = (List.range' step.val (n.val - step.val)).filterMap
        (receiptStep (vals P) n.val rank.val) ∧
      ∀ s : S, scenario.compile.all_to_all.receipts_loop St P n rank s step = run St s xs := by
  by_cases hs : step.val < n.val
  · obtain ⟨i, i1, src, j, k, hi, hi1, hsrc, hj, hk, srcv, kv, klt⟩ :=
      backward P n rank step hlen hr hn hs
    obtain ⟨step1, hstep1, s1v⟩ := next_step n step hn hs
    obtain ⟨xs, hxs, hrun⟩ := receipts_loop_refines St P n rank hlen hr hn step1
      (by omega) (by omega)
    rw [s1v] at hxs
    have hb := read P k.val klt
    rw [range'_step _ _ hs, List.filterMap_cons]
    have lt : step < n := by scalar_tac
    by_cases zero : P.val[k.val]'klt = 0#u64
    · refine ⟨xs, ?_, ?_⟩
      · have : receiptStep (vals P) n.val rank.val step.val = none := by
          simp only [receiptStep, ← srcv, ← kv, hb, zero]
          simp
        rw [this, hxs]
      · intro s
        rw [scenario.compile.all_to_all.receipts_loop.eq_def]
        simp only [lt, ↓reduceIte, hi, hi1, hsrc, lift, hj, hk, bind_ok,
          slice_read P k klt, zero, bne_self_eq_false, Bool.false_eq_true, hstep1, hrun]
    · refine ⟨(src, step, rank, P.val[k.val]'klt) :: xs, ?_, ?_⟩
      · have : receiptStep (vals P) n.val rank.val step.val =
            some (src.val, step.val, rank.val, (P.val[k.val]'klt).val) := by
          have nz : (P.val[k.val]'klt).val ≠ 0 := by
            intro h; apply zero; scalar_tac
          simp only [receiptStep, ← srcv, ← kv, hb, nz, ↓reduceIte]
        rw [this, proj, List.map_cons, ← proj, hxs]
      · intro s
        rw [scenario.compile.all_to_all.receipts_loop.eq_def]
        have nz : (P.val[k.val]'klt != 0#u64) = true := by simpa using zero
        simp only [lt, ↓reduceIte, hi, hi1, hsrc, lift, hj, hk, bind_ok,
          slice_read P k klt, nz]
        rw [run]
        congr 1
        funext p
        obtain ⟨r, s1⟩ := p
        cases r with
        | Ok u =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, hstep1, hrun]
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
  · have : step.val = n.val := by omega
    refine ⟨[], ?_, ?_⟩
    · rw [this, Nat.sub_self]; rfl
    · intro s
      rw [scenario.compile.all_to_all.receipts_loop.eq_def]
      have : ¬ step < n := by scalar_tac
      simp [this, run]
termination_by n.val - step.val
decreasing_by omega

/-- The shipped `receipts` feeds exactly the specified stages delivering to
`rank` to every consumer. -/
theorem receipts_refines (St : scenario.compile.all_to_all.Stages S E) (P : Slice U64)
    (n rank : U32) (hlen : P.length = n.val * n.val) (hr : rank.val < n.val)
    (hn : n.val ≤ 2 ^ 31) :
    ∃ xs, proj xs = SeededSpec.receipts (vals P) n.val rank.val ∧
      ∀ s : S, scenario.compile.all_to_all.receipts St P n rank s = run St s xs := by
  obtain ⟨xs, hxs, hrun⟩ := receipts_loop_refines St P n rank hlen hr hn 1#u32 (by simp)
    (by simp; omega)
  exact ⟨xs, by rw [receipts_eq]; simpa using hxs, fun s => by simpa using hrun s⟩

private theorem row_count_loop_refines (P : Slice U64) (n rank : U32)
    (hlen : P.length = n.val * n.val) (hr : rank.val < n.val) (hn : n.val ≤ 2 ^ 31)
    (total : U64) (step : U32) (h1 : 1 ≤ step.val) (hle : step.val ≤ n.val)
    (room : total.val + (n.val - step.val) ≤ U64.max) :
    ∃ c, scenario.compile.all_to_all.row_count_loop P n rank total step = ok c ∧
      c.val = total.val + ((List.range' step.val (n.val - step.val)).filterMap
        (sendStep (vals P) n.val rank.val)).length := by
  rw [scenario.compile.all_to_all.row_count_loop.eq_def]
  by_cases hs : step.val < n.val
  · obtain ⟨i, t, j, k, hi, ht, hj, hk, tv, kv, klt⟩ := forward P n rank step hlen hr hn hs
    obtain ⟨step1, hstep1, s1v⟩ := next_step n step hn hs
    have hb := read P k.val klt
    have lt : step < n := by scalar_tac
    rw [range'_step _ _ hs, List.filterMap_cons]
    by_cases zero : P.val[k.val]'klt = 0#u64
    · obtain ⟨c, hc, cv⟩ := row_count_loop_refines P n rank hlen hr hn total step1
        (by omega) (by omega) (by omega)
      have : sendStep (vals P) n.val rank.val step.val = none := by
        simp only [sendStep, ← tv, ← kv, hb, zero]
        simp
      refine ⟨c, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hi, ht, lift, hj, hk, bind_ok, slice_read P k klt, zero,
          bne_self_eq_false, Bool.false_eq_true, hstep1, hc]
      · rw [cv, s1v, this]
    · obtain ⟨total1, ht1, t1v⟩ := success (U64.add_spec (x := total) (y := 1#u64)
        (by simp; omega))
      obtain ⟨c, hc, cv⟩ := row_count_loop_refines P n rank hlen hr hn total1 step1
        (by omega) (by omega) (by rw [t1v]; simp; omega)
      have nzv : (P.val[k.val]'klt).val ≠ 0 := by
        intro h; apply zero; scalar_tac
      have : sendStep (vals P) n.val rank.val step.val =
          some (rank.val, step.val, t.val, (P.val[k.val]'klt).val) := by
        simp only [sendStep, ← tv, ← kv, hb, nzv, ↓reduceIte]
      have nz : (P.val[k.val]'klt != 0#u64) = true := by simpa using zero
      refine ⟨c, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hi, ht, lift, hj, hk, bind_ok, slice_read P k klt, nz,
          ht1, hstep1, hc]
      · rw [cv, s1v, this, t1v, List.length_cons]
        simp
        omega
  · have : step.val = n.val := by omega
    have : ¬ step < n := by scalar_tac
    refine ⟨total, by simp [this], ?_⟩
    rw [show n.val - step.val = 0 by omega]
    simp
termination_by n.val - step.val
decreasing_by all_goals omega

private theorem sends_length_le (P : List Nat) (n rank : Nat) :
    (SeededSpec.sends P n rank).length ≤ n - 1 := by
  rw [sends_eq]
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem count_loop_refines (P : Slice U64) (n : U32)
    (hlen : P.length = n.val * n.val) (hn : n.val ≤ 2 ^ 31)
    (total : U64) (rank : U32) (hle : rank.val ≤ n.val)
    (room : total.val + (n.val - rank.val) * n.val ≤ U64.max) :
    ∃ c, scenario.compile.all_to_all.count_loop P n total rank = ok c ∧
      c.val = total.val + ((List.range' rank.val (n.val - rank.val)).map fun r =>
        (SeededSpec.sends (vals P) n.val r).length).sum := by
  rw [scenario.compile.all_to_all.count_loop.eq_def]
  by_cases hs : rank.val < n.val
  · have lt : rank < n := by scalar_tac
    obtain ⟨i, hi, iv⟩ := row_count_loop_refines P n rank hlen hs hn 0#u64 1#u32
      (by simp) (by simp; omega) (by simp [U64.max_eq]; omega)
    have ilen : i.val ≤ n.val - 1 := by
      rw [iv]
      have := sends_length_le (vals P) n.val rank.val
      simpa [sends_eq] using this
    have more : n.val ≤ (n.val - rank.val) * n.val := by
      have : 1 ≤ n.val - rank.val := by omega
      calc n.val = 1 * n.val := (Nat.one_mul _).symm
        _ ≤ (n.val - rank.val) * n.val := Nat.mul_le_mul_right _ this
    obtain ⟨total1, ht1, t1v⟩ := success (U64.add_spec (x := total) (y := i) (by omega))
    obtain ⟨rank1, hr1, r1v⟩ := next_step n rank hn hs
    have split : (n.val - rank.val) * n.val = n.val + (n.val - rank1.val) * n.val := by
      rw [r1v, show n.val - rank.val = (n.val - (rank.val + 1)) + 1 by omega, Nat.add_mul,
        Nat.one_mul, Nat.add_comm]
    obtain ⟨c, hc, cv⟩ := count_loop_refines P n hlen hn total1 rank1 (by omega)
      (by rw [t1v]; omega)
    refine ⟨c, ?_, ?_⟩
    · simp only [lt, ↓reduceIte, hi, bind_ok, ht1, hr1, hc]
    · rw [cv, t1v, range'_step _ _ hs, List.map_cons, List.sum_cons, r1v, iv]
      simp [sends_eq, Nat.add_assoc]
  · have : rank.val = n.val := by omega
    have : ¬ rank < n := by scalar_tac
    refine ⟨total, by simp [this], ?_⟩
    rw [show n.val - rank.val = 0 by omega]
    simp
termination_by n.val - rank.val
decreasing_by omega

/-- The shipped stage count is the specified number of stages. -/
theorem count_refines (P : Slice U64) (n : U32) (hlen : P.length = n.val * n.val)
    (hn : n.val ≤ 2 ^ 31) :
    ∃ c, scenario.compile.all_to_all.count P n = ok c ∧
      c.val = SeededSpec.stageCount (vals P) n.val := by
  have square : n.val * n.val ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul hn hn
  obtain ⟨c, hc, cv⟩ := count_loop_refines P n hlen hn 0#u64 0#u32 (by simp)
    (by simp [U64.max_eq]; omega)
  refine ⟨c, hc, ?_⟩
  rw [cv, SeededSpec.stageCount, List.range_eq_range']
  simp

/-! ## The specified stages -/

/-- `rank` sends one stage to each other rank whose pair has bytes, by step. -/
theorem mem_sends (P : List Nat) (n r a step t b : Nat) :
    (a, step, t, b) ∈ SeededSpec.sends P n r ↔
      a = r ∧ 1 ≤ step ∧ step < n ∧ t = (r + step) % n ∧ b = P[r * n + t]! ∧ b ≠ 0 := by
  rw [sends_eq, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hs⟩
    rw [List.mem_range'_1] at hk
    simp only [sendStep] at hs
    split at hs
    · simp at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      refine ⟨rfl, hk.1, by omega, rfl, rfl, ?_⟩
      assumption
  · rintro ⟨rfl, h1, h2, rfl, rfl, nz⟩
    refine ⟨step, by rw [List.mem_range'_1]; omega, ?_⟩
    simp only [sendStep, nz, ↓reduceIte]

/-- A rank's receipts come from each other rank whose pair to it has bytes, by step. -/
theorem mem_receipts (P : List Nat) (n r a step t b : Nat) :
    (a, step, t, b) ∈ SeededSpec.receipts P n r ↔
      t = r ∧ 1 ≤ step ∧ step < n ∧ a = (r + n - step) % n ∧ b = P[a * n + r]! ∧ b ≠ 0 := by
  rw [receipts_eq, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hs⟩
    rw [List.mem_range'_1] at hk
    simp only [receiptStep] at hs
    split at hs
    · simp at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      refine ⟨rfl, hk.1, by omega, rfl, rfl, ?_⟩
      assumption
  · rintro ⟨rfl, h1, h2, rfl, rfl, nz⟩
    refine ⟨step, by rw [List.mem_range'_1]; omega, ?_⟩
    simp only [receiptStep, nz, ↓reduceIte]

/-- Below `2 n`, reduction modulo `n` subtracts at most one `n`. -/
private theorem mod_two {x n : Nat} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `rank` sends once to every other rank whose pair has bytes and to no other
rank: the specified stages and these targets have the same number. -/
theorem sends_count (P : List Nat) (n r : Nat) (hr : r < n) :
    (SeededSpec.sends P n r).length =
      ((List.range n).filter fun t => t != r && P[r * n + t]! != 0).length := by
  rw [← List.length_map (f := fun x : Nat × Nat × Nat × Nat => x.2.2.1)]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro t
    simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq,
      Bool.and_eq_true]
    constructor
    · rintro ⟨⟨a, step, t', b⟩, hx, rfl⟩
      obtain ⟨rfl, h1, h2, rfl, rfl, nz⟩ := (mem_sends P n r a step t' b).mp hx
      have m := mod_two (x := a + step) (n := n) (by omega)
      refine ⟨Nat.mod_lt _ (by omega), ?_, nz⟩
      dsimp only
      rw [m]
      split <;> omega
    · rintro ⟨tn, tr, nz⟩
      let step := if r < t then t - r else t + n - r
      have h1 : 1 ≤ step := by dsimp only [step]; split <;> omega
      have h2 : step < n := by dsimp only [step]; split <;> omega
      have back : (r + step) % n = t := by
        rw [mod_two (by omega)]
        dsimp only [step]
        split <;> split <;> omega
      refine ⟨(r, step, t, P[r * n + t]!), (mem_sends P n r _ _ _ _).mpr
        ⟨rfl, h1, h2, back.symm, rfl, nz⟩, rfl⟩
  · rw [sends_eq, List.map_filterMap, List.Nodup, List.pairwise_filterMap]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := n - 1))
    intro a a' ha ha' lt t ht t' ht'
    rw [List.mem_range'_1] at ha ha'
    simp only [sendStep, Option.map_eq_some_iff] at ht ht'
    obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨x', hx', rfl⟩ := ht'
    split at hx
    · simp at hx
    · split at hx'
      · simp at hx'
      · simp only [Option.some.injEq] at hx hx'
        subst hx hx'
        dsimp only
        rw [mod_two (by omega), mod_two (by omega)]
        split <;> split <;> omega
  · exact List.nodup_range.filter _

end AllToAllProof
