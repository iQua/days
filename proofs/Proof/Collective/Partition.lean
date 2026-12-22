import Proof.Time.Funs
import Proof.Collective.PartitionSpec
import Proof.Collective.Ring
import Proof.Words

/-! The executor's collective partition check (`validate::partitions`): `observe` records each
stage as the aggregate `PartitionSpec.Agg` gathers it, refusing inconsistent metadata and an
owner's inconsistent bounds, and `judge` accepts a collective's aggregate exactly when it is the
partition `PartitionSpec.Partition` prescribes. -/

namespace PartitionProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image PartitionSpec

/-! ## The metadata as the specification names it -/

def algP : image.CollectiveAlgorithm → CollectiveSpec.Algorithm
  | .RingAllReduce => .allReduce
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv
  | .TreeAllReduce => .treeAllReduce
  | .RecursiveAllReduce => .recursive .allReduce
  | .RecursiveReduceScatter => .recursive .reduceScatter
  | .RecursiveAllGather => .recursive .allGather
  | .HierarchicalAllReduce => .hierarchy
  | .Broadcast => .broadcast
  | .NvlsAllReduce => .nvls

def phaseP : image.CollectivePhase → CollectiveSpec.Phase
  | .ReduceScatter => .reduceScatter
  | .AllGather => .allGather
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv
  | .Reduce => .reduce
  | .Broadcast => .broadcast

def chunkP : image.CollectiveChunkPolicy → CollectiveSpec.Chunk
  | .EqualRemainderLast => .equalRemainderLast
  | .UniformFloor => .uniformFloor
  | .Seeded => .seeded

def ringNextP : image.CollectiveChannelPolicy → Bool
  | .RingNext => true
  | _ => false

/-- A collective's metadata as the specification states it. -/
def shapeOf (s : validate.partitions.Shape) : PartitionSpec.Shape :=
  ⟨algP s.algorithm, s.group_size.val, s.declared_total_bytes.val, chunkP s.chunk_policy,
    ringNextP s.channel_policy⟩

/-! ## Distinct counts -/

theorem distinct_unique {l : List Nat} {a b : Nat} (ha : Distinct l a) (hb : Distinct l b) :
    a = b := by
  obtain ⟨ks, kn, kl, km⟩ := ha
  obtain ⟨js, jn, jl, jm⟩ := hb
  have p : ks.Perm js := (List.perm_ext_iff_of_nodup kn jn).mpr (fun x => by rw [km, jm])
  rw [← kl, ← jl]; exact p.length_eq

/-- `n` distinct members below `n` are all of `0 … n − 1`. -/
theorem distinct_full {l : List Nat} {n : Nat} (h : Distinct l n) (hlt : ∀ x ∈ l, x < n) :
    ∀ o < n, o ∈ l := by
  intro o ho
  obtain ⟨ks, kn, kl, km⟩ := h
  by_contra hno
  have sub : ks ⊆ (List.range n).erase o := by
    intro x hx
    have hxl := (km x).mp hx
    have hxo : x ≠ o := fun e => hno (e ▸ hxl)
    exact (List.mem_erase_of_ne hxo).mpr (List.mem_range.mpr (hlt x hxl))
  have := kn.length_le_of_subset sub
  rw [List.length_erase_of_mem (List.mem_range.mpr ho), List.length_range] at this
  omega

/-- `0 … n − 1` has `n` distinct members. -/
theorem distinct_range {l : List Nat} {n : Nat} (h : ∀ o, o ∈ l ↔ o < n) : Distinct l n :=
  ⟨List.range n, List.nodup_range, List.length_range, fun k => by rw [List.mem_range, h]⟩

/-! ## The boundaries -/

/-- The last bounds recorded for owner `o`. -/
def lastOf (g : Agg) (o : Nat) : Option (Nat × Nat) :=
  (g.owned.filter (·.1 = o)).getLast?.map fun x => (x.2.1, x.2.2)

def pvals (r : Option (U64 × U64)) : Option (Nat × Nat) := r.map fun p => (p.1.val, p.2.val)

/-- The record's queries (`BTreeMap::len`, key order, sums and `values().all`) answer for the
aggregate `g`. -/
structure SumOk {T : Type} (SI : validate.partitions.Summary T) (s : T) (g : Agg) : Prop where
  channels : ∃ c : U64, SI.channels s = ok c ∧ Distinct g.channels c.val
  contiguous : ∃ b, SI.contiguous s = ok b ∧ ∀ c, Distinct g.channels c →
    (b = true ↔ ∀ k, k ∈ g.channels ↔ k < c)
  stages : ∃ v : U64, SI.stages s = ok v ∧ v.val = g.channels.length
  every_channel : ∀ x : U64, ∃ b, SI.every_channel s x = ok b ∧
    (b = true ↔ ∀ k ∈ g.channels, g.channels.count k = x.val)
  every_size : ∀ x : U64, ∃ b, SI.every_size s x = ok b ∧ (b = true ↔ ∀ y ∈ g.sizes, y = x.val)
  owners : ∃ c : U64, SI.owners s = ok c ∧ Distinct (g.owned.map (·.1)) c.val
  copied : ∃ c : U64, SI.copied s = ok c ∧ Distinct (g.owned.map (·.1)) c.val
  every_copy : ∀ x : U64, ∃ b, SI.every_copy s x = ok b ∧
    (b = true ↔ ∀ o ∈ g.owned.map (·.1), copies g o = x.val)
  bounds_of : ∀ o : U32, ∃ r, SI.bounds_of s o = ok r ∧ pvals r = lastOf g o.val

/-- What `observe` keeps: every owner below `n`, each owner's bounds the same in every stage,
and owners only on one ring under `EqualRemainderLast`. -/
structure Kept (s : PartitionSpec.Shape) (g : Agg) : Prop where
  below : ∀ x ∈ g.owned, x.1 < s.n
  same : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2
  ring : s.oneRing = false → g.owned = []

theorem lastOf_of_same {g : Agg} (hsame : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2)
    {x : Nat × Nat × Nat} (hx : x ∈ g.owned) : lastOf g x.1 = some (x.2.1, x.2.2) := by
  unfold lastOf
  have hne : g.owned.filter (·.1 = x.1) ≠ [] := by
    intro e; have : x ∈ g.owned.filter (·.1 = x.1) := List.mem_filter.mpr ⟨hx, by simp⟩
    rw [e] at this; cases this
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  rw [hy]
  have hym := List.mem_of_getLast? hy
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hym
  have := hsame y hy1 x hx (by simpa using hy2)
  simp [this]

theorem lastOf_none {g : Agg} {o : Nat} (h : o ∉ g.owned.map (·.1)) : lastOf g o = none := by
  unfold lastOf
  have : g.owned.filter (·.1 = o) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx e; exact h (List.mem_map.mpr ⟨x, hx, by simpa using e⟩)
  simp [this]

theorem lastOf_mem {g : Agg} {o : Nat} {b : Nat × Nat} (h : lastOf g o = some b) :
    ∃ x ∈ g.owned, x.1 = o ∧ (x.2.1, x.2.2) = b := by
  unfold lastOf at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp (List.mem_of_getLast? hy)
  exact ⟨y, hy1, by simpa using hy2, rfl⟩

/-! ## The judge's branches -/

theorem u64_ne_iff (a b : U64) : (a != b) = true ↔ a.val ≠ b.val := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h e; exact h (UScalar.eq_of_val_eq e)
  · intro h e; exact h (by rw [e])

theorem send_recv_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (total : U64) :
    ∃ r, validate.partitions.send_recv SI s total = ok r ∧
      (r = .Ok () ↔ g.channels.length = 1 ∧ ∀ b ∈ g.sizes, b = total.val) := by
  unfold validate.partitions.send_recv
  obtain ⟨v, hv, vv⟩ := hS.stages
  simp only [hv, bind_ok]
  by_cases h1 : v.val = 1
  · have : ¬ (v != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
    simp only [this, Bool.false_eq_true, ite_false]
    obtain ⟨b, hb, bv⟩ := hS.every_size total
    simp only [hb, bind_ok]
    cases b
    · refine ⟨_, rfl, by simp, fun h => ?_⟩
      have := bv.mpr h.2; cases this
    · exact ⟨_, rfl, by simp only [true_iff]; exact ⟨vv ▸ h1, bv.mp rfl⟩⟩
  · have : (v != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
    simp only [this, ite_true]
    refine ⟨_, rfl, by simp, fun h => absurd (vv ▸ h.1) h1⟩

theorem all_to_all_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (shape : validate.partitions.Shape) (n total : U64) (hn : 2 ≤ n.val)
    (hn' : n.val ≤ 2 ^ 31) :
    ∃ r, validate.partitions.all_to_all SI shape s n total = ok r ∧
      (r = .Ok () ↔ Distinct g.channels 1 ∧ g.channels.length ≤ n.val * (n.val - 1) ∧
        (chunkP shape.chunk_policy = .uniformFloor →
          g.channels.length = n.val * (n.val - 1) ∧ ∀ b ∈ g.sizes, b = total.val / n.val)) := by
  unfold validate.partitions.all_to_all
  obtain ⟨v, hv, vv⟩ := hS.stages
  obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
  have ie : i.val = n.val - 1 := by simp at iv; exact iv.1
  obtain ⟨pr, hp, pv⟩ := success (U64.mul_spec (x := n) (y := i) (by
    have : n.val * (n.val - 1) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul hn' (by omega)
    rw [ie]; scalar_tac))
  have pe : pr.val = n.val * (n.val - 1) := by rw [pv, ie]
  obtain ⟨c, hc, cv⟩ := hS.channels
  simp only [hv, hi, hp, bind_ok]
  cases hcp : shape.chunk_policy
  case UniformFloor =>
    simp only [hc, bind_ok, ite_true, chunkP, true_implies]
    by_cases h1 : c.val = 1
    · have : ¬ (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, Bool.false_eq_true, ite_false]
      have d1 : Distinct g.channels 1 := h1 ▸ cv
      by_cases h3 : v.val = pr.val
      · have h2 : ¬ v > pr := by intro h; have : v.val > pr.val := h; omega
        have : ¬ (v != pr) = true := by rw [u64_ne_iff]; simpa using h3
        simp only [h2, ite_false, this, Bool.false_eq_true]
        obtain ⟨q, hq, qv⟩ := success (U64.div_spec total (y := n) (by scalar_tac))
        obtain ⟨b, hb, bv⟩ := hS.every_size q
        simp only [hq, hb, bind_ok]
        have qe : q.val = total.val / n.val := by simpa using qv
        cases b
        · refine ⟨_, rfl, by simp, fun h => ?_⟩
          have := bv.mpr (fun y hy => by rw [qe]; exact h.2.2.2 y hy); cases this
        · refine ⟨_, rfl, ?_⟩
          simp only [true_iff]
          exact ⟨d1, by omega, by omega, fun y hy => by rw [← qe]; exact bv.mp rfl y hy⟩
      · have : (v != pr) = true := by rw [u64_ne_iff]; simpa using h3
        by_cases h2 : v > pr
        · simp only [h2, ite_true]
          refine ⟨_, rfl, by simp, fun h => ?_⟩
          have : v.val > pr.val := h2; omega
        · simp only [h2, ite_false, this, ite_true]
          refine ⟨_, rfl, by simp, fun h => ?_⟩
          exact absurd (by omega) h3
    · have : (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, ite_true]
      refine ⟨_, rfl, by simp, fun h => absurd (distinct_unique cv h.1) h1⟩
  all_goals
    simp only [hc, bind_ok, Bool.false_eq_true, ite_false, chunkP, reduceCtorEq, false_implies,
      and_true]
    by_cases h1 : c.val = 1
    · have : ¬ (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, Bool.false_eq_true, ite_false]
      have d1 : Distinct g.channels 1 := h1 ▸ cv
      by_cases h2 : v > pr
      · simp only [h2, ite_true]
        refine ⟨_, rfl, by simp, fun h => ?_⟩
        have : v.val > pr.val := h2; omega
      · simp only [h2, ite_false]
        refine ⟨_, rfl, ?_⟩
        simp only [true_iff]
        exact ⟨d1, by have : ¬ v.val > pr.val := h2; omega⟩
    · have : (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, ite_true]
      refine ⟨_, rfl, by simp, fun h => absurd (distinct_unique cv h.1) h1⟩

/-- A `UniformFloor` ring's facts, for `c` distinct channels. -/
def UniformFacts (g : Agg) (ringNext : Bool) (n phases total : Nat) (c : Nat) : Prop :=
  Distinct g.channels c ∧ (∀ k, k ∈ g.channels ↔ k < c) ∧ (ringNext = true → c = 1) ∧
    (∀ k ∈ g.channels, g.channels.count k = phases * (n * (n - 1))) ∧
    (∀ b ∈ g.sizes, b = CollectiveSpec.uniform total n (max c 1))

theorem uniformFacts_iff {g : Agg} {rn : Bool} {n p total c : Nat} (hc : Distinct g.channels c) :
    (∃ c', UniformFacts g rn n p total c') ↔
      ((∀ k, k ∈ g.channels ↔ k < c) ∧ (rn = true → c = 1) ∧
        (∀ k ∈ g.channels, g.channels.count k = p * (n * (n - 1))) ∧
        (∀ b ∈ g.sizes, b = CollectiveSpec.uniform total n (max c 1))) := by
  constructor
  · rintro ⟨c', h⟩
    have e := distinct_unique h.1 hc
    subst e; exact h.2
  · intro h; exact ⟨c, hc, h⟩

theorem uniform_floor_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (shape : validate.partitions.Shape) (n phases total : U64)
    (hn : 2 ≤ n.val) (hn' : n.val ≤ 2 ^ 31) (hp : phases.val ≤ 2) :
    ∃ r, validate.partitions.uniform_floor SI shape s (n, phases, total) = ok r ∧
      (r = .Ok () ↔ ∃ c, UniformFacts g (ringNextP shape.channel_policy) n.val phases.val
        total.val c) := by
  unfold validate.partitions.uniform_floor
  obtain ⟨c, hc, cv⟩ := hS.channels
  obtain ⟨cb, hcb, cbv⟩ := hS.contiguous
  have cbv' := cbv c.val cv
  rw [uniformFacts_iff cv]
  obtain ⟨q, hq, qv⟩ := success (U64.div_spec total (y := n) (by scalar_tac))
  have qe : q.val = total.val / n.val := by simpa using qv
  obtain ⟨d, hd, dv⟩ : ∃ d : U64, (if c = 0#u64 then ok 1#u64 else ok c : Result U64) = ok d ∧
      d.val = max c.val 1 := by
    by_cases h0 : c = 0#u64
    · refine ⟨1#u64, by simp [h0], ?_⟩
      have : c.val = 0 := by rw [h0]; rfl
      simp [this]
    · refine ⟨c, by simp [h0], ?_⟩
      have : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
  obtain ⟨y, hy, yv⟩ := success (U64.div_spec q (y := d) (by rw [dv]; omega))
  have ye : y.val = CollectiveSpec.uniform total.val n.val (max c.val 1) := by
    simp only [CollectiveSpec.uniform]; rw [← dv, ← qe]; simpa using yv
  obtain ⟨i1, hi1, i1v⟩ := success (U64.mul_spec (x := phases) (y := n) (by scalar_tac))
  obtain ⟨i2, hi2, i2v⟩ := success (U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
  have i2e : i2.val = n.val - 1 := by simp at i2v; exact i2v.1
  obtain ⟨i3, hi3, i3v⟩ := success (U64.mul_spec (x := i1) (y := i2) (by
    have : phases.val * n.val ≤ 2 * 2 ^ 31 := Nat.mul_le_mul hp hn'
    have : phases.val * n.val * (n.val - 1) ≤ 2 * 2 ^ 31 * 2 ^ 31 :=
      Nat.mul_le_mul this (by omega)
    rw [i1v, i2e]; scalar_tac))
  have i3e : i3.val = phases.val * (n.val * (n.val - 1)) := by
    rw [i3v, i1v, i2e, Nat.mul_assoc]
  obtain ⟨b2, hb2, b2v⟩ := hS.every_channel i3
  obtain ⟨b3, hb3, b3v⟩ := hS.every_size y
  simp only [uncurry_apply_pair, hc, bind_ok, hd, hq, hy, hcb]
  rw [i3e] at b2v; rw [ye] at b3v
  have cont := cbv'
  cases cb
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, by simp, fun h => ?_⟩
    have := cont.mpr h.1; cases this
  have hcont := cont.mp rfl
  cases hcp : shape.channel_policy
  case RingNext =>
    simp only [ite_true, ringNextP, true_implies, bind_ok]
    by_cases h1 : c.val = 1
    · have : ¬ (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, Bool.false_eq_true, ite_false, hi1, hi2, hi3, hb2, bind_ok, hb3]
      cases b2
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, by simp, fun h => absurd (b2v.mpr h.2.2.1) (by decide)⟩
      · simp only [ite_true, bind_ok, hb3]
        cases b3
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨_, rfl, by simp, fun h => absurd (b3v.mpr h.2.2.2) (by decide)⟩
        · simp only [ite_true]
          exact ⟨_, rfl, by simp only [true_iff]; exact ⟨hcont, h1, b2v.mp rfl, b3v.mp rfl⟩⟩
    · have : (c != 1#u64) = true := by rw [u64_ne_iff]; simpa using h1
      simp only [this, ite_true]
      exact ⟨_, rfl, by simp, fun h => absurd h.2.1 h1⟩
  all_goals
    simp only [ite_true, Bool.false_eq_true, ite_false, ringNextP, false_implies, true_and,
      bind_ok, hi1, hi2, hi3, hb2]
    cases b2
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, by simp, fun h => absurd (b2v.mpr h.2.1) (by decide)⟩
    · simp only [ite_true, bind_ok, hb3]
      cases b3
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, by simp, fun h => absurd (b3v.mpr h.2.2) (by decide)⟩
      · simp only [ite_true]
        exact ⟨_, rfl, by simp only [true_iff]; exact ⟨hcont, b2v.mp rfl, b3v.mp rfl⟩⟩

/-! ## One ring under `EqualRemainderLast` -/

theorem owner_loop_loop_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (n total base : U64) (hn : 2 ≤ n.val) (hn' : n.val ≤ 2 ^ 31)
    (hb : base.val = total.val / n.val) :
    ∀ owner : U32, owner.val ≤ n.val →
      ∃ r, validate.partitions.owner_loop_loop SI s n total base owner = ok r ∧
        (r = .Ok () ↔ ∀ o, owner.val ≤ o → o < n.val →
          lastOf g o = some (CollectiveSpec.block total.val n.val o)) := by
  intro owner hle
  rw [validate.partitions.owner_loop_loop.eq_def]
  have cast : (UScalar.cast .U64 owner).val = owner.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
  simp only [lift, bind_ok]
  by_cases hl : UScalar.cast .U64 owner < n
  · have hl' : owner.val < n.val := by have : (UScalar.cast .U64 owner).val < n.val := hl; omega
    simp only [hl, ite_true]
    have hob : owner.val * base.val ≤ total.val := by
      rw [hb]
      calc owner.val * (total.val / n.val) ≤ n.val * (total.val / n.val) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ total.val := Nat.mul_div_le _ _
    obtain ⟨off, hoff, offv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 owner) (y := base)
      (by rw [cast]; scalar_tac))
    have offe : off.val = owner.val * base.val := by rw [offv, cast]
    obtain ⟨j, hj, jv⟩ := success (U64.add_spec (x := UScalar.cast .U64 owner) (y := 1#u64)
      (by rw [cast]; scalar_tac))
    have je : j.val = owner.val + 1 := by rw [jv, cast]; rfl
    obtain ⟨bytes, hbytes, bv⟩ : ∃ bytes : U64, (if j = n then total - off else ok base) =
        ok bytes ∧ bytes.val = (CollectiveSpec.block total.val n.val owner.val).2 := by
      by_cases hjn : j = n
      · have : owner.val + 1 = n.val := by rw [← je, hjn]
        obtain ⟨d, hd, dv⟩ := success (U64.sub_spec (x := total) (y := off) (by
          rw [offe]; omega))
        refine ⟨d, by simp [hjn, hd], ?_⟩
        simp only [CollectiveSpec.block, this, ite_true]; rw [← hb, ← offe]; exact dv.1
      · have : owner.val + 1 ≠ n.val := fun e => hjn (UScalar.eq_of_val_eq (by rw [je, e]))
        refine ⟨base, by simp [hjn], ?_⟩
        simp only [CollectiveSpec.block, this, ite_false]; exact hb
    have be1 : off.val = (CollectiveSpec.block total.val n.val owner.val).1 := by
      simp only [CollectiveSpec.block]; rw [offe, hb]
    obtain ⟨r0, hr0, r0v⟩ := hS.bounds_of owner
    simp only [hoff, hj, bind_ok, hbytes, hr0]
    have step : (∀ o, owner.val ≤ o → o < n.val →
        lastOf g o = some (CollectiveSpec.block total.val n.val o)) ↔
        lastOf g owner.val = some (CollectiveSpec.block total.val n.val owner.val) ∧
          ∀ o, owner.val + 1 ≤ o → o < n.val →
            lastOf g o = some (CollectiveSpec.block total.val n.val o) := by
      constructor
      · intro h; exact ⟨h _ (le_refl _) hl', fun o h1 h2 => h o (by omega) h2⟩
      · rintro ⟨h0, h⟩ o h1 h2
        rcases Nat.eq_or_lt_of_le h1 with e | lt
        · subst e; exact h0
        · exact h o lt h2
    rw [step]
    cases r0 with
    | none =>
      simp only
      refine ⟨_, rfl, by simp, fun h => ?_⟩
      have := h.1; rw [← r0v] at this; simp [pvals] at this
    | some bnd =>
      obtain ⟨a, b⟩ := bnd
      simp only [uncurry_apply_pair]
      have hlast : lastOf g owner.val = some (a.val, b.val) := by rw [← r0v]; rfl
      by_cases ha : a.val = off.val
      · have : ¬ (a != off) = true := by rw [u64_ne_iff]; simpa using ha
        simp only [this, Bool.false_eq_true, ite_false]
        by_cases hbb : b.val = bytes.val
        · have : ¬ (b != bytes) = true := by rw [u64_ne_iff]; simpa using hbb
          simp only [this, Bool.false_eq_true, ite_false]
          obtain ⟨o1, ho1, o1v⟩ := success (U32.add_spec (x := owner) (y := 1#u32) (by
            scalar_tac))
          simp only [ho1, bind_ok]
          obtain ⟨r, hr, rv⟩ := owner_loop_loop_spec SI s hS n total base hn hn' hb o1 (by
            simp at o1v; omega)
          refine ⟨r, hr, ?_⟩
          rw [rv]
          have o1e : o1.val = owner.val + 1 := by simpa using o1v
          rw [o1e]
          constructor
          · intro h; refine ⟨?_, h⟩; rw [hlast, ha, hbb, be1, bv]
          · intro h; exact h.2
        · have : (b != bytes) = true := by rw [u64_ne_iff]; simpa using hbb
          simp only [this, ite_true]
          refine ⟨_, rfl, by simp, fun h => ?_⟩
          have := h.1; rw [hlast] at this; simp only [Option.some.injEq] at this
          exact absurd (by rw [bv, ← this]) hbb
      · have : (a != off) = true := by rw [u64_ne_iff]; simpa using ha
        simp only [this, ite_true]
        refine ⟨_, rfl, by simp, fun h => ?_⟩
        have := h.1; rw [hlast] at this; simp only [Option.some.injEq] at this
        exact absurd (by rw [be1, ← this]) ha
  · have : n.val ≤ owner.val := by
      have : ¬ (UScalar.cast .U64 owner).val < n.val := hl; omega
    simp only [hl, ite_false]
    exact ⟨_, rfl, by simp only [true_iff]; intro o h1 h2; omega⟩
termination_by owner => n.val - owner.val
decreasing_by simp_wf; simp at o1v; omega

/-- One ring's facts: owners `0 … n − 1`, each forwarded `phases (n − 1)` times, each stage with
its owner's `EqualRemainderLast` bounds. -/
def RingFacts (g : Agg) (n phases total : Nat) : Prop :=
  (∀ o, o ∈ g.owned.map (·.1) ↔ o < n) ∧ (∀ o < n, copies g o = phases * (n - 1)) ∧
    (∀ x ∈ g.owned, (x.2.1, x.2.2) = CollectiveSpec.block total n x.1)

theorem owners_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (n phases total : U64) (hn : 2 ≤ n.val) (hn' : n.val ≤ 2 ^ 31)
    (hp : phases.val ≤ 2) (hlt : ∀ x ∈ g.owned, x.1 < n.val)
    (hsame : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2) :
    ∃ r, validate.partitions.owners SI s (n, phases, total) = ok r ∧
      (r = .Ok () ↔ RingFacts g n.val phases.val total.val) := by
  unfold validate.partitions.owners validate.partitions.owner_loop
  have klt : ∀ x ∈ g.owned.map (·.1), x < n.val := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hlt y hy
  obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
  have ie : i.val = n.val - 1 := by simp at iv; exact iv.1
  obtain ⟨cp, hcp, cpv⟩ := success (U64.mul_spec (x := phases) (y := i) (by
    have : phases.val * (n.val - 1) ≤ 2 * 2 ^ 31 := Nat.mul_le_mul hp (by omega)
    rw [ie]; scalar_tac))
  have cpe : cp.val = phases.val * (n.val - 1) := by rw [cpv, ie]
  obtain ⟨c1, hc1, c1v⟩ := hS.owners
  obtain ⟨c2, hc2, c2v⟩ := hS.copied
  obtain ⟨b, hb, bv⟩ := hS.every_copy cp
  simp only [uncurry_apply_pair, hi, hcp, hc1, bind_ok]
  by_cases h1 : c1.val = n.val
  · have : ¬ (c1 != n) = true := by rw [u64_ne_iff]; simpa using h1
    simp only [this, Bool.false_eq_true, ite_false, hc2, bind_ok]
    have full := distinct_full (h1 ▸ c1v) klt
    by_cases h2 : c2.val = n.val
    · have : ¬ (c2 != n) = true := by rw [u64_ne_iff]; simpa using h2
      simp only [this, Bool.false_eq_true, ite_false, hb, bind_ok]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨_, rfl, by simp, fun h => ?_⟩
        have := bv.mpr (fun o ho => by rw [cpe]; exact h.2.1 o (klt o ho)); cases this
      · simp only [ite_true]
        obtain ⟨q, hq, qv⟩ := success (U64.div_spec total (y := n) (by scalar_tac))
        simp only [hq, bind_ok]
        obtain ⟨r, hr, rv⟩ := owner_loop_loop_spec SI s hS n total q hn hn' (by simpa using qv)
          0#u32 (by simp)
        refine ⟨r, hr, ?_⟩
        rw [rv]
        constructor
        · intro hl
          refine ⟨fun o => ⟨klt o, full o⟩, fun o ho => ?_, fun x hx => ?_⟩
          · rw [← cpe]; exact bv.mp rfl o (full o ho)
          · have h := hl x.1 (by simp) (hlt x hx)
            rw [lastOf_of_same hsame hx] at h
            exact Option.some.inj h
        · intro h o _ ho
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (full o ho)
          rw [lastOf_of_same hsame hx, h.2.2 x hx]
    · have : (c2 != n) = true := by rw [u64_ne_iff]; simpa using h2
      simp only [this, ite_true]
      refine ⟨_, rfl, by simp, fun h => absurd (distinct_unique c2v (distinct_range h.1)) h2⟩
  · have : (c1 != n) = true := by rw [u64_ne_iff]; simpa using h1
    simp only [this, ite_true]
    refine ⟨_, rfl, by simp, fun h => absurd (distinct_unique c1v (distinct_range h.1)) h1⟩

/-! ## The judge -/

theorem ring_of_facts {s : PartitionSpec.Shape} {g : Agg} (hk : Kept s g) (hn : 2 ≤ s.n)
    {p total : Nat} (h : RingFacts g s.n p total) : s.oneRing = true := by
  by_contra hr
  have := hk.ring (by simpa using hr)
  have := (h.1 0).mpr (by omega)
  simp_all

/-- **The judge.** Tree groups bypass this judge. For a standard collective of `2 ≤ n ≤ 2^31` ranks (stage validation's bound and the
documented limit) whose record answers for the aggregate `g` that `observe` keeps, `judge`
accepts exactly when `g` is the partition `PartitionSpec.Partition` prescribes. -/
theorem judge_spec {T : Type} (SI : validate.partitions.Summary T) (s : T) {g : Agg}
    (hS : SumOk SI s g) (shape : validate.partitions.Shape) (hn : 2 ≤ shape.group_size.val)
    (hn' : shape.group_size.val ≤ 2 ^ 31) (hk : Kept (shapeOf shape) g)
    (hstd : (algP shape.algorithm).standard = true) :
    ∃ r, validate.partitions.judge SI shape s = ok r ∧
      (r = .Ok () ↔ Partition (shapeOf shape) g) := by
  unfold validate.partitions.judge
  obtain ⟨n, hn0, nv⟩ : ∃ n : U64, UScalar.cast .U64 shape.group_size = n ∧
      n.val = shape.group_size.val := ⟨_, rfl, by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac⟩
  simp only [lift, bind_ok, hn0]
  have h2 : 2 ≤ n.val := by omega
  have h2' : n.val ≤ 2 ^ 31 := by omega
  have hlt : ∀ x ∈ g.owned, x.1 < n.val := fun x hx => by rw [nv]; exact hk.below x hx
  cases hal : shape.algorithm
  case TreeAllReduce | RecursiveAllReduce | RecursiveReduceScatter | RecursiveAllGather | HierarchicalAllReduce | Broadcast | NvlsAllReduce => simp [hal, algP, CollectiveSpec.Algorithm.standard] at hstd
  case AllToAll =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨r, hr, rv⟩ := all_to_all_spec SI s hS shape n shape.declared_total_bytes h2 h2'
    refine ⟨r, hr, ?_⟩
    rw [rv]; simp only [Partition, shapeOf, hal, algP, nv]
  case SendRecv =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨r, hr, rv⟩ := send_recv_spec SI s hS shape.declared_total_bytes
    refine ⟨r, hr, ?_⟩
    rw [rv]; simp only [Partition, shapeOf, hal, algP]
  case RingAllReduce =>
    simp only [bind_ok, uncurry_apply_pair]
    cases hcp : shape.chunk_policy
    case UniformFloor =>
      simp only [bind_ok, uncurry_apply_pair, ite_true]
      obtain ⟨r, hr, rv⟩ := uniform_floor_spec SI s hS
        { shape with algorithm := CollectiveAlgorithm.RingAllReduce, chunk_policy := CollectiveChunkPolicy.UniformFloor }
        n 2#u64 shape.declared_total_bytes h2 h2' (by decide)
      refine ⟨r, hr, ?_⟩
      rw [rv]
      simp only [Partition, shapeOf, hal, algP, hcp, chunkP, ite_true, UniformFacts,
        PartitionSpec.phases, nv]
      rfl
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
      have hsame : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2 := hk.same
      obtain ⟨r, hr, rv⟩ := owners_spec SI s hS n 2#u64 shape.declared_total_bytes h2 h2'
        (by decide) hlt hsame
      refine ⟨r, hr, ?_⟩
      rw [rv]
      have hn2 : 2 ≤ (shapeOf shape).n := by simp only [shapeOf]; omega
      constructor
      · intro h
        have hr := ring_of_facts hk hn2 (by rw [show (shapeOf shape).n = n.val by simp [shapeOf, nv]]; exact h)
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        simp only [shapeOf, hal, hcp, chunkP] at hr
        rw [nv] at h
        exact ⟨hr, h⟩
      · intro h
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        rw [nv]
        exact h.2
  case AllGather =>
    simp only [bind_ok, uncurry_apply_pair]
    cases hcp : shape.chunk_policy
    case UniformFloor =>
      simp only [bind_ok, uncurry_apply_pair, ite_true]
      obtain ⟨r, hr, rv⟩ := uniform_floor_spec SI s hS
        { shape with algorithm := CollectiveAlgorithm.AllGather, chunk_policy := CollectiveChunkPolicy.UniformFloor }
        n 1#u64 shape.declared_total_bytes h2 h2' (by decide)
      refine ⟨r, hr, ?_⟩
      rw [rv]
      simp only [Partition, shapeOf, hal, algP, hcp, chunkP, ite_true, UniformFacts,
        PartitionSpec.phases, nv]
      rfl
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
      have hsame : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2 := hk.same
      obtain ⟨r, hr, rv⟩ := owners_spec SI s hS n 1#u64 shape.declared_total_bytes h2 h2'
        (by decide) hlt hsame
      refine ⟨r, hr, ?_⟩
      rw [rv]
      have hn2 : 2 ≤ (shapeOf shape).n := by simp only [shapeOf]; omega
      constructor
      · intro h
        have hr := ring_of_facts hk hn2 (by rw [show (shapeOf shape).n = n.val by simp [shapeOf, nv]]; exact h)
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        simp only [shapeOf, hal, hcp, chunkP] at hr
        rw [nv] at h
        exact ⟨hr, h⟩
      · intro h
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        rw [nv]
        exact h.2
  case ReduceScatter =>
    simp only [bind_ok, uncurry_apply_pair]
    cases hcp : shape.chunk_policy
    case UniformFloor =>
      simp only [bind_ok, uncurry_apply_pair, ite_true]
      obtain ⟨r, hr, rv⟩ := uniform_floor_spec SI s hS
        { shape with algorithm := CollectiveAlgorithm.ReduceScatter, chunk_policy := CollectiveChunkPolicy.UniformFloor }
        n 1#u64 shape.declared_total_bytes h2 h2' (by decide)
      refine ⟨r, hr, ?_⟩
      rw [rv]
      simp only [Partition, shapeOf, hal, algP, hcp, chunkP, ite_true, UniformFacts,
        PartitionSpec.phases, nv]
      rfl
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
      have hsame : ∀ x ∈ g.owned, ∀ y ∈ g.owned, x.1 = y.1 → x.2 = y.2 := hk.same
      obtain ⟨r, hr, rv⟩ := owners_spec SI s hS n 1#u64 shape.declared_total_bytes h2 h2'
        (by decide) hlt hsame
      refine ⟨r, hr, ?_⟩
      rw [rv]
      have hn2 : 2 ≤ (shapeOf shape).n := by simp only [shapeOf]; omega
      constructor
      · intro h
        have hr := ring_of_facts hk hn2 (by rw [show (shapeOf shape).n = n.val by simp [shapeOf, nv]]; exact h)
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        simp only [shapeOf, hal, hcp, chunkP] at hr
        rw [nv] at h
        exact ⟨hr, h⟩
      · intro h
        simp only [Partition, shapeOf, hal, algP, hcp, chunkP, reduceCtorEq, ite_false,
          PartitionSpec.phases, RingFacts] at h ⊢
        rw [nv]
        exact h.2

/-! ## Recording one stage -/

/-- A stage's metadata is its collective's. -/
def SameP (shape : validate.partitions.Shape) (x : image.CollectiveStageIdentity) : Prop :=
  shape.algorithm = x.algorithm ∧ shape.group_size = x.group_size ∧
    shape.declared_total_bytes = x.declared_total_bytes ∧ shape.chunk_policy = x.chunk_policy ∧
    shape.channel_policy = x.channel_policy

theorem alg_cast (a b : image.CollectiveAlgorithm) :
    (UScalar.cast .U8 (read_discriminant a) = UScalar.cast .U8 (read_discriminant b)) ↔ a = b := by
  cases a <;> cases b <;> simp [image.CollectiveAlgorithm.read_discriminant] <;> decide

theorem chunk_cast (a b : image.CollectiveChunkPolicy) :
    (UScalar.cast .U8 (read_discriminant a) = UScalar.cast .U8 (read_discriminant b)) ↔ a = b := by
  cases a <;> cases b <;> simp [image.CollectiveChunkPolicy.read_discriminant] <;> decide

theorem channel_cast (a b : image.CollectiveChannelPolicy) :
    (UScalar.cast .U8 (read_discriminant a) = UScalar.cast .U8 (read_discriminant b)) ↔ a = b := by
  cases a <;> cases b <;> simp [image.CollectiveChannelPolicy.read_discriminant] <;> decide

theorem same_spec (shape : validate.partitions.Shape) (x : image.CollectiveStageIdentity) :
    ∃ b, validate.partitions.same shape x = ok b ∧ (b = true ↔ SameP shape x) := by
  unfold validate.partitions.same SameP
  simp only [lift, bind_ok]
  by_cases h1 : shape.algorithm = x.algorithm
  · simp only [(alg_cast _ _).mpr h1, ite_true, h1, true_and]
    by_cases h2 : shape.group_size = x.group_size
    · simp only [h2, ite_true, true_and]
      by_cases h3 : shape.declared_total_bytes = x.declared_total_bytes
      · simp only [h3, ite_true, true_and]
        by_cases h4 : shape.chunk_policy = x.chunk_policy
        · simp only [(chunk_cast _ _).mpr h4, ite_true, h4, true_and]
          exact ⟨_, rfl, by simp [channel_cast]⟩
        · have : ¬ UScalar.cast .U8 (read_discriminant shape.chunk_policy) =
              UScalar.cast .U8 (read_discriminant x.chunk_policy) := fun e => h4 ((chunk_cast _ _).mp e)
          simp only [this, ite_false, h4, false_and]
          exact ⟨_, rfl, by simp⟩
      · simp only [h3, ite_false, false_and]; exact ⟨_, rfl, by simp⟩
    · simp only [h2, ite_false, false_and]; exact ⟨_, rfl, by simp⟩
  · have : ¬ UScalar.cast .U8 (read_discriminant shape.algorithm) =
        UScalar.cast .U8 (read_discriminant x.algorithm) := fun e => h1 ((alg_cast _ _).mp e)
    simp only [this, ite_false, h1, false_and]; exact ⟨_, rfl, by simp⟩

theorem one_ring_spec (shape : validate.partitions.Shape) :
    validate.partitions.one_ring shape = ok (shapeOf shape).oneRing := by
  unfold validate.partitions.one_ring
  cases h1 : shape.chunk_policy <;> cases h2 : shape.channel_policy <;>
    simp [shapeOf, PartitionSpec.Shape.oneRing, chunkP, ringNextP, h1, h2]

set_option maxHeartbeats 500000 in
/-- **The owner.** On a validated stage (`2 ≤ n`, rank below `n`, `1 ≤ step < n`), `owner` is
the specification's closed form. -/
theorem owner_spec (x : image.CollectiveStageIdentity) (hn : 2 ≤ x.group_size.val)
    (hr : x.rank.val < x.group_size.val) (hs1 : 1 ≤ x.step.val)
    (hs : x.step.val < x.group_size.val) :
    ∃ o : U32, validate.partitions.owner x = ok o ∧
      o.val = ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val x.step.val := by
  unfold validate.partitions.owner
  have c64 : ∀ y : U32, (UScalar.cast .U64 y).val = y.val := fun y => by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
  simp only [lift, bind_ok]
  cases hal : x.algorithm <;> cases hph : x.phase <;> simp only [bind_ok] <;>
    first
    | (
      obtain ⟨a1, ha1, a1v⟩ := success (U64.add_spec (x := UScalar.cast .U64 x.rank)
        (y := UScalar.cast .U64 x.group_size) (by rw [c64, c64]; scalar_tac))
      obtain ⟨a2, ha2, a2v⟩ := success (U64.sub_spec (x := a1) (y := UScalar.cast .U64 x.step)
        (by rw [a1v, c64, c64, c64]; omega))
      obtain ⟨a3, ha3, a3v⟩ := success (U64.add_spec (x := a2) (y := 2#u64)
        (by rw [a2v.1, a1v, c64, c64, c64]; scalar_tac))
      obtain ⟨a4, ha4, a4v⟩ := success (U64.rem_spec a3 (y := UScalar.cast .U64 x.group_size)
        (by rw [c64]; omega))
      simp only [ha1, ha2, ha3, ha4, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have a4lt : a4.val < x.group_size.val := by
        rw [a4v, c64]; exact Nat.mod_lt _ (by omega)
      have c32 : (UScalar.cast .U32 a4).val = a4.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
      rw [c32, a4v, a3v, a2v.1, a1v, c64, c64, c64]
      simp [ownerOf, algP, phaseP, hal, hph]
      )
    | (
      obtain ⟨a1, ha1, a1v⟩ := success (U64.add_spec (x := UScalar.cast .U64 x.rank)
        (y := UScalar.cast .U64 x.group_size) (by rw [c64, c64]; scalar_tac))
      obtain ⟨a2, ha2, a2v⟩ := success (U64.sub_spec (x := a1) (y := UScalar.cast .U64 x.step)
        (by rw [a1v, c64, c64, c64]; omega))
      obtain ⟨a3, ha3, a3v⟩ := success (U64.add_spec (x := a2) (y := 1#u64)
        (by rw [a2v.1, a1v, c64, c64, c64]; scalar_tac))
      obtain ⟨a4, ha4, a4v⟩ := success (U64.rem_spec a3 (y := UScalar.cast .U64 x.group_size)
        (by rw [c64]; omega))
      simp only [ha1, ha2, ha3, ha4, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have a4lt : a4.val < x.group_size.val := by
        rw [a4v, c64]; exact Nat.mod_lt _ (by omega)
      have c32 : (UScalar.cast .U32 a4).val = a4.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
      rw [c32, a4v, a3v, a2v.1, a1v, c64, c64, c64]
      simp [ownerOf, algP, phaseP, hal, hph]
      )

/-- The tables' contract (`BTreeMap::entry`, `BTreeSet::insert`, `BTreeMap::get` and `insert`):
the state stands for the aggregate `g` of the stages recorded so far. -/
structure TallyOk {T : Type} (TI : validate.partitions.Tally T) (R : T → Agg → Prop) : Prop where
  stage : ∀ t g (k : U32), R t g → ∃ t', TI.stage t k = ok t' ∧
    R t' { g with channels := g.channels ++ [k.val] }
  size : ∀ t g (b : U64), R t g → ∃ t', TI.size t b = ok t' ∧
    R t' { g with sizes := g.sizes ++ [b.val] }
  bounds : ∀ t g (o : U32), R t g → ∃ r, TI.bounds t o = ok r ∧ pvals r = lastOf g o.val
  propagate : ∀ t g (o : U32) (b : U64 × U64), R t g → copies g o.val < U64.max →
    ∃ t', TI.propagate t o b = ok (true, t') ∧
      R t' { g with owned := g.owned ++ [(o.val, b.1.val, b.2.val)] }

/-- How one stage joins the aggregate: its channel and size, or, on one ring under
`EqualRemainderLast`, its owner with its bounds. -/
def record (s : PartitionSpec.Shape) (g : Agg) (x : image.CollectiveStageIdentity) : Agg :=
  if s.oneRing then
    { g with owned := g.owned ++
      [(ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val x.step.val,
        x.chunk_offset_bytes.val, x.chunk_bytes.val)] }
  else { g with channels := g.channels ++ [x.channel.val], sizes := g.sizes ++ [x.chunk_bytes.val] }

/-- The per-stage checks stage validation has already made. -/
structure Validated (x : image.CollectiveStageIdentity) : Prop where
  two : 2 ≤ x.group_size.val
  rank : x.rank.val < x.group_size.val
  step : 1 ≤ x.step.val ∧ x.step.val < x.group_size.val

/-- **Recording one stage.** `observe` accepts a validated stage exactly when its metadata is
its collective's and, on one ring under `EqualRemainderLast`, its owner's chunk has no other
bounds yet; it then records the stage as `record` states. -/
theorem observe_spec {T : Type} (TI : validate.partitions.Tally T) {R : T → Agg → Prop}
    (hT : TallyOk TI R) (shape : validate.partitions.Shape) (x : image.CollectiveStageIdentity)
    (hx : Validated x) (t : T) (g : Agg) (hR : R t g)
    (hroom : copies g (ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val
      x.step.val) < U64.max) :
    ∃ r t', validate.partitions.observe TI shape x t = ok (r, t') ∧
      (r = .Ok () ↔ SameP shape x ∧ ((shapeOf shape).oneRing = true →
        ∀ b, lastOf g (ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val
          x.step.val) = some b → b = (x.chunk_offset_bytes.val, x.chunk_bytes.val))) ∧
      (r = .Ok () → R t' (record (shapeOf shape) g x)) := by
  unfold validate.partitions.observe
  obtain ⟨sb, hsb, sbv⟩ := same_spec shape x
  simp only [hsb, bind_ok]
  cases sb
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨_, _, rfl, ⟨by simp, fun h => absurd (sbv.mpr h.1) (by decide)⟩, by simp⟩
  have hs := sbv.mp rfl
  simp only [ite_true, one_ring_spec, bind_ok]
  cases hring : (shapeOf shape).oneRing
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨t1, h1, r1⟩ := hT.stage t g x.channel hR
    obtain ⟨t2, h2, r2⟩ := hT.size t1 _ x.chunk_bytes r1
    simp only [h1, h2, bind_ok]
    refine ⟨_, _, rfl, by simp [hs], fun _ => ?_⟩
    simp only [record, hring, Bool.false_eq_true, ite_false]
    exact r2
  · simp only [ite_true]
    obtain ⟨o, ho, ov⟩ := owner_spec x hx.two hx.rank hx.step.1 hx.step.2
    obtain ⟨bo, hbo, bov⟩ := hT.bounds t g o hR
    simp only [ho, hbo, bind_ok]
    rw [← ov] at hroom ⊢
    have prop := hT.propagate t g o (x.chunk_offset_bytes, x.chunk_bytes) hR hroom
    obtain ⟨t', hp, rp⟩ := prop
    have hrec : record (shapeOf shape) g x =
        { g with owned := g.owned ++ [(o.val, x.chunk_offset_bytes.val, x.chunk_bytes.val)] } := by
      simp only [record, hring, ite_true, ov]
    cases bo with
    | none =>
      simp only [hp, bind_ok, ite_true]
      refine ⟨_, _, rfl, ?_, fun _ => hrec ▸ rp⟩
      simp only [true_iff]
      refine ⟨hs, fun _ b hb => ?_⟩
      rw [← bov] at hb; simp [pvals] at hb
    | some e =>
      obtain ⟨e1, e2⟩ := e
      simp only [uncurry_apply_pair]
      have hlast : lastOf g o.val = some (e1.val, e2.val) := by rw [← bov]; rfl
      by_cases h1 : e1.val = x.chunk_offset_bytes.val
      · have : ¬ (e1 != x.chunk_offset_bytes) = true := by rw [u64_ne_iff]; simpa using h1
        simp only [this, Bool.false_eq_true, ite_false]
        by_cases h2 : e2.val = x.chunk_bytes.val
        · have : ¬ (e2 != x.chunk_bytes) = true := by rw [u64_ne_iff]; simpa using h2
          simp only [this, Bool.false_eq_true, ite_false, hp, bind_ok, ite_true]
          refine ⟨_, _, rfl, ?_, fun _ => hrec ▸ rp⟩
          simp only [true_iff]
          refine ⟨hs, fun _ b hb => ?_⟩
          rw [hlast] at hb; cases hb; rw [h1, h2]
        · have : (e2 != x.chunk_bytes) = true := by rw [u64_ne_iff]; simpa using h2
          simp only [this, ite_true]
          refine ⟨_, _, rfl, ⟨by simp, fun h => ?_⟩, by simp⟩
          have := h.2 trivial _ hlast
          simp only [Prod.mk.injEq] at this; exact absurd this.2 h2
      · have : (e1 != x.chunk_offset_bytes) = true := by rw [u64_ne_iff]; simpa using h1
        simp only [this, ite_true]
        refine ⟨_, _, rfl, ⟨by simp, fun h => ?_⟩, by simp⟩
        have := h.2 trivial _ hlast
        simp only [Prod.mk.injEq] at this; exact absurd this.1 h1

/-- Recording an accepted stage keeps what the judge relies on. -/
theorem kept_record {shape : validate.partitions.Shape} {g : Agg} {x : image.CollectiveStageIdentity}
    (hk : Kept (shapeOf shape) g) (hx : Validated x) (hs : SameP shape x)
    (hb : (shapeOf shape).oneRing = true →
      ∀ b, lastOf g (ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val
        x.step.val) = some b → b = (x.chunk_offset_bytes.val, x.chunk_bytes.val)) :
    Kept (shapeOf shape) (record (shapeOf shape) g x) := by
  unfold record
  cases hring : (shapeOf shape).oneRing
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨hk.below, hk.same, hk.ring⟩
  · simp only [ite_true]
    have hn : (shapeOf shape).n = x.group_size.val := by simp [shapeOf, hs.2.1]
    have olt : ownerOf (algP x.algorithm) (phaseP x.phase) x.group_size.val x.rank.val x.step.val <
        x.group_size.val := Nat.mod_lt _ (by have := hx.two; omega)
    refine ⟨fun y hy => ?_, fun y hy z hz e => ?_, fun h => by rw [hring] at h; cases h⟩
    · rcases List.mem_append.mp hy with h | h
      · exact hk.below y h
      · simp at h; subst h; rw [hn]; exact olt
    · have key : ∀ w ∈ g.owned, w.1 = ownerOf (algP x.algorithm) (phaseP x.phase)
          x.group_size.val x.rank.val x.step.val → w.2 = (x.chunk_offset_bytes.val, x.chunk_bytes.val) := by
        intro w hw ew
        have hl := lastOf_of_same hk.same hw
        rw [ew] at hl
        exact hb hring _ hl
      rcases List.mem_append.mp hy with h1 | h1 <;> rcases List.mem_append.mp hz with h2 | h2
      · exact hk.same y h1 z h2 e
      · simp at h2; subst h2; exact key y h1 e
      · simp at h1; subst h1; exact (key z h2 e.symm).symm
      · simp at h1 h2; subst h1; subst h2; rfl

/-- The validator's owner is the specification's forwarding recursion `CollectiveSpec.owner` on
one ring in rank order (C5a's `owner_closed`). -/
theorem ownerOf_eq_owner (a : CollectiveSpec.Algorithm) (ph : CollectiveSpec.Phase)
    (ha : a.phases ≠ []) (hph : ph ∈ a.phases) {n r s : Nat} (hr : r < n) (hs1 : 1 ≤ s)
    (hs : s < n) :
    ownerOf a ph n r s = CollectiveSpec.owner (List.range n) n a ph r s := by
  have ord : CollectiveSpec.orders n (List.range n) := List.Perm.refl _
  rw [CollectiveProof.owner_closed ord a ph ha hph hr hs1 hs]
  have pr : CollectiveSpec.posOf (List.range n) r = r := by
    have h := CollectiveProof.posOf_rankAt ord hr
    rwa [CollectiveProof.rankAt_eq ord hr, List.getElem_range] at h
  rw [pr]
  have lt : (r + n - s + CollectiveProof.offset a ph) % n < n := Nat.mod_lt _ (by omega)
  rw [CollectiveProof.rankAt_eq ord lt, List.getElem_range]
  unfold ownerOf
  congr 2
  cases a <;> cases ph <;> simp [CollectiveProof.offset]

end PartitionProof
