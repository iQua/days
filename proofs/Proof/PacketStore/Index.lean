import Proof.PacketStore.Shipped

/-! # The slab's index: linear probing with backward-shift deletion

The slab finds a packet's slot through `2^k` buckets of `(payload, slot)`. A payload's home
bucket is the top `k` bits of its Fibonacci-hashed identity; the payload sits in the first
bucket of its probe run, the buckets from its home onward, that is free when it arrives.
`Index` is the invariant: distinct payloads, every bucket between a payload's home and its
bucket occupied (the probe run), and at most half the buckets occupied. The lemmas give the
lookup (`find_loop_spec`), the placement (`place_loop_spec`), the backward-shift deletion
(`remove_loop_spec`) and the growth (`grow_loop_spec`) over the extracted loops. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-! ## Cyclic positions -/

/-- Cyclic distance from `a` to `b` on `n` buckets. -/
def dist (n a b : Nat) : Nat := (b + n - a) % n

theorem dist_lt {n a b : Nat} (hn : 0 < n) : dist n a b < n := Nat.mod_lt _ hn

theorem add_dist {n a b : Nat} (ha : a < n) (hb : b < n) : (a + dist n a b) % n = b := by
  unfold dist
  by_cases h : a ≤ b
  · have : (b + n - a) % n = b - a := by
      rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · have : (b + n - a) % n = b + n - a := Nat.mod_eq_of_lt (by omega)
    rw [this, show a + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem mod_wrap {n x : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  have := Nat.add_mod_right (x - n) n
  rw [show x - n + n = x by omega, Nat.mod_eq_of_lt (by omega : x - n < n)] at this
  exact this

theorem dist_add {n a t : Nat} (ha : a < n) (ht : t < n) : dist n a ((a + t) % n) = t := by
  unfold dist
  by_cases h : a + t < n
  · rw [Nat.mod_eq_of_lt h, show a + t + n - a = t + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  · have e : (a + t) % n = a + t - n := mod_wrap (by omega) (by omega)
    rw [e, show a + t - n + n - a = t by omega, Nat.mod_eq_of_lt ht]

theorem dist_self {n a : Nat} (hn : 0 < n) : dist n a a = 0 := by
  unfold dist; rw [show a + n - a = n by omega, Nat.mod_self]

/-- Stepping `s` from `a` then `t` more is stepping `s + t`. -/
theorem mod_add_mod {n a s t : Nat} : ((a + s) % n + t) % n = (a + (s + t)) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Positions `a + s` for `s < n` are distinct. -/
theorem step_inj {n a s t : Nat} (ha : a < n) (hs : s < n) (ht : t < n)
    (h : (a + s) % n = (a + t) % n) : s = t := by
  have := congrArg (dist n a) h
  rwa [dist_add ha hs, dist_add ha ht] at this

/-! ## Buckets -/

/-- The bucket at a position, empty past the end. -/
def bat (B : List packet_store.Bucket) (i : Nat) : packet_store.Bucket :=
  B.getD i packet_store.EMPTY_BUCKET

/-- A bucket that indexes a packet. -/
abbrev occ (b : packet_store.Bucket) : Prop := b.slot.val ≠ 4294967295

/-- The same test as a Boolean, for counting. -/
def occb (b : packet_store.Bucket) : Bool := b.slot.val != 4294967295

theorem occb_iff (b : packet_store.Bucket) : occb b = true ↔ occ b := by simp [occb]

theorem empty_val : packet_store.EMPTY.val = 4294967295 := by
  simp [packet_store.EMPTY, U32.rMax]

theorem empty_bucket : ¬ occ packet_store.EMPTY_BUCKET := by
  simp [packet_store.EMPTY_BUCKET, empty_val]

theorem bat_lt {B : List packet_store.Bucket} {i : Nat} (h : i < B.length) : bat B i = B[i] := by
  simp [bat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem bat_set {B : List packet_store.Bucket} {i j : Nat} {x : packet_store.Bucket}
    (hi : i < B.length) : bat (B.set i x) j = if i = j then x else bat B j := by
  unfold bat
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h]

/-- Fibonacci hashing's multiplier. -/
def fib : Nat := 11400714819323198485

/-- The home bucket of a payload. -/
def homeOf (shift p : Nat) : Nat := (p * fib % 2 ^ 64) / 2 ^ shift

/-- The home bucket of a bucket's payload. -/
abbrev homeB (shift : Nat) (b : packet_store.Bucket) : Nat := homeOf shift b.payload.val

theorem home_lt {shift p : Nat} (hs : shift ≤ 64) : homeOf shift p < 2 ^ (64 - shift) := by
  unfold homeOf
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hs]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The index invariant on `n = 2^(64 - shift)` buckets. -/
structure Index (B : List packet_store.Bucket) (shift : Nat) : Prop where
  size : B.length = 2 ^ (64 - shift)
  shift_le : shift ≤ 58
  shift_ge : 33 ≤ shift
  distinct : ∀ i j, i < B.length → j < B.length → occ (bat B i) → occ (bat B j) →
    (bat B i).payload = (bat B j).payload → i = j
  probe : ∀ j, j < B.length → occ (bat B j) → ∀ t, t < dist B.length (homeB shift (bat B j)) j →
    occ (bat B ((homeB shift (bat B j) + t) % B.length))
  half : 2 * B.countP occb ≤ B.length

theorem Index.pos {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift) :
    0 < B.length := by rw [I.size]; exact Nat.two_pow_pos _

theorem Index.big {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift) :
    64 ≤ B.length ∧ B.length ≤ 2 ^ 31 := by
  rw [I.size]
  have := I.shift_le; have := I.shift_ge
  exact ⟨by calc 64 = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ (64 - shift) := Nat.pow_le_pow_right (by norm_num) (by omega),
    Nat.pow_le_pow_right (by norm_num) (by omega)⟩

theorem Index.home {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift) (p : Nat) :
    homeOf shift p < B.length := by rw [I.size]; exact home_lt (by have := I.shift_le; omega)

/-- Fewer occupied buckets than buckets: some bucket is empty. -/
theorem empty_exists {B : List packet_store.Bucket} (h : B.countP occb < B.length) :
    ∃ e, e < B.length ∧ ¬ occ (bat B e) := by
  obtain ⟨b, mem, nb⟩ := List.countP_lt_length_iff.mp h
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp mem
  exact ⟨e, he, by rw [bat_lt he, ← occb_iff]; simpa using nb⟩

theorem Index.room {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift) :
    ∃ e, e < B.length ∧ ¬ occ (bat B e) := by
  have := I.half; have := I.big
  exact empty_exists (by omega)

/-- If the first `t` buckets from `h` are occupied and some bucket is empty, then `t < n`. -/
theorem walk_lt {B : List packet_store.Bucket} {h t : Nat} (hh : h < B.length)
    (room : ∃ e, e < B.length ∧ ¬ occ (bat B e))
    (full : ∀ t', t' < t → occ (bat B ((h + t') % B.length))) : t < B.length := by
  by_contra c
  obtain ⟨e, he, ne⟩ := room
  have := full (dist B.length h e) (by have := dist_lt (n := B.length) (a := h) (b := e) (by omega); omega)
  rw [add_dist hh he] at this
  exact ne this

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-! ## The extracted arithmetic -/

theorem fib_val : packet_store.FIBONACCI.val = fib := by
  simp [packet_store.FIBONACCI, fib]

theorem bits32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem bucket_of_spec (p : U64) (shift : U32) (h1 : 33 ≤ shift.val) (h2 : shift.val < 64) :
    ∃ i : Usize, packet_store.bucket_of p shift = ok i ∧ i.val = homeOf shift.val p.val := by
  have bits := bits32
  set w := core.num.U64.wrapping_mul p packet_store.FIBONACCI
  have wv : w.val = p.val * fib % 2 ^ 64 := by
    simp [w, fib_val, UScalar.size_def]
  obtain ⟨z, sh, zv⟩ := Protocols.success (U64.ShiftRight_spec w shift (by omega))
  refine ⟨UScalar.cast .Usize z, by simp [packet_store.bucket_of, lift, w, sh], ?_⟩
  have zlt : z.val < 2 ^ 31 := by
    rw [zv.1, Nat.shiftRight_eq_div_pow, wv]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc p.val * fib % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos _)
      _ ≤ 2 ^ 31 * 2 ^ shift.val := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [UScalar.cast_val_eq, zv.1, Nat.shiftRight_eq_div_pow, wv]
  unfold homeOf
  have big : 2 ^ 31 ≤ 2 ^ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.Usize_numBits_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have : p.val * fib % 2 ^ 64 / 2 ^ shift.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [← wv, ← Nat.shiftRight_eq_div_pow, ← zv.1]; omega
  exact Nat.mod_eq_of_lt this

/-- The masked wrapping difference is the cyclic distance. -/
theorem masked_sub (a b : Usize) {n k : Nat} (hn : n = 2 ^ k) (hk : k ≤ 31) (hb : b.val < n) :
    ((core.num.Usize.wrapping_sub a b).val &&& (n - 1)) = dist n b.val a.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, hn, Nat.and_two_pow_sub_one_eq_mod, ← hn]
  have hS : UScalar.size UScalarTy.Usize = 2 ^ System.Platform.numBits := by
    rw [UScalar.size_def]; simp
  have bits := bits32
  have dvd : n ∣ UScalar.size UScalarTy.Usize := by
    rw [hS, hn]; exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := dvd
  have qpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; have := hS ▸ hq; simp at this
    · exact h
  rw [Nat.mod_mod_of_dvd _ ⟨q, hq⟩]
  unfold dist
  rw [hq, show a.val + (n * q - b.val) = (a.val + n - b.val) + n * (q - 1) by
      have : n * q = n + n * (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by omega]
        rw [Nat.mul_add, Nat.mul_one]
      have : b.val ≤ n * q := by rw [this]; omega
      omega]
  rw [Nat.add_mul_mod_self_left]

/-- One probe step: the next bucket, cyclically. -/
theorem probe_step {n k : Nat} (hn : n = 2 ^ k) (hk : k ≤ 31) (i mask : Usize)
    (hi : i.val < n) (hm : mask.val = n - 1) :
    ∃ i1 : Usize, i + 1#usize = ok i1 ∧ (i1 &&& mask).val = (i.val + 1) % n := by
  have n31 : n ≤ 2 ^ 31 := by rw [hn]; exact Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨i1, add, v1⟩ := succ_usize i (by scalar_tac)
  refine ⟨i1, add, ?_⟩
  rw [UScalar.val_and, v1, hm, hn, Nat.and_two_pow_sub_one_eq_mod]

theorem Index.k {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift) :
    B.length = 2 ^ (64 - shift) ∧ 64 - shift ≤ 31 := ⟨I.size, by have := I.shift_ge; omega⟩

/-! ## Lookup -/

/-- `find_loop` from a payload's home: the occupied bucket holding it, or none. -/
theorem find_loop_spec (v : alloc.vec.Vec packet_store.Bucket) (shift : Nat)
    (I : Index v.val shift) (p : U64) (mask : Usize) (hm : mask.val = v.val.length - 1)
    (t : Nat) (index : Usize) (ht : t < v.val.length)
    (hi : index.val = (homeOf shift p.val + t) % v.val.length)
    (seen : ∀ t', t' < t → occ (bat v.val ((homeOf shift p.val + t') % v.val.length)) ∧
      (bat v.val ((homeOf shift p.val + t') % v.val.length)).payload ≠ p) :
    ∃ o, packet_store.Slab.find_loop v p mask index = ok o ∧
      match o with
      | none => ∀ j, j < v.val.length → occ (bat v.val j) → (bat v.val j).payload ≠ p
      | some j => j.val < v.val.length ∧ occ (bat v.val j.val) ∧ (bat v.val j.val).payload = p := by
  have npos := I.pos
  have hh := I.home p.val
  have hidx : index.val < v.val.length := by rw [hi]; exact Nat.mod_lt _ npos
  rw [packet_store.Slab.find_loop.eq_def]
  simp only [vindex v index hidx, bind_ok]
  rw [← bat_lt hidx]
  by_cases he : (bat v.val index.val).slot = packet_store.EMPTY
  · refine ⟨none, by simp [he], ?_⟩
    intro j hj oj pj
    set h := homeOf shift p.val
    have hhome : homeB shift (bat v.val j) = h := by simp [homeB, pj, h]
    have d := dist_lt (n := v.val.length) (a := h) (b := j) npos
    have back := add_dist (n := v.val.length) hh hj
    rcases Nat.lt_trichotomy (dist v.val.length h j) t with lt | eq | gt
    · obtain ⟨-, ne⟩ := seen _ lt
      rw [back] at ne; exact ne pj
    · have : index.val = j := by rw [hi, ← eq, back]
      apply oj; rw [← this, he, empty_val]
    · have := I.probe j hj oj t (by rw [hhome]; exact gt)
      rw [hhome, ← hi] at this
      exact this (by rw [he, empty_val])
  · have oi : occ (bat v.val index.val) := fun h => he (by
      apply UScalar.eq_of_val_eq; rw [h, empty_val])
    by_cases hp : (bat v.val index.val).payload = p
    · exact ⟨some index, by simp [he, hp], hidx, oi, hp⟩
    · obtain ⟨k, k31⟩ := I.k
      obtain ⟨i1, add, nv⟩ := probe_step k k31 index mask hidx (by rw [hm])
      have seen' : ∀ t', t' < t + 1 → occ (bat v.val ((homeOf shift p.val + t') % v.val.length)) ∧
          (bat v.val ((homeOf shift p.val + t') % v.val.length)).payload ≠ p := by
        intro t' h'
        rcases Nat.lt_or_ge t' t with lt | ge
        · exact seen t' lt
        · have : t' = t := by omega
          subst this; rw [← hi]; exact ⟨oi, hp⟩
      have lt' : t + 1 < v.val.length := walk_lt hh I.room (fun t' h' => (seen' t' h').1)
      have nv' : (i1 &&& mask).val = (homeOf shift p.val + (t + 1)) % v.val.length := by
        rw [nv, hi, mod_add_mod]
      obtain ⟨o, run, spec⟩ := find_loop_spec v shift I p mask hm (t + 1) _ lt' nv' seen'
      refine ⟨o, ?_, spec⟩
      simp only [he, hp, ite_false, add, bind_ok, lift]
      exact run
termination_by v.val.length - t

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem mask_spec {V : Type} (s : packet_store.Slab V) (h : 0 < s.buckets.val.length) :
    ∃ m : Usize, packet_store.Slab.mask s = ok m ∧ m.val = s.buckets.val.length - 1 := by
  obtain ⟨m, sub, mv⟩ := Protocols.success
    (Usize.sub_spec (x := alloc.vec.Vec.len s.buckets) (y := 1#usize) (by simp; omega))
  exact ⟨m, by simp [packet_store.Slab.mask, sub], by simp at mv; omega⟩

/-! ## Placement -/

/-- `place_loop` from a home: the first empty bucket of the run. -/
theorem place_loop_spec (v : alloc.vec.Vec packet_store.Bucket) (shift : Nat)
    (I : Index v.val shift) (h : Nat) (hh : h < v.val.length) (mask : Usize)
    (hm : mask.val = v.val.length - 1) (t : Nat) (index : Usize) (ht : t < v.val.length)
    (hi : index.val = (h + t) % v.val.length)
    (seen : ∀ t', t' < t → occ (bat v.val ((h + t') % v.val.length))) :
    ∃ e : Usize, packet_store.Slab.place_loop v mask index = ok e ∧
      ∃ d, d < v.val.length ∧ e.val = (h + d) % v.val.length ∧ ¬ occ (bat v.val e.val) ∧
        ∀ t', t' < d → occ (bat v.val ((h + t') % v.val.length)) := by
  have npos := I.pos
  have hidx : index.val < v.val.length := by rw [hi]; exact Nat.mod_lt _ npos
  rw [packet_store.Slab.place_loop.eq_def]
  simp only [vindex v index hidx, bind_ok]
  rw [← bat_lt hidx]
  by_cases he : (bat v.val index.val).slot = packet_store.EMPTY
  · refine ⟨index, by simp [he], t, ht, hi, fun o => o (by rw [he, empty_val]), seen⟩
  · have oi : occ (bat v.val index.val) := fun h => he (by
      apply UScalar.eq_of_val_eq; rw [h, empty_val])
    obtain ⟨k, k31⟩ := I.k
    obtain ⟨i1, add, nv⟩ := probe_step k k31 index mask hidx (by rw [hm])
    have seen' : ∀ t', t' < t + 1 → occ (bat v.val ((h + t') % v.val.length)) := by
      intro t' h'
      rcases Nat.lt_or_ge t' t with lt | ge
      · exact seen t' lt
      · have : t' = t := by omega
        subst this; rw [← hi]; exact oi
    have lt' : t + 1 < v.val.length := walk_lt hh I.room seen'
    have nv' : (i1 &&& mask).val = (h + (t + 1)) % v.val.length := by
      rw [nv, hi, mod_add_mod]
    obtain ⟨e, run, spec⟩ := place_loop_spec v shift I h hh mask hm (t + 1) _ lt' nv' seen'
    refine ⟨e, ?_, spec⟩
    simp only [he, add, bne_iff_ne, ne_eq, not_false_eq_true, ite_true, bind_ok, lift]
    exact run
termination_by v.val.length - t

/-- Placing an absent payload in the first empty bucket of its run keeps the index, given
room for one more. -/
theorem place_index {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift)
    (x : packet_store.Bucket) (ox : occ x)
    (absent : ∀ j, j < B.length → occ (bat B j) → (bat B j).payload ≠ x.payload)
    (d : Nat) (hd : d < B.length) (empty : ¬ occ (bat B ((homeB shift x + d) % B.length)))
    (run : ∀ t', t' < d → occ (bat B ((homeB shift x + t') % B.length)))
    (fits : 2 * (B.countP occb + 1) ≤ B.length) :
    Index (B.set ((homeB shift x + d) % B.length) x) shift := by
  set e := (homeB shift x + d) % B.length
  have npos := I.pos
  have he : e < B.length := Nat.mod_lt _ npos
  have hh := I.home x.payload.val
  have at_ : ∀ j, bat (B.set e x) j = if e = j then x else bat B j := fun j => bat_set he
  refine ⟨by simp [I.size], I.shift_le, I.shift_ge, ?_, ?_, ?_⟩
  · intro i j hi hj oi oj pij
    simp only [List.length_set] at hi hj
    rw [at_ i] at oi pij; rw [at_ j] at oj pij
    by_cases ei : e = i <;> by_cases ej : e = j
    · omega
    · rw [ite_eq_left ei] at oi pij; rw [ite_eq_right ej] at oj pij
      exact absurd pij.symm (absent j hj oj)
    · rw [ite_eq_right ei] at oi pij; rw [ite_eq_left ej] at oj pij
      exact absurd pij (absent i hi oi)
    · rw [ite_eq_right ei] at oi pij; rw [ite_eq_right ej] at oj pij
      exact I.distinct i j hi hj oi oj pij
  · intro j hj oj t ht
    simp only [List.length_set] at hj ht ⊢
    rw [at_ j] at oj ht
    rw [at_ j, at_]
    by_cases ej : e = j
    · rw [ite_eq_left ej] at oj ht ⊢
      have dj : dist B.length (homeB shift x) j = d := by rw [← ej]; exact dist_add hh hd
      rw [dj] at ht
      have ne : e ≠ (homeB shift x + t) % B.length := fun h => by
        have := step_inj hh hd (by omega) h; omega
      rw [ite_eq_right ne]
      exact run t ht
    · rw [ite_eq_right ej] at oj ht ⊢
      by_cases ep : e = (homeB shift (bat B j) + t) % B.length
      · rw [ite_eq_left ep]; exact ox
      · rw [ite_eq_right ep]; exact I.probe j hj oj t ht
  · rw [List.countP_set he, ← bat_lt he]
    have : occb (bat B e) = false := by
      unfold occb; simp only [occ, not_not] at empty; simp [empty]
    have : occb x = true := (occb_iff x).mpr ox
    simp only [*, List.length_set]
    simp; omega

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-! ## Distances -/

theorem dist_pos {n a b : Nat} (ha : a < n) (hb : b < n) (h : a ≠ b) : 0 < dist n a b := by
  rcases Nat.eq_zero_or_pos (dist n a b) with z | p
  · have := add_dist ha hb; rw [z, Nat.add_zero, Nat.mod_eq_of_lt ha] at this; omega
  · exact p

theorem dist_comm {n a b : Nat} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    dist n a b + dist n b a = n := by
  unfold dist
  rcases Nat.lt_or_gt_of_ne h with lt | gt
  · rw [Nat.mod_eq_of_lt (show a + n - b < n by omega),
      show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show b + n - a < n by omega),
      show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem dist_trans {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : dist n a b + dist n b c < n) : dist n a c = dist n a b + dist n b c := by
  have e1 := add_dist ha hb
  have e2 := add_dist hb hc
  have : c = (a + (dist n a b + dist n b c)) % n := by
    rw [← mod_add_mod, e1, e2]
  have key : dist n a ((a + (dist n a b + dist n b c)) % n) = dist n a b + dist n b c :=
    dist_add ha h
  rw [← this] at key
  exact key

/-- One step forward brings a position one closer to a different target. -/
theorem dist_succ {n a b : Nat} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    dist n ((a + 1) % n) b + 1 = dist n a b := by
  have hp := dist_pos ha hb h
  have hd := dist_lt (n := n) (a := a) (b := b) (by omega)
  have : b = ((a + 1) % n + (dist n a b - 1)) % n := by
    rw [mod_add_mod, show 1 + (dist n a b - 1) = dist n a b by omega, add_dist ha hb]
  have key : dist n ((a + 1) % n) (((a + 1) % n + (dist n a b - 1)) % n) = dist n a b - 1 :=
    dist_add (Nat.mod_lt _ (by omega)) (by omega)
  rw [← this] at key
  omega

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-! ## Backward-shift deletion

The removed bucket becomes a hole; each later member of the run whose home is not in
(hole, next] moves into the hole, which moves to that member's bucket. While the loop runs, `T` is the
bucket list, `H` the hole (its bucket is stale) and `H + c` the next bucket. The members
between the hole and the next bucket are occupied and stay; every member's probe run is
occupied once the hole counts as occupied; the occupied buckets other than the hole are the
original's other than the removed one; and the empty bucket `e` stays ahead. -/

structure Shift (B : List packet_store.Bucket) (shift r0 : Nat) (T : List packet_store.Bucket)
    (H c e : Nat) : Prop where
  index : Index B shift
  len : T.length = B.length
  hole : H < B.length
  gap0 : 0 < c
  gapn : c < B.length
  stale : occ (bat T H)
  count : T.countP occb = B.countP occb
  has : ∀ x, (∃ j, j < B.length ∧ j ≠ H ∧ occ (bat T j) ∧ bat T j = x) ↔
    (∃ j, j < B.length ∧ j ≠ r0 ∧ occ (bat B j) ∧ bat B j = x)
  distinct : ∀ i j, i < B.length → j < B.length → i ≠ H → j ≠ H → occ (bat T i) →
    occ (bat T j) → (bat T i).payload = (bat T j).payload → i = j
  scanned : ∀ s, 0 < s → s < c → occ (bat T ((H + s) % B.length)) ∧
    0 < dist B.length H (homeB shift (bat T ((H + s) % B.length))) ∧
    dist B.length H (homeB shift (bat T ((H + s) % B.length))) ≤ s
  probe : ∀ j, j < B.length → j ≠ H → occ (bat T j) → ∀ t,
    t < dist B.length (homeB shift (bat T j)) j →
    (homeB shift (bat T j) + t) % B.length = H ∨
      occ (bat T ((homeB shift (bat T j) + t) % B.length))
  elt : e < B.length
  ehole : e ≠ H
  eempty : ¬ occ (bat T e)

/-- The loop starts at the removed bucket with the next one ahead. -/
theorem Shift.start {B : List packet_store.Bucket} {shift r0 : Nat} (I : Index B shift)
    (hr : r0 < B.length) (or : occ (bat B r0)) :
    ∃ e, Shift B shift r0 B r0 1 e := by
  obtain ⟨e, he, ne⟩ := I.room
  have := I.big
  refine ⟨e, I, rfl, hr, by omega, by omega, or, rfl, fun x => Iff.rfl,
    fun i j hi hj _ _ oi oj p => I.distinct i j hi hj oi oj p,
    fun s h1 h2 => by omega,
    fun j hj _ oj t ht => Or.inr (I.probe j hj oj t ht), he, fun h => ne (h ▸ or), ne⟩

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {B : List packet_store.Bucket} {shift r0 : Nat} {T : List packet_store.Bucket}
  {H c e : Nat}

theorem Shift.npos (S : Shift B shift r0 T H c e) : 0 < B.length := S.index.pos

theorem Shift.next_lt (S : Shift B shift r0 T H c e) : (H + c) % B.length < B.length :=
  Nat.mod_lt _ S.npos

theorem Shift.next_ne (S : Shift B shift r0 T H c e) : (H + c) % B.length ≠ H := fun h => by
  have := step_inj (n := B.length) S.hole S.gapn (by have := S.npos; omega : 0 < B.length)
    (by rw [h, Nat.add_zero, Nat.mod_eq_of_lt S.hole])
  have := S.gap0; omega

/-- Before the empty bucket is reached, the gap stays below `n - 1`. -/
theorem Shift.gap_room (S : Shift B shift r0 T H c e)
    (on : occ (bat T ((H + c) % B.length))) : c + 1 < B.length := by
  by_contra big
  have n := S.npos
  have de := dist_pos S.hole S.elt (Ne.symm S.ehole)
  have dl := dist_lt (n := B.length) (a := H) (b := e) n
  have back := add_dist S.hole S.elt
  rcases Nat.lt_or_ge (dist B.length H e) c with lt | ge
  · have := (S.scanned _ de lt).1; rw [back] at this; exact S.eempty this
  · have : dist B.length H e = c := by omega
    rw [this] at back; rw [back] at on; exact S.eempty on

/-- The next member stays: its home lies in (hole, next]. -/
theorem Shift.stay (S : Shift B shift r0 T H c e) (on : occ (bat T ((H + c) % B.length)))
    (h1 : 0 < dist B.length H (homeB shift (bat T ((H + c) % B.length))))
    (h2 : dist B.length H (homeB shift (bat T ((H + c) % B.length))) ≤ c) :
    Shift B shift r0 T H (c + 1) e := by
  refine { S with gap0 := by omega, gapn := S.gap_room on, scanned := ?_ }
  intro s hs0 hs
  rcases Nat.lt_or_ge s c with lt | ge
  · exact S.scanned s hs0 lt
  · have : s = c := by omega
    subst this; exact ⟨on, h1, h2⟩

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {B : List packet_store.Bucket} {shift r0 : Nat} {T : List packet_store.Bucket}
  {H c e : Nat}

/-- The next member moves into the hole, which moves to the next bucket. -/
theorem Shift.move (S : Shift B shift r0 T H c e) (on : occ (bat T ((H + c) % B.length)))
    (mv : dist B.length H (homeB shift (bat T ((H + c) % B.length))) = 0 ∨
      c < dist B.length H (homeB shift (bat T ((H + c) % B.length)))) :
    Shift B shift r0 (T.set H (bat T ((H + c) % B.length))) ((H + c) % B.length) 1 e := by
  set N := (H + c) % B.length with hN
  set x := bat T N with hx
  have n := S.npos
  have big := S.index.big
  have hH : H < T.length := by rw [S.len]; exact S.hole
  have NH : N ≠ H := S.next_ne
  have Nlt : N < B.length := S.next_lt
  have at_ : ∀ j, bat (T.set H x) j = if H = j then x else bat T j := fun j => bat_set hH
  have hxl : homeB shift x < B.length := S.index.home _
  refine ⟨S.index, by simp [S.len], Nlt, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, S.elt, ?_, ?_⟩
  · rw [at_, ite_eq_right (Ne.symm NH)]; exact on
  · rw [List.countP_set hH, ← bat_lt hH]
    have o1 : occb (bat T H) = true := (occb_iff _).mpr S.stale
    have o2 : occb x = true := (occb_iff _).mpr on
    have pos : 1 ≤ T.countP occb :=
      List.countP_pos_iff.mpr ⟨bat T H, by rw [bat_lt hH]; exact List.getElem_mem _, o1⟩
    rw [o1, o2, ← S.count]; simp only [ite_true]
    omega
  · intro y
    rw [← S.has y]
    constructor
    · rintro ⟨j, hj, jN, oj, rfl⟩
      rw [at_] at oj ⊢
      by_cases hj' : H = j
      · rw [ite_eq_left hj'] at oj ⊢; exact ⟨N, Nlt, NH, on, rfl⟩
      · rw [ite_eq_right hj'] at oj ⊢; exact ⟨j, hj, Ne.symm hj', oj, rfl⟩
    · rintro ⟨j, hj, jH, oj, rfl⟩
      by_cases jN : j = N
      · refine ⟨H, S.hole, Ne.symm NH, ?_, ?_⟩ <;> rw [at_, ite_eq_left rfl]
        · exact on
        · rw [jN]
      · refine ⟨j, hj, jN, ?_, ?_⟩ <;> rw [at_, ite_eq_right (Ne.symm jH)]
        exact oj
  · intro i j hi hj iN jN oi oj p
    rw [at_] at oi p; rw [at_] at oj p
    by_cases hi' : H = i <;> by_cases hj' : H = j
    · omega
    · rw [ite_eq_left hi'] at oi p; rw [ite_eq_right hj'] at oj p
      exact absurd (S.distinct N j Nlt hj NH (Ne.symm hj') on oj p) (Ne.symm jN)
    · rw [ite_eq_right hi'] at oi p; rw [ite_eq_left hj'] at oj p
      exact absurd (S.distinct i N hi Nlt (Ne.symm hi') NH oi on p) iN
    · rw [ite_eq_right hi'] at oi p; rw [ite_eq_right hj'] at oj p
      exact S.distinct i j hi hj (Ne.symm hi') (Ne.symm hj') oi oj p
  · intro s h1 h2; omega
  · intro j hj jN oj t ht
    right
    rw [at_ j] at oj ht ⊢
    rw [at_]
    by_cases hj' : H = j
    · rw [ite_eq_left hj'] at oj ht ⊢
      subst hj'
      rcases mv with z | gt
      · have : homeB shift x = H := by
          have := add_dist S.hole hxl; rw [z, Nat.add_zero, Nat.mod_eq_of_lt S.hole] at this
          exact this.symm
        rw [this, dist_self n] at ht; omega
      · set m := dist B.length H (homeB shift x)
        have xH : homeB shift x ≠ H := fun h => by
          have : m = 0 := by simp only [m, h, dist_self n]
          omega
        have back : dist B.length (homeB shift x) H = B.length - m := by
          have := dist_comm hxl S.hole xH; omega
        have toN : dist B.length (homeB shift x) N = (B.length - m) + c := by
          have dHN : dist B.length H N = c := dist_add S.hole S.gapn
          have mlt : m < B.length := dist_lt n
          rw [dist_trans hxl S.hole Nlt (by rw [back, dHN]; omega), back, dHN]
        have pos := S.probe N Nlt NH on t (by rw [← hx, toN]; omega)
        have ne : (homeB shift x + t) % B.length ≠ H := fun h => by
          have dl : dist B.length (homeB shift x) H < B.length := dist_lt n
          have := step_inj hxl (by omega : t < B.length) dl (by rw [h, add_dist hxl S.hole])
          omega
        rw [← hx] at pos
        rcases pos with p | p
        · exact absurd p ne
        · rw [ite_eq_right (Ne.symm ne)]; exact p
    · rw [ite_eq_right hj'] at oj ht ⊢
      rcases S.probe j hj (Ne.symm hj') oj t ht with p | p
      · rw [p, ite_eq_left rfl]; exact on
      · by_cases q : H = (homeB shift (bat T j) + t) % B.length
        · rw [ite_eq_left q]; exact on
        · rw [ite_eq_right q]; exact p
  · intro h
    rw [hx, ← h] at on; exact S.eempty on
  · rw [at_, ite_eq_right (Ne.symm S.ehole)]; exact S.eempty

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {B : List packet_store.Bucket} {shift r0 : Nat} {T : List packet_store.Bucket}
  {H c e : Nat}

/-- At the first empty bucket the hole is cleared: the index holds again, one bucket fewer is
occupied, and the occupied buckets are the original's other than the removed one. -/
theorem Shift.finish (S : Shift B shift r0 T H c e)
    (off : ¬ occ (bat T ((H + c) % B.length))) :
    Index (T.set H packet_store.EMPTY_BUCKET) shift ∧
    (T.set H packet_store.EMPTY_BUCKET).countP occb + 1 = B.countP occb ∧
    ∀ x, (∃ j, j < B.length ∧ occ (bat (T.set H packet_store.EMPTY_BUCKET) j) ∧
        bat (T.set H packet_store.EMPTY_BUCKET) j = x) ↔
      (∃ j, j < B.length ∧ j ≠ r0 ∧ occ (bat B j) ∧ bat B j = x) := by
  have n := S.npos
  have hH : H < T.length := by rw [S.len]; exact S.hole
  have at_ : ∀ j, bat (T.set H packet_store.EMPTY_BUCKET) j =
      if H = j then packet_store.EMPTY_BUCKET else bat T j := fun j => bat_set hH
  have occ_ne : ∀ j, occ (bat (T.set H packet_store.EMPTY_BUCKET) j) → H ≠ j ∧ occ (bat T j) := by
    intro j o; rw [at_] at o
    by_cases h : H = j
    · rw [ite_eq_left h] at o; exact absurd o empty_bucket
    · rw [ite_eq_right h] at o; exact ⟨h, o⟩
  have cnt : (T.set H packet_store.EMPTY_BUCKET).countP occb + 1 = B.countP occb := by
    rw [List.countP_set hH, ← bat_lt hH, ← S.count]
    have o1 : occb (bat T H) = true := (occb_iff _).mpr S.stale
    have o2 : occb packet_store.EMPTY_BUCKET = false := by
      have := empty_bucket; unfold occb; simp only [occ, not_not] at this; simp [this]
    have pos : 1 ≤ T.countP occb :=
      List.countP_pos_iff.mpr ⟨bat T H, by rw [bat_lt hH]; exact List.getElem_mem _, o1⟩
    rw [o1, o2]; simp only [ite_true]; simp; omega
  refine ⟨⟨by simp [S.len, S.index.size], S.index.shift_le, S.index.shift_ge, ?_, ?_, ?_⟩,
    cnt, ?_⟩
  · intro i j hi hj oi oj p
    simp only [List.length_set, S.len] at hi hj
    obtain ⟨hi', oi'⟩ := occ_ne i oi
    obtain ⟨hj', oj'⟩ := occ_ne j oj
    rw [at_, ite_eq_right hi'] at p; rw [at_, ite_eq_right hj'] at p
    exact S.distinct i j hi hj (Ne.symm hi') (Ne.symm hj') oi' oj' p
  · intro j hj oj t ht
    simp only [List.length_set, S.len] at hj ht ⊢
    obtain ⟨hj', oj'⟩ := occ_ne j oj
    rw [at_ j, ite_eq_right hj'] at ht ⊢
    set hj0 := homeB shift (bat T j)
    have hl : hj0 < B.length := S.index.home _
    set d := dist B.length hj0 j
    have dl : d < B.length := dist_lt n
    -- The probe run of `j` does not pass the hole.
    have notH : ∀ t0, t0 < d → (hj0 + t0) % B.length ≠ H := by
      intro t0 h0 eq
      set s := d - t0
      have js : (H + s) % B.length = j := by
        rw [← eq, mod_add_mod, show t0 + s = d by omega]; exact add_dist hl hj
      have inner : ∀ s', 0 < s' → s' < s → occ (bat T ((H + s') % B.length)) := by
        intro s' h1 h2
        rw [← eq, mod_add_mod]
        rcases S.probe j hj (Ne.symm hj') oj' (t0 + s') (by show t0 + s' < d; omega) with q | q
        · exfalso
          have := step_inj hl (by omega : t0 + s' < B.length) (by omega : t0 < B.length)
            (by rw [q, eq])
          omega
        · exact q
      rcases Nat.lt_trichotomy s c with lt | eqc | gt
      · obtain ⟨-, p1, p2⟩ := S.scanned s (by omega) lt
        rw [js] at p1 p2
        change 0 < dist B.length H hj0 at p1
        change dist B.length H hj0 ≤ s at p2
        have dH : dist B.length hj0 H = t0 := by rw [← eq]; exact dist_add hl (by omega)
        by_cases z : t0 = 0
        · have : hj0 = H := by rw [← eq, z, Nat.add_zero, Nat.mod_eq_of_lt hl]
          rw [this, dist_self n] at p1; omega
        · have ne : H ≠ hj0 := fun h => by rw [← h, dist_self n] at dH; omega
          have := dist_comm S.hole hl ne
          omega
      · rw [eqc] at js; rw [js] at off; exact off oj'
      · exact off (inner c S.gap0 gt)
    rcases S.probe j hj (Ne.symm hj') oj' t ht with q | q
    · exact absurd q (notH t ht)
    · rw [at_, ite_eq_right (Ne.symm (notH t ht))]; exact q
  · have := S.index.half; simp only [List.length_set, S.len]; omega
  · intro x
    rw [← S.has x]
    constructor
    · rintro ⟨j, hj, oj, rfl⟩
      obtain ⟨hj', oj'⟩ := occ_ne j oj
      rw [at_, ite_eq_right hj']
      exact ⟨j, hj, Ne.symm hj', oj', rfl⟩
    · rintro ⟨j, hj, jH, oj, rfl⟩
      refine ⟨j, hj, ?_, ?_⟩ <;> rw [at_, ite_eq_right (Ne.symm jH)]
      exact oj

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The extracted backward-shift loop: from a `Shift` state it reaches the first empty bucket
of the run, with the hole wherever the last move left it. -/
theorem remove_loop_spec (B : List packet_store.Bucket) (sh : U32) (r0 : Nat)
    (v : alloc.vec.Vec packet_store.Bucket) (hole mask next : Usize) (c e : Nat)
    (S : Shift B sh.val r0 v.val hole.val c e) (hm : mask.val = B.length - 1)
    (hnext : next.val = (hole.val + c) % B.length) :
    ∃ v' : alloc.vec.Vec packet_store.Bucket, ∃ h' : Usize,
      packet_store.Slab.remove_loop v sh hole mask next = ok (v', h') ∧
      ∃ c', Shift B sh.val r0 v'.val h'.val c' e ∧ ¬ occ (bat v'.val ((h'.val + c') % B.length)) := by
  have n := S.npos
  have big := S.index.big
  have hlen : v.val.length = B.length := S.len
  have nlt : next.val < v.val.length := by rw [hnext, hlen]; exact Nat.mod_lt _ n
  rw [packet_store.Slab.remove_loop.eq_def]
  simp only [vindex v next nlt, bind_ok]
  rw [← bat_lt nlt]
  by_cases he : (bat v.val next.val).slot = packet_store.EMPTY
  · refine ⟨v, hole, by simp [he], c, S, ?_⟩
    rw [← hnext]; exact fun o => o (by rw [he, empty_val])
  · have on : occ (bat v.val next.val) := fun h => he (by
      apply UScalar.eq_of_val_eq; rw [h, empty_val])
    have on' : occ (bat v.val ((hole.val + c) % B.length)) := by rw [← hnext]; exact on
    obtain ⟨k, k31⟩ := S.index.k
    obtain ⟨home, bo, hv⟩ := bucket_of_spec (bat v.val next.val).payload sh S.index.shift_ge
      (by have := S.index.shift_le; omega)
    have homel : home.val < B.length := by rw [hv]; exact S.index.home _
    have toh : ((core.num.Usize.wrapping_sub home hole) &&& mask).val =
        dist B.length hole.val (homeB sh.val (bat v.val ((hole.val + c) % B.length))) := by
      rw [UScalar.val_and, hm, masked_sub home hole k k31 S.hole, hv, hnext]
    have ton : ((core.num.Usize.wrapping_sub next hole) &&& mask).val = c := by
      rw [UScalar.val_and, hm, masked_sub next hole k k31 S.hole, hnext]
      exact dist_add S.hole S.gapn
    obtain ⟨i3, add3, nv⟩ := probe_step k k31 next mask (by omega) (by rw [hm])
    have dn := dist_succ (n := B.length) (a := next.val) (b := e) (by omega) S.elt
      (fun h => S.eempty (by rw [← h]; exact on))
    have hlt : hole.val < v.val.length := by rw [hlen]; exact S.hole
    set m := dist B.length hole.val (homeB sh.val (bat v.val ((hole.val + c) % B.length)))
    by_cases z : m = 0 ∨ c < m
    · -- The member moves into the hole.
      have S' := S.move on' z
      rw [← hnext] at S'
      have w : (v.set hole (bat v.val next.val)).val = v.val.set hole.val (bat v.val next.val) := by
        simp
      rw [← w] at S'
      obtain ⟨v', h', run, rest⟩ := remove_loop_spec B sh r0 (v.set hole (bat v.val next.val))
        next mask (i3 &&& mask) 1 e S' hm (by rw [nv])
      refine ⟨v', h', ?_, rest⟩
      simp only [he, bo, lift, bind_ok, vindex_mut v hole hlt, ne_eq, bne_iff_ne,
        not_false_eq_true, ite_true]
      rcases z with z | z
      · have z0 : (core.num.Usize.wrapping_sub home hole &&& mask) = 0#usize :=
          UScalar.eq_of_val_eq (by rw [toh, z]; rfl)
        simp [z0, add3, run]
      · by_cases z0 : (core.num.Usize.wrapping_sub home hole &&& mask) = 0#usize
        · simp [z0, add3, run]
        · have gt : (core.num.Usize.wrapping_sub home hole &&& mask) >
              (core.num.Usize.wrapping_sub next hole &&& mask) := by
            rw [gt_iff_lt, UScalar.lt_equiv, toh, ton]; exact z
          simp [z0, gt, add3, run]
    · -- The member stays.
      have z' : 0 < m ∧ m ≤ c := by omega
      have S' := S.stay on' z'.1 z'.2
      obtain ⟨v', h', run, rest⟩ := remove_loop_spec B sh r0 v hole mask (i3 &&& mask) (c + 1) e
        S' hm (by rw [nv, hnext, mod_add_mod])
      refine ⟨v', h', ?_, rest⟩
      simp only [he, bo, lift, bind_ok, ne_eq, bne_iff_ne, not_false_eq_true, ite_true]
      have z0 : ¬ (core.num.Usize.wrapping_sub home hole &&& mask) = 0#usize := fun h => by
        have := congrArg UScalar.val h; rw [toh] at this; simp at this; omega
      have ngt : ¬ (core.num.Usize.wrapping_sub home hole &&& mask) >
          (core.num.Usize.wrapping_sub next hole &&& mask) := by
        rw [gt_iff_lt, UScalar.lt_equiv, toh, ton]; omega
      simp [z0, ngt, add3, run]
termination_by dist B.length next.val e
decreasing_by all_goals (rw [nv]; omega)

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The occupied buckets of an index, as a set. -/
def HasB (B : List packet_store.Bucket) (x : packet_store.Bucket) : Prop :=
  ∃ j, j < B.length ∧ occ (bat B j) ∧ bat B j = x

/-- `place` stores an absent payload with its slot in the first empty bucket of its run. -/
theorem place_spec {V : Type} (s : packet_store.Slab V) (p : U64) (slot : U32)
    (I : Index s.buckets.val s.shift.val) (oslot : slot.val ≠ 4294967295)
    (absent : ∀ j, j < s.buckets.val.length → occ (bat s.buckets.val j) →
      (bat s.buckets.val j).payload ≠ p)
    (fits : 2 * (s.buckets.val.countP occb + 1) ≤ s.buckets.val.length) :
    ∃ v : alloc.vec.Vec packet_store.Bucket, packet_store.Slab.place s p slot =
        ok { s with buckets := v } ∧
      Index v.val s.shift.val ∧ v.val.length = s.buckets.val.length ∧
      v.val.countP occb = s.buckets.val.countP occb + 1 ∧
      ∀ x, HasB v.val x ↔ HasB s.buckets.val x ∨ x = ⟨p, slot⟩ := by
  have n := I.pos
  obtain ⟨k, k31⟩ := I.k
  obtain ⟨m, ms, mv⟩ := mask_spec s n
  obtain ⟨h, bo, hv⟩ := bucket_of_spec p s.shift I.shift_ge (by have := I.shift_le; omega)
  have hl : h.val < s.buckets.val.length := by rw [hv]; exact I.home _
  obtain ⟨e, pl, d, hd, ev, ee, run⟩ := place_loop_spec s.buckets s.shift.val I h.val hl m mv 0
    h (by omega) (by rw [Nat.add_zero, Nat.mod_eq_of_lt hl]) (fun t' h' => by omega)
  have el : e.val < s.buckets.val.length := by rw [ev]; exact Nat.mod_lt _ n
  set x : packet_store.Bucket := ⟨p, slot⟩
  have hx : homeB s.shift.val x = h.val := by simp [homeB, x, hv]
  have I' := place_index I x oslot (fun j hj oj => absent j hj oj) d hd
    (by rw [hx, ← ev]; exact ee) (by rw [hx]; exact run) fits
  rw [hx, ← ev] at I'
  refine ⟨s.buckets.set e x, ?_, by simpa using I', by simp, ?_, ?_⟩
  · simp only [packet_store.Slab.place, ms, bo, pl, vindex_mut s.buckets e el, bind_ok]
    rfl
  · rw [alloc.vec.Vec.set_val_eq, List.countP_set el, ← bat_lt el]
    have o1 : occb (bat s.buckets.val e.val) = false := by
      unfold occb; simp only [occ, not_not] at ee; simp [ee]
    have o2 : occb x = true := (occb_iff x).mpr oslot
    rw [o1, o2]; simp
  · intro y
    have at_ : ∀ j, bat (s.buckets.set e x).val j = if e.val = j then x else bat s.buckets.val j := by
      intro j; rw [alloc.vec.Vec.set_val_eq]; exact bat_set el
    unfold HasB
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    constructor
    · rintro ⟨j, hj, oj, rfl⟩
      rw [← alloc.vec.Vec.set_val_eq, at_] at oj ⊢
      by_cases ej : e.val = j
      · right; rw [ite_eq_left ej]
      · left; rw [ite_eq_right ej] at oj ⊢; exact ⟨j, hj, oj, rfl⟩
    · rintro (⟨j, hj, oj, rfl⟩ | rfl)
      · have ej : e.val ≠ j := fun h => ee (by rw [h]; exact oj)
        refine ⟨j, hj, ?_, ?_⟩ <;> rw [← alloc.vec.Vec.set_val_eq, at_, ite_eq_right ej]
        exact oj
      · refine ⟨e.val, el, ?_, ?_⟩ <;> rw [← alloc.vec.Vec.set_val_eq, at_, ite_eq_left rfl]
        exact oslot

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem countP_take_succ (l : List packet_store.Bucket) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).countP occb = (l.take k).countP occb + (if occb l[k] then 1 else 0) := by
  rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hk]
  simp [List.countP_cons]

/-- Growth re-places the old buckets in index order: the new index holds the same buckets. -/
theorem grow_loop_spec {V : Type} (old : alloc.vec.Vec packet_store.Bucket) (sh0 : Nat)
    (Iold : Index old.val sh0) (self : packet_store.Slab V)
    (Inew : Index self.buckets.val self.shift.val) (hsh : self.shift.val + 1 = sh0)
    (k : Usize) (hk : k.val ≤ old.val.length)
    (cnt : self.buckets.val.countP occb = (old.val.take k.val).countP occb)
    (has : ∀ x, HasB self.buckets.val x ↔
      ∃ j, j < k.val ∧ j < old.val.length ∧ occ (bat old.val j) ∧ bat old.val j = x)
    (size : self.buckets.val.length = 2 * old.val.length) :
    ∃ N : alloc.vec.Vec packet_store.Bucket,
      packet_store.Slab.grow_loop self old k = ok { self with buckets := N } ∧
      Index N.val self.shift.val ∧ N.val.length = 2 * old.val.length ∧
      N.val.countP occb = old.val.countP occb ∧ ∀ x, HasB N.val x ↔ HasB old.val x := by
  rw [packet_store.Slab.grow_loop.eq_def]
  simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  split
  case isFalse h =>
    have kl : k.val = old.val.length := by omega
    refine ⟨self.buckets, rfl, Inew, size, by rw [cnt, kl, List.take_length], fun x => ?_⟩
    rw [has x]; unfold HasB
    constructor
    · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, h2, h3, h4⟩
    · rintro ⟨j, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
  case isTrue h =>
    simp only [vindex old k h, bind_ok]
    obtain ⟨k1, add, kv⟩ := succ_usize k (by scalar_tac)
    have half := Iold.half
    have sub : (old.val.take k.val).countP occb ≤ old.val.countP occb :=
      (List.take_sublist _ _).countP_le
    by_cases ob : old.val[k.val].slot = packet_store.EMPTY
    · have nob : occb old.val[k.val] = false := by
        unfold occb; rw [ob, empty_val]; simp
      obtain ⟨N, run, rest⟩ := grow_loop_spec old sh0 Iold self Inew hsh k1 (by omega)
        (by rw [cnt, kv, countP_take_succ _ _ h, nob]; simp)
        (fun x => by
          rw [has x, kv]
          constructor
          · rintro ⟨j, h1, h2, h3, h4⟩; exact ⟨j, by omega, h2, h3, h4⟩
          · rintro ⟨j, h1, h2, h3, h4⟩
            refine ⟨j, ?_, h2, h3, h4⟩
            rcases Nat.lt_or_ge j k.val with lt | ge
            · exact lt
            · have : j = k.val := by omega
              subst this; rw [bat_lt h] at h3; exact absurd (by rw [ob, empty_val]) h3)
        size
      exact ⟨N, by simp [ob, add, run], rest⟩
    · have oo : occ (bat old.val k.val) := by
        rw [bat_lt h]; intro h'; exact ob (UScalar.eq_of_val_eq (by rw [h', empty_val]))
      have nob : occb old.val[k.val] = true := by rw [← bat_lt h]; exact (occb_iff _).mpr oo
      obtain ⟨v, pl, Iv, lv, cv, hv⟩ := place_spec self old.val[k.val].payload old.val[k.val].slot
        Inew (by rw [← bat_lt h]; exact oo)
        (fun j hj oj pj => by
          obtain ⟨i, hik, hi, oi, ei⟩ := (has (bat self.buckets.val j)).mp ⟨j, hj, oj, rfl⟩
          have := Iold.distinct i k.val hi h oi oo (by rw [ei, pj, bat_lt h])
          omega)
        (by
          rw [cnt, size]
          have : (old.val.take k.val).countP occb + 1 ≤ old.val.countP occb := by
            have := (List.take_sublist (k.val + 1) old.val).countP_le (p := occb)
            rw [countP_take_succ _ _ h, nob] at this; simpa using this
          omega)
      have bucket : (⟨old.val[k.val].payload, old.val[k.val].slot⟩ : packet_store.Bucket) =
          old.val[k.val] := rfl
      obtain ⟨N, run, rest⟩ := grow_loop_spec old sh0 Iold { self with buckets := v } Iv hsh k1
        (by omega)
        (by rw [cv, cnt, kv, countP_take_succ _ _ h, nob]; simp)
        (fun x => by
          rw [hv x, has x, kv, bucket]
          constructor
          · rintro (⟨j, h1, h2, h3, h4⟩ | rfl)
            · exact ⟨j, by omega, h2, h3, h4⟩
            · exact ⟨k.val, by omega, h, oo, bat_lt h⟩
          · rintro ⟨j, h1, h2, h3, h4⟩
            rcases Nat.lt_or_ge j k.val with lt | ge
            · exact Or.inl ⟨j, lt, h2, h3, h4⟩
            · have : j = k.val := by omega
              subst this; right; rw [← h4, bat_lt h])
        (by rw [lv, size])
      refine ⟨N, ?_, rest⟩
      have hob : (old.val[k.val].slot != packet_store.EMPTY) = true := by simpa using ob
      simp only [hob, ite_true, pl, add, bind_ok]
      exact run
termination_by old.val.length - k.val

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem bat_replicate (m j : Nat) : bat (List.replicate m packet_store.EMPTY_BUCKET) j =
    packet_store.EMPTY_BUCKET := by
  unfold bat; rw [List.getD_eq_getElem?_getD]
  by_cases h : j < m
  · rw [List.getElem?_replicate, ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- Growth doubles an index of at most `2^30` buckets and keeps its buckets. -/
theorem grow_spec {V : Type} (s : packet_store.Slab V) (I : Index s.buckets.val s.shift.val)
    (small : 34 ≤ s.shift.val) :
    ∃ N : alloc.vec.Vec packet_store.Bucket, ∃ sh : U32,
      packet_store.Slab.grow s = ok { s with buckets := N, shift := sh } ∧
      sh.val + 1 = s.shift.val ∧ Index N.val sh.val ∧
      N.val.length = 2 * s.buckets.val.length ∧
      N.val.countP occb = s.buckets.val.countP occb ∧
      ∀ x, HasB N.val x ↔ HasB s.buckets.val x := by
  have big := I.big
  obtain ⟨k, k31⟩ := I.k
  have n30 : s.buckets.val.length ≤ 2 ^ 30 := by
    rw [k]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨b2, mul, bv⟩ := Protocols.success
    (Usize.mul_spec (x := alloc.vec.Vec.len s.buckets) (y := 2#usize) (by simp; scalar_tac))
  have bv' : b2.val = 2 * s.buckets.val.length := by simp at bv; omega
  obtain ⟨v, fe, vv⟩ := Protocols.success (alloc.vec.from_elem_global_spec
    packet_store.Bucket.Insts.CoreCloneClone packet_store.EMPTY_BUCKET b2 rfl)
  obtain ⟨sh, sub, shv⟩ := Protocols.success (U32.sub_spec (x := s.shift) (y := 1#u32)
    (by simp; omega))
  have shv' : sh.val + 1 = s.shift.val := by simp at shv; omega
  have vl : v.val.length = 2 * s.buckets.val.length := by rw [← bv']; exact vv.2
  have sle := I.shift_le
  have Inew : Index v.val sh.val := by
    have emp : ∀ j, ¬ occ (bat v.val j) := fun j => by
      rw [vv.1, bat_replicate]; exact empty_bucket
    refine ⟨?_, by omega, by omega, fun i j _ _ oi => absurd oi (emp i),
      fun j _ oj => absurd oj (emp j), ?_⟩
    · rw [vl, k, show 64 - sh.val = (64 - s.shift.val) + 1 by omega, Nat.pow_succ]; ring
    · have : v.val.countP occb = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        rw [vv.1] at ha
        rw [List.eq_of_mem_replicate ha]
        have := empty_bucket; unfold occb; simp only [occ, not_not] at this; simp [this]
      omega
  obtain ⟨N, run, IN, lN, cN, hN⟩ := grow_loop_spec s.buckets s.shift.val I
    { s with buckets := v, shift := sh } Inew shv' 0#usize (by simp)
    (by
      have : v.val.countP occb = 0 := by
        rw [List.countP_eq_zero]
        intro a ha; rw [vv.1] at ha; rw [List.eq_of_mem_replicate ha]
        have := empty_bucket; unfold occb; simp only [occ, not_not] at this; simp [this]
      simp [this])
    (fun x => by
      unfold HasB
      constructor
      · rintro ⟨j, -, oj, -⟩; rw [vv.1, bat_replicate] at oj; exact absurd oj empty_bucket
      · rintro ⟨j, hj, -⟩; simp at hj)
    vl
  refine ⟨N, sh, ?_, shv', IN, lN, cN, hN⟩
  have fits : alloc.vec.Vec.len s.buckets ≤ packet_store.LARGEST_GROWN := by
    rw [UScalar.le_equiv, alloc.vec.Vec.len_val]
    simp only [packet_store.LARGEST_GROWN, alloc.vec.Vec.length]; scalar_tac
  simp only [packet_store.Slab.grow, massert, fits, ite_true, mul, fe, sub, bind_ok,
    core.mem.replace]
  exact run

/-- An index of more than `2^30` buckets does not double: the growth fails. -/
theorem grow_full {V : Type} (s : packet_store.Slab V) (full : 2 ^ 30 < s.buckets.val.length) :
    ∃ e, packet_store.Slab.grow s = fail e := by
  have over : ¬ alloc.vec.Vec.len s.buckets ≤ packet_store.LARGEST_GROWN := by
    rw [UScalar.le_equiv, alloc.vec.Vec.len_val]
    simp only [packet_store.LARGEST_GROWN, alloc.vec.Vec.length]; scalar_tac
  exact ⟨_, by simp only [packet_store.Slab.grow, massert, over, ite_false, bind_fail]; rfl⟩

end StoreProof
