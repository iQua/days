import Proof.DepthStore.Lookup
import Proof.Words

namespace DepthStoreProof

open Aeneas Aeneas.Std Result RustDepthStore.packet_store

/-- Wrapping multiply, logical shift, and the target-width usize cast. -/
def home (id : U64) (shift : U32) : Nat :=
  (((id.val * 11400714819323198485) % 2^64) >>> shift.val) % 2^UScalarTy.Usize.numBits

theorem bucket_of_refines (id : U64) (shift : U32) (h : shift.val < 64) :
    ∃ i, bucket_of id shift = ok i ∧ i.val = home id shift := by
  let x := core.num.U64.wrapping_mul id FIBONACCI
  obtain ⟨z, hz, hv, _⟩ := Protocols.success (U64.ShiftRight_spec x shift h)
  refine ⟨UScalar.cast .Usize z, ?_, ?_⟩
  · dsimp only [x] at hz
    simp only [bucket_of, lift, bind_ok, hz]
  · rw [UScalar.cast_val_eq, hv, home]
    dsimp only [x]
    rw [core.num.U64.wrapping_mul_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq, FIBONACCI]
    rfl

/-- A finite probe ending at the first empty slot or matching bucket.
    A corrupt table may have no such path. -/
inductive Probe (bs : List Bucket) (id : U64) : Nat → Option Nat → Prop where
  | empty {i b} (read : bs[i]? = some b) (free : b.slot = EMPTY) : Probe bs id i none
  | found {i b} (read : bs[i]? = some b) (used : b.slot ≠ EMPTY)
      (hit : b.payload = id) : Probe bs id i (some i)
  | next {i b answer} (read : bs[i]? = some b) (used : b.slot ≠ EMPTY)
      (miss : b.payload ≠ id) (rest : Probe bs id ((i + 1) &&& (bs.length - 1)) answer) :
      Probe bs id i answer

private theorem vec_read {V : Type} (v : alloc.vec.Vec V) (i : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice V) v i =
      ofOption v.val[i.val]? .arrayOutOfBounds := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq, show v.slice.val = v.val from rfl]
  cases v.val[i.val]? <;> rfl

theorem probe_refines (buckets : alloc.vec.Vec Bucket) (id : U64) {start : Nat}
    {answer : Option Nat} (path : Probe buckets.val id start answer) (mask i : Usize)
    (hm : mask.val = buckets.val.length - 1) (hi : i.val = start) :
    ∃ found, Slab.find_loop buckets id mask i = ok found ∧ found.map (·.val) = answer := by
  induction path generalizing i with
  | empty read free =>
    refine ⟨none, ?_, rfl⟩
    rw [Slab.find_loop.eq_1, vec_read, hi, read]
    simp [ofOption, free]
  | found read used hit =>
    refine ⟨some i, ?_, by simp [hi]⟩
    rw [Slab.find_loop.eq_1, vec_read, hi, read]
    simp [ofOption, used, hit]
  | next read used miss _ ih =>
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    have size := buckets.property
    obtain ⟨j, add, hv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
      (by rw [show (1#usize).val = 1 from rfl]; omega))
    obtain ⟨found, run, result⟩ := ih (j &&& mask)
      (by rw [UScalar.val_and, hv, hi, hm]; rfl)
    refine ⟨found, ?_, result⟩
    rw [Slab.find_loop.eq_1, vec_read, hi, read]
    simp [ofOption, used, miss, add, lift, run]

theorem find_refines {V : Type} (s : Slab V) (id : U64) {answer : Option Nat}
    (shift : s.shift.val < 64)
    (path : Probe s.buckets.val id (home id s.shift) answer) :
    ∃ found, s.find id = ok found ∧ found.map (·.val) = answer := by
  have nonempty : 0 < s.buckets.val.length := by
    cases path with
    | empty read _ | found read _ _ | next read _ _ _ =>
      have := (List.getElem?_eq_some_iff.mp read).choose
      omega
  obtain ⟨mask, hm, mv, _⟩ := Protocols.success (Usize.sub_spec
    (x := s.buckets.len) (y := 1#usize) (by rw [alloc.vec.Vec.len_val]; exact nonempty))
  obtain ⟨i, hi, iv⟩ := bucket_of_refines id s.shift shift
  obtain ⟨found, run, result⟩ := probe_refines s.buckets id path mask i mv iv
  exact ⟨found, by simp only [Slab.find, Slab.mask, hm, hi, bind_ok, run], result⟩

/-- All slot outcomes, including a bad index or a bucket that points
    to a vacant slot. The u32-to-usize cast retains the target width. -/
def resolve {V : Type} (s : Slab V) : Option Nat → Result (Option V)
  | none => ok none
  | some i =>
    match s.buckets.val[i]? with
    | none => fail .arrayOutOfBounds
    | some b =>
      match s.slots.val[(UScalar.cast .Usize b.slot).val]? with
      | none => fail .arrayOutOfBounds
      | some (.Vacant _) => fail .panic
      | some (.Full p) => ok (some p)

theorem get_refines {V : Type} (s : Slab V) (id : U64) {answer : Option Nat}
    (shift : s.shift.val < 64)
    (path : Probe s.buckets.val id (home id s.shift) answer) :
    s.get id = resolve s answer := by
  obtain ⟨found, run, rfl⟩ := find_refines s id shift path
  cases found with
  | none =>
    simp [Slab.get, run, resolve,
      RustDepthStore.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      RustDepthStore.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      RustDepthStore.core.intrinsics.assume]
    change (do massert (0#isize = 0#isize); ok none) = (ok none : Result (Option V))
    simp [massert]
  | some i =>
    simp only [Slab.get, run, resolve, bind_ok,
      RustDepthStore.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      Option.map_some, vec_read, lift]
    cases b : s.buckets.val[i.val]? with
    | none => simp [ofOption]
    | some bucket =>
      simp only [ofOption, bind_ok]
      cases slot : s.slots.val[(UScalar.cast .Usize bucket.slot).val]? with
      | none => simp
      | some x => cases x <;> simp [Slab.full]

/-- An empty bucket at finite circular distance bounds the search even
    if every intervening bucket holds a different payload. -/
private theorem reach_empty (bs : List Bucket) (id : U64) (k i distance : Nat)
    (shape : bs.length = 2^k) (start : i < bs.length) (b : Bucket)
    (read : bs[(i + distance) % bs.length]? = some b) (free : b.slot = EMPTY) :
    ∃ answer, Probe bs id i answer := by
  induction distance generalizing i with
  | zero =>
    rw [Nat.add_zero, Nat.mod_eq_of_lt start] at read
    exact ⟨none, .empty read free⟩
  | succ d ih =>
    have here := List.getElem?_eq_getElem start
    by_cases vacant : bs[i].slot = EMPTY
    · exact ⟨none, .empty here vacant⟩
    by_cases hit : bs[i].payload = id
    · exact ⟨some i, .found here vacant hit⟩
    let j := (i + 1) &&& (bs.length - 1)
    have next : j = (i + 1) % bs.length := by
      dsimp only [j]
      rw [shape, Nat.and_two_pow_sub_one_eq_mod]
    have valid : j < bs.length := by rw [next]; exact Nat.mod_lt _ (by omega)
    have future : bs[(j + d) % bs.length]? = some b := by
      rw [next, Nat.mod_add_mod, show i + 1 + d = i + d.succ by omega]
      exact read
    obtain ⟨answer, path⟩ := ih j valid future
    exact ⟨answer, .next here vacant hit path⟩

/-- Every lookup has a finite path on the representation of
    packet_store.rs:72–99 with at least one free bucket. No assumptions
    about the occupied slots, their payloads, or probe lengths. -/
theorem probe_exists {V : Type} (s : Slab V) (id : U64) (k : Nat)
    (shape : s.buckets.val.length = 2^k) (bits : s.shift.val + k = 64)
    (empty : ∃ (j : Nat) (b : Bucket), s.buckets.val[j]? = some b ∧ b.slot = EMPTY) :
    ∃ answer, Probe s.buckets.val id (home id s.shift) answer := by
  have bound : home id s.shift < s.buckets.val.length := by
    rw [home, shape, Nat.shiftRight_eq_div_pow]
    refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, bits]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨j, b, read, free⟩ := empty
  have hj := (List.getElem?_eq_some_iff.mp read).choose
  let i := home id s.shift
  let d := s.buckets.val.length - i + j
  have target : (i + d) % s.buckets.val.length = j := by
    have eq : i + d = s.buckets.val.length + j := by
      unfold d i
      omega
    rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  apply reach_empty _ _ k i d shape bound b _ free
  rwa [target]

/-- The extracted slab lookup is determined by the first matching
    payload or empty bucket, even when the probe run wraps. An occupied
    bucket that points outside the slab or at a vacancy fails explicitly. -/
theorem slab_lookup {V : Type} (s : Slab V) (id : U64) (k : Nat)
    (shape : s.buckets.val.length = 2^k) (bits : s.shift.val + k = 64) (nontrivial : 0 < k)
    (empty : ∃ (j : Nat) (b : Bucket), s.buckets.val[j]? = some b ∧ b.slot = EMPTY) :
    ∃ answer, Probe s.buckets.val id (home id s.shift) answer ∧ s.get id = resolve s answer := by
  obtain ⟨answer, path⟩ := probe_exists s id k shape bits empty
  exact ⟨answer, path, get_refines s id (by omega) path⟩

theorem Probe.hit {bs : List Bucket} {id : U64} {start i : Nat}
    (path : Probe bs id start (some i)) :
    ∃ b : Bucket, bs[i]? = some b ∧ b.slot ≠ EMPTY ∧ b.payload = id := by
  generalize eq : some i = answer at path
  induction path with
  | empty => contradiction
  | found read used hit =>
    cases eq
    exact ⟨_, read, used, hit⟩
  | next _ _ _ _ ih => exact ih eq

/-- Well-formed occupied buckets point to full slots. On this domain the
    actual indexed-slab lookup always returns. A successful path still
    determines which slot is read. -/
theorem slab_total {V : Type} (s : Slab V) (id : U64) (k : Nat)
    (shape : s.buckets.val.length = 2^k) (bits : s.shift.val + k = 64) (nontrivial : 0 < k)
    (empty : ∃ (j : Nat) (b : Bucket), s.buckets.val[j]? = some b ∧ b.slot = EMPTY)
    (valid : ∀ b ∈ s.buckets.val, b.slot ≠ EMPTY →
      ∃ v, s.slots.val[(UScalar.cast .Usize b.slot).val]? = some (.Full v)) :
    ∃ v, s.get id = ok v := by
  obtain ⟨answer, path, run⟩ := slab_lookup s id k shape bits nontrivial empty
  rw [run]
  cases answer with
  | none => exact ⟨none, rfl⟩
  | some i =>
    obtain ⟨b, read, used, _⟩ := path.hit
    obtain ⟨v, slot⟩ := valid b (List.mem_of_getElem? read) used
    exact ⟨some v, by rw [resolve, read]; simp only [slot]⟩

end DepthStoreProof
