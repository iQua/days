import Proof.Rail.Funs
import Proof.Rail.Spec
import Proof.Words

/-! SimAI's hash, addresses and ports in the shipped words. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

theorem size32 : UScalar.size .U32 = word := by
  rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
  rfl

theorem size32' : U32.size = word := by
  simp [U32.size, U32.numBits, word]

theorem u32_lt (x : U32) : x.val < word := by
  have := x.hBounds
  rw [UScalarTy.U32_numBits_eq] at this
  exact this

theorem rotate_val (x r : U32) (hr : r.val < 32) :
    (core.num.U32.rotate_left x r).val = rotl x.val r.val := by
  change (x.bv.rotateLeft r.val).toNat = _
  rw [BitVec.toNat_rotateLeft]
  simp only [Nat.mod_eq_of_lt hr, rotl, word]
  rfl

theorem mul_val (x y : U32) : (core.num.U32.wrapping_mul x y).val = x.val * y.val % word := by
  rw [core.num.U32.wrapping_mul_val_eq, size32]

theorem add_val (x y : U32) : (core.num.U32.wrapping_add x y).val = (x.val + y.val) % word := by
  rw [core.num.U32.wrapping_add_val_eq, size32]

/-- The rotated word of one block, before its shift. -/
def mixed (h k : U32) : U32 :=
  core.num.U32.rotate_left
    (h ^^^ core.num.U32.wrapping_mul
      (core.num.U32.rotate_left (core.num.U32.wrapping_mul k 3432918353#u32) 15#u32)
      461845907#u32) 13#u32

/-- One iteration of the shipped loop is one block of `EcmpHash`. -/
theorem round (h k : U32) :
    ∃ s, mixed h k <<< 2#i32 = ok s ∧
      (core.num.U32.wrapping_add (core.num.U32.wrapping_add (mixed h k) s)
        3864292196#u32).val = block h.val k.val := by
  let a := core.num.U32.wrapping_mul k 3432918353#u32
  let b := core.num.U32.rotate_left a 15#u32
  let c := core.num.U32.wrapping_mul b 461845907#u32
  let d := h ^^^ c
  let e := core.num.U32.rotate_left d 13#u32
  obtain ⟨s, hs, sv, _⟩ := success (U32.ShiftLeft_IScalar_spec e 2#i32 (by decide) (by decide))
  refine ⟨s, hs, ?_⟩
  have hb : b.val = rotl (k.val * 0xcc9e2d51 % word) 15 := by
    rw [rotate_val a 15#u32 (by decide), mul_val]
    rfl
  have hc : c.val = rotl (k.val * 0xcc9e2d51 % word) 15 * 0x1b873593 % word := by
    rw [mul_val, hb]
    rfl
  have hd : d.val = h.val ^^^ (rotl (k.val * 0xcc9e2d51 % word) 15 * 0x1b873593 % word) := by
    rw [UScalar.val_xor, hc]
  have he : e.val = rotl (h.val ^^^ (rotl (k.val * 0xcc9e2d51 % word) 15 * 0x1b873593 % word)) 13 := by
    rw [rotate_val d 13#u32 (by decide), hd]
    rfl
  have two : (2#i32).toNat = 2 := by decide
  have c32 : (3864292196#u32).val = 0xe6546b64 := by decide
  change (core.num.U32.wrapping_add (core.num.U32.wrapping_add e s) 3864292196#u32).val = _
  rw [add_val, add_val, sv, size32', he, two, c32]
  simp only [block]
  generalize rotl _ 13 = x
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- The words of an array as natural numbers. -/
def vals {n : Usize} (a : Array U32 n) : List Nat := a.val.map (·.val)

theorem hash_loop (words : Array U32 3#usize) (hash : U32) (i : Usize) (hi : i.val ≤ 3) :
    ∃ h, topos.rail.simai_ecmp_hash_loop words hash i = ok h ∧
      h.val = ((vals words).drop i.val).foldl block hash.val := by
  rw [topos.rail.simai_ecmp_hash_loop.eq_def]
  by_cases lt : i.val < 3
  · have lt' : i < 3#usize := by scalar_tac
    have len : words.val.length = 3 := words.property
    obtain ⟨k, hk, kv⟩ := success (Array.index_usize_spec words i (by scalar_tac))
    obtain ⟨s, hs, hv⟩ := round hash k
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨r, run, rv⟩ := hash_loop words
      (core.num.U32.wrapping_add (core.num.U32.wrapping_add (mixed hash k) s) 3864292196#u32)
      i1 (by simp at i1v; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hk, lift, bind_ok]
      simp only [mixed] at hs run
      simp only [hs, bind_ok, hi1, run]
    · rw [rv, hv]
      have drop : (vals words).drop i.val = k.val :: (vals words).drop i1.val := by
        simp at i1v
        rw [i1v, vals]
        rw [List.drop_eq_getElem_cons (by simp [len]; omega)]
        simp [kv]
      rw [drop, List.foldl_cons]
  · have ge : ¬ i < 3#usize := by scalar_tac
    have three : i.val = 3 := by omega
    refine ⟨hash, by simp only [ge, ↓reduceIte], ?_⟩
    have len : (vals words).length = 3 := by simp [vals, words.property]
    rw [three, List.drop_eq_nil_of_le (by omega), List.foldl_nil]
termination_by 3 - i.val
decreasing_by simp at i1v; omega

private theorem shr (x : U32) (n : Nat) (y : I32) (hy : IScalar.toNat y = n) (h0 : 0 ≤ y.val)
    (h1 : y.val < 32) : ∃ z, x >>> y = ok z ∧ z.val = x.val >>> n := by
  obtain ⟨z, hz, zv, _⟩ := success (U32.ShiftRight_IScalar_spec x y h0 h1)
  exact ⟨z, hz, by rw [zv, hy]⟩

/-- `simai_ecmp_hash` is `EcmpHash` of the three words with the switch's seed. -/
theorem hash_refines (words : Array U32 3#usize) (seed : U32) :
    ∃ h, topos.rail.simai_ecmp_hash words seed = ok h ∧
      h.val = ecmpHash (vals words) seed.val := by
  obtain ⟨a, ha, av⟩ := hash_loop words seed 0#usize (by decide)
  let b := a ^^^ 12#u32
  obtain ⟨c, hc, cv⟩ := shr b 16 16#i32 (by decide) (by decide) (by decide)
  let d := core.num.U32.wrapping_mul (b ^^^ c) 2246822507#u32
  obtain ⟨e, he, ev⟩ := shr d 13 13#i32 (by decide) (by decide) (by decide)
  let g := core.num.U32.wrapping_mul (d ^^^ e) 3266489909#u32
  obtain ⟨i, hi, iv⟩ := shr g 16 16#i32 (by decide) (by decide) (by decide)
  refine ⟨g ^^^ i, ?_, ?_⟩
  · dsimp only [g, d, b] at hc he hi
    simp only [topos.rail.simai_ecmp_hash, ha, lift, bind_ok, hc, he, hi]
    rfl
  · have len : (vals words).length = 3 := by simp [vals, words.property]
    have bv : b.val = a.val ^^^ (4 * (vals words).length) := by
      rw [UScalar.val_xor, len]; rfl
    have dv : d.val = (b.val ^^^ (b.val >>> 16)) * 0x85ebca6b % word := by
      rw [mul_val, UScalar.val_xor, cv]; rfl
    have gv : g.val = (d.val ^^^ (d.val >>> 13)) * 0xc2b2ae35 % word := by
      rw [mul_val, UScalar.val_xor, ev]; rfl
    rw [UScalar.val_xor, iv, gv, dv, bv, av]
    simp only [ecmpHash, fmix]
    rfl

/-- The address of node `id`, as SimAI's `node_id_to_ip` writes it. -/
theorem ip_refines (id : U32) :
    ∃ ip, topos.rail.simai_node_ip id = ok ip ∧ ip.val = nodeIp id.val := by
  obtain ⟨s, hs, sv, _⟩ := success (U32.ShiftLeft_IScalar_spec id 8#i32 (by decide) (by decide))
  refine ⟨core.num.U32.wrapping_add 184549377#u32 s, ?_, ?_⟩
  · simp only [topos.rail.simai_node_ip, hs, bind_ok]
  · have eight : (8#i32).toNat = 8 := by decide
    have c : (184549377#u32).val = 0x0b000001 := by decide
    have lt := u32_lt id
    rw [add_val, sv, size32', eight, c, Nat.shiftLeft_eq, nodeIp]
    simp only [word] at lt ⊢
    omega

/-- The port of the `ordinal`-th message: SimAI's 16-bit counter started at 10000. -/
theorem sport_refines (ordinal : U64) :
    ∃ p, topos.rail.RailProfile.simai_sport ordinal = ok p ∧ p.val = sport ordinal.val := by
  refine ⟨UScalar.cast .U16 (core.num.U64.wrapping_add (UScalar.cast .U64 10000#u16) ordinal),
    ?_, ?_⟩
  · unfold topos.rail.RailProfile.simai_sport topos.rail.SIMAI_FIRST_SPORT
    simp only [lift, bind_ok]
  simp only [UScalar.cast_val_eq, core.num.U64.wrapping_add_val_eq, UScalarTy.U16_numBits_eq,
    UScalarTy.U64_numBits_eq, sport]
  rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  have : (10000#u16).val = 10000 := by decide
  rw [this, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (by decide : 10000 < 2 ^ 64)]

end RailProof
