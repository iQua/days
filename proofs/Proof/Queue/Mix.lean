import Proof.Time.Funs
import Proof.Words
import LeanGuard.Days.Semantics

namespace EcnProof

open Aeneas Aeneas.Std Result Protocols RustTime LeanGuard.Days Semantics

/-- The wrapping operations, XORs and three constant right shifts of the
    extracted SplitMix64 function give precisely the natural-number fold. -/
theorem mix_refines (x : U64) :
    ∃ r, splitmix.mix x = ok r ∧ r.val = SplitMix.mix x.val := by
  have size : UScalar.size .U64 = SplitMix.modulus := by
    rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
    rfl
  let a := core.num.U64.wrapping_add x 11400714819323198485#u64
  obtain ⟨s, hs, hsn, _⟩ := success (U64.ShiftRight_IScalar_spec a 30#i32 (by decide) (by decide))
  let b := core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64
  obtain ⟨t, ht, htn, _⟩ := success (U64.ShiftRight_IScalar_spec b 27#i32 (by decide) (by decide))
  let c := core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64
  obtain ⟨u, hu, hun, _⟩ := success (U64.ShiftRight_IScalar_spec c 31#i32 (by decide) (by decide))
  refine ⟨c ^^^ u, ?_, ?_⟩
  · dsimp only [c, b, a] at hs ht hu ⊢
    simp only [splitmix.mix, lift, bind_ok, hs, ht, hu]
  · change s.val = a.val >>> 30 at hsn
    change t.val = b.val >>> 27 at htn
    change u.val = c.val >>> 31 at hun
    have hbase : a.val = SplitMix.wrap (x.val + SplitMix.golden) := by
      dsimp only [a]
      rw [core.num.U64.wrapping_add_val_eq, size]
      rfl
    have hmid : b.val = SplitMix.wrap ((a.val ^^^ (a.val >>> 30)) * 0xbf58476d1ce4e5b9) := by
      dsimp only [b]
      rw [core.num.U64.wrapping_mul_val_eq, size, UScalar.val_xor, hsn]
      rfl
    have hend : c.val = SplitMix.wrap ((b.val ^^^ (b.val >>> 27)) * 0x94d049bb133111eb) := by
      dsimp only [c]
      rw [core.num.U64.wrapping_mul_val_eq, size, UScalar.val_xor, htn]
      rfl
    rw [UScalar.val_xor, hun, hend, hmid, hbase]
    rfl

theorem key_refines (seed node queue : U64) :
    ∃ k, ecn_ramp.ecn_queue_key seed node queue = ok k ∧
      k.val = Aqm.queueKey seed.val node.val queue.val := by
  obtain ⟨a, ha, av⟩ := mix_refines (seed ^^^ ecn_ramp.ECN_RAMP_DOMAIN)
  obtain ⟨b, hb, bv⟩ := mix_refines (a ^^^ node)
  obtain ⟨k, hk, kv⟩ := mix_refines (b ^^^ queue)
  refine ⟨k, ?_, ?_⟩
  · simp only [ecn_ramp.ecn_queue_key, lift, bind_ok, ha, hb, hk]
  · rw [kv, UScalar.val_xor, bv, UScalar.val_xor, av, UScalar.val_xor, ecn_ramp.ECN_RAMP_DOMAIN]
    rfl

theorem draw_refines (key payload : U64) :
    ∃ u, ecn_ramp.ecn_draw key payload = ok u ∧ u.val = Aqm.draw key.val payload.val := by
  obtain ⟨u, hu, huv⟩ := mix_refines (key ^^^ payload)
  refine ⟨u, ?_, ?_⟩
  · simp only [ecn_ramp.ecn_draw, lift, bind_ok, hu]
  · rw [huv, UScalar.val_xor, Aqm.draw]

end EcnProof
