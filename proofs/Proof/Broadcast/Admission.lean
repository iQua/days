import Proof.Broadcast.Funs
import Proof.Broadcast.Laws
import Proof.Words

/-! Word-level broadcast gates. The short-circuit tests imply both
subtraction and multiplication are defined on the branch that uses them.
A stripe needs only an in-range channel, even on an invalid image. -/

namespace BroadcastProof.Admission

open Aeneas Aeneas.Std Result Protocols RustBroadcast BroadcastSpec

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

theorem max32 : core.num.U32.MAX.val = 2^32-1 := by
  simp [core.num.U32.MAX]; decide

private theorem fits32 (x : U64) : x ≤ UScalar.cast .U64 core.num.U32.MAX ↔ x.val < 2^32 := by
  change x.val ≤ (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
  rw [widen,max32]
  omega

theorem fits_refines (n total : U64) (root : U32) (channels : U64) :
    broadcast.fits n total root channels = ok (fits n.val total.val root.val channels.val) := by
  have ht : total.val < 2^64 := by scalar_tac
  have hr : UScalar.cast .U64 root < n ↔ root.val < n.val := by rw [UScalar.lt_equiv,widen]
  have pos : channels > 0#u64 ↔ 0 < channels.val := Iff.rfl
  have len : channels ≤ total ↔ channels.val ≤ total.val := Iff.rfl
  simp only [broadcast.fits,lift,bind_ok,hr,fits32,pos,len]
  by_cases inside : root.val < n.val ∧ n.val < 2^32 ∧ 0 < channels.val ∧
      channels.val < 2^32 ∧ channels.val ≤ total.val
  · obtain ⟨hr,hn,hc,limit,enough⟩ := inside
    obtain ⟨m,sub,mv,-⟩ := success (U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
    have safe := Nat.mul_lt_mul_of_lt_of_lt limit (show m.val < 2^32 by scalar_tac)
    obtain ⟨d,mul,dv⟩ := success (U64.mul_spec (x := channels) (y := m) (by scalar_tac))
    simp only [hr,hn,hc,limit,enough,↓reduceIte,sub,mul,bind_ok,dv,mv,
      show (1#u64).val = 1 from rfl,fits,ht,decide_true,Bool.true_and]
  · have decline : fits n.val total.val root.val channels.val = false := by
      rw [Bool.eq_false_iff,Ne,fits_iff]; tauto
    rw [decline]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> first | rfl | exact (inside (by exact ⟨by assumption,by assumption,by assumption,
      by assumption,by assumption⟩)).elim

theorem executor_stripe_refines (total : U64) (channels k : U32) (hk : k.val < channels.val) :
    ∃ pos bytes : U64, broadcast.stripe total channels k = ok (pos,bytes) ∧
      (pos.val,bytes.val) = stripe total.val channels.val k.val := by
  obtain ⟨q,hq,qv⟩ := success (U64.div_spec total (y := UScalar.cast .U64 channels)
    (by rw [widen]; omega))
  rw [widen] at qv
  have prod : k.val * q.val ≤ total.val := by
    rw [qv]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)) (Nat.mul_div_le _ _)
  obtain ⟨x,hx,xv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 k) (y := q)
    (by rw [widen]; scalar_tac))
  rw [widen] at xv
  obtain ⟨i,hi,iv⟩ := success (U32.add_spec (x := k) (y := 1#u32) (by scalar_tac))
  obtain ⟨y,hy,yv,-⟩ := success (U64.sub_spec (x := total) (y := x) (by omega))
  have last : i = channels ↔ k.val + 1 = channels.val := by rw [UScalar.eq_equiv,iv]; rfl
  simp only [broadcast.stripe,lift,bind_ok,hq,hx,hi,last,stripe]
  split
  · exact ⟨x,y,by simp only [hy,bind_ok],by rw [yv,xv,qv]⟩
  · exact ⟨x,q,rfl,by rw [xv,qv]⟩

theorem judge_refines (n : U32) (total channels : U64) (contiguous counts : Bool) :
    validate.broadcast.judge n total channels contiguous counts =
      ok (decide (2 ≤ n.val) && fits n.val total.val 0 channels.val && contiguous && counts) := by
  have big : n ≥ 2#u32 ↔ 2 ≤ n.val := Iff.rfl
  simp only [validate.broadcast.judge,big,lift,bind_ok,fits_refines,widen,
    show (0#u32).val = 0 from rfl]
  by_cases live : 2 ≤ n.val
  · cases hf : fits n.val total.val 0 channels.val <;> cases contiguous <;> simp [live]
  · simp [live]

end BroadcastProof.Admission
