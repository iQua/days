import Proof.Nvls.Funs
import Proof.Nvls.Laws
import Proof.Words

/-! Executor arithmetic, including all branches of the scalar gate.
Products of two words are widened before multiplication. The final
round may align past a word boundary, so its stride is clipped before
being narrowed. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

private theorem wide32 (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

private theorem wide64 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

private theorem narrow (x : U128) (h : x.val < 2^64) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ x h

private theorem ceil_eq (x y : Nat) : x ⌈/⌉ y = NvlsSpec.ceilDiv x y := by
  rw [Nat.ceilDiv_eq_add_pred_div,NvlsSpec.ceilDiv]

private theorem wide_product (x y : U128) (hx : x.val < 2^64) (hy : y.val < 2^64) :
    ∃ z : U128, x * y = ok z ∧ z.val = x.val * y.val := by
  have high := Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact success (U128.mul_spec (by rw [U128.max_eq]; omega))

theorem parts_refines (total : U64) (heads : U32) (chunk : U64)
    (hm : 0 < heads.val) (hb : 0 < chunk.val) :
    ∃ f r w : U64, nvls.parts total heads chunk = ok (f,r,w) ∧
      f.val = full total.val heads.val chunk.val ∧ r.val = total.val - f.val * chunk.val ∧
      w.val = tail r.val heads.val := by
  have ht : total.val < 2^64 := by scalar_tac
  obtain ⟨unit,hunit,uv⟩ := wide_product (UScalar.cast .U128 heads)
    (UScalar.cast .U128 chunk) (by rw [wide32]; scalar_tac) (by rw [wide64]; scalar_tac)
  rw [wide32,wide64] at uv
  obtain ⟨rounds,hq,qv⟩ := success (U128.div_spec (UScalar.cast .U128 total) (y := unit)
    (by rw [uv]; exact Nat.ne_of_gt (Nat.mul_pos hm hb)))
  rw [wide64,uv] at qv
  obtain ⟨wide,hf,fv⟩ := wide_product rounds (UScalar.cast .U128 heads)
    (by rw [qv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ht)
    (by rw [wide32];scalar_tac)
  rw [qv,wide32] at fv
  change wide.val = full total.val heads.val chunk.val at fv
  have cap := full_bound total.val heads.val chunk.val
  rw [← fv] at cap
  have low := Nat.le_mul_of_pos_right wide.val hb
  have fits : wide.val < 2^64 := by omega
  obtain ⟨start,hs,sv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 wide) (y := chunk)
    (by rw [narrow wide fits,U64.max_eq]; omega))
  rw [narrow wide fits] at sv
  obtain ⟨r,hr,rv,_⟩ := success (U64.sub_spec (x := total) (y := start) (by omega))
  obtain ⟨avg,ha,av⟩ := success (core.num.U128.div_ceil.spec
    (UScalar.cast .U128 r) (UScalar.cast .U128 heads) (by rw [wide32]; omega))
  rw [wide64,wide32,ceil_eq] at av
  obtain ⟨packs,hp,pv⟩ := success (core.num.U128.div_ceil.spec avg 16384#u128 (by decide))
  rw [ceil_eq,show (16384#u128).val = 16384 from rfl] at pv
  have avgCap := ceilDiv_bound r.val heads.val
  have packsCap := ceilDiv_bound avg.val 16384
  have rBound : r.val < 2^64 := by scalar_tac
  obtain ⟨aligned,hx,xv⟩ := wide_product packs 16384#u128 (by omega) (by decide)
  let clipped := core.cmp.impls.OrdU128.min aligned (UScalar.cast .U128 r)
  have cv : clipped.val = min aligned.val r.val := by
    unfold clipped
    rw [core.cmp.impls.OrdU128.min_val,wide64]
  have bounded : clipped.val < 2^64 := by omega
  refine ⟨UScalar.cast .U64 wide,r,UScalar.cast .U64 clipped,?_,?_,?_,?_⟩
  · simp only [nvls.parts,lift,bind_ok,hunit,hq,hf,hs,hr,ha,hp,hx,clipped]
  · rw [narrow wide fits,fv]
  · rw [rv,sv,narrow wide fits]
  · rw [narrow clipped bounded,cv,xv,pv,av,tail,Nat.min_comm]
    rfl

theorem count_refines (total : U64) (heads : U32) (chunk : U64)
    (hm : 0 < heads.val) (hb : 0 < chunk.val) :
    ∃ k, nvls.count total heads chunk = ok k ∧
      k.val = NvlsSpec.count total.val heads.val chunk.val := by
  obtain ⟨f,r,w,hp,fv,rv,wv⟩ := parts_refines total heads chunk hm hb
  have val : NvlsSpec.count total.val heads.val chunk.val = f.val + NvlsSpec.ceilDiv r.val w.val := by
    simp only [NvlsSpec.count,wv,rv,fv]
  simp only [nvls.count,hp,bind_ok,val]
  change ∃ k : U64, (if r = 0#u64 then ok f else do
    let i ← core.num.U64.div_ceil r w
    f + i) = ok k ∧ k.val = _
  simp only [UScalar.eq_equiv,show (0#u64).val = 0 from rfl]
  split
  · next zero =>
    have := ceilDiv_bound r.val w.val
    exact ⟨f,rfl,by omega⟩
  · next nz =>
    obtain ⟨n,hn,nv⟩ := success (core.num.U64.div_ceil.spec r w
      (by rw [wv]; exact Nat.ne_of_gt (tail_pos (Nat.pos_of_ne_zero nz) hm)))
    rw [ceil_eq] at nv
    have cap := NvlsSpec.count_bound total.val heads.val hb
    have ht : total.val < 2^64 := by scalar_tac
    obtain ⟨z,hz,zv⟩ := success (U64.add_spec (x := f) (y := n) (by rw [U64.max_eq];omega))
    exact ⟨z,by simp only [hn,bind_ok,hz],by rw [zv,nv]⟩


theorem stripe_refines (total : U64) (heads : U32) (chunk : U64) (j : U32)
    (hm : 0 < heads.val) (hb : 0 < chunk.val)
    (hj : j.val < NvlsSpec.count total.val heads.val chunk.val) :
    ∃ offset bytes : U64, nvls.stripe total heads chunk j = ok (offset,bytes) ∧
      (offset.val,bytes.val) = stripe total.val heads.val chunk.val j.val := by
  obtain ⟨f,r,w,hp,fv,rv,wv⟩ := parts_refines total heads chunk hm hb
  let index := UScalar.cast .U64 j
  have idx : index.val = j.val := widen _
  have before : index < f ↔ j.val < f.val := by rw [UScalar.lt_equiv,idx]
  have ht : total.val < 2^64 := by scalar_tac
  have cap := full_bound total.val heads.val chunk.val
  rw [← fv] at cap
  simp only [nvls.stripe,hp,bind_ok,lift]
  change ∃ x y : U64, (if index < f then do
    let q ← index * chunk
    ok (q,chunk)
    else do
      let start ← total - r
      let idx ← index - f
      let delta ← idx * w
      let off ← start + delta
      let rem ← total - off
      ok (off,core.cmp.impls.OrdU64.min w rem)) = ok (x,y) ∧ (x.val,y.val) = _
  simp only [before,stripe,← fv,← rv,← wv]
  split
  · next low =>
    have small := Nat.mul_le_mul_right chunk.val (Nat.le_of_lt low)
    obtain ⟨x,hx,xv⟩ := success (U64.mul_spec (x := index) (y := chunk)
      (by rw [idx,U64.max_eq];omega))
    rw [idx] at xv
    exact ⟨x,chunk,by simp only [hx,bind_ok],by rw [xv]⟩
  · next high =>
    simp only [NvlsSpec.count,← fv,← rv] at hj
    have pos := (partial_iff hm).mp
      (show j.val - f.val < NvlsSpec.ceilDiv r.val (tail r.val heads.val) by omega)
    rw [← wv] at pos
    obtain ⟨start,hs,sv,_⟩ := success (U64.sub_spec (x := total) (y := r) (by omega))
    obtain ⟨i,hi,iv,_⟩ := success (U64.sub_spec (x := index) (y := f) (by omega))
    rw [idx] at iv
    obtain ⟨delta,hd,dv⟩ := success (U64.mul_spec (x := i) (y := w)
      (by rw [iv,U64.max_eq];omega))
    rw [iv] at dv
    obtain ⟨x,hx,xv⟩ := success (U64.add_spec (x := start) (y := delta) (by rw [U64.max_eq];omega))
    obtain ⟨y,hy,yv,_⟩ := success (U64.sub_spec (x := total) (y := x) (by omega))
    have startVal : start.val = f.val * chunk.val := by omega
    refine ⟨x,core.cmp.impls.OrdU64.min w y,?_,?_⟩
    · simp only [hs,hi,hd,hx,hy,bind_ok]
    · rw [core.cmp.impls.OrdU64.min_val,yv,xv,dv,startVal]

private theorem enabled (x : U64) : (x != 0#u64) = true ↔ 0 < x.val := by
  rw [bne_iff_ne,Ne,UScalar.eq_equiv]
  change x.val ≠ 0 ↔ _
  omega

theorem fits_refines (n total heads chunk reduce : U64) :
    nvls.fits n total heads chunk reduce =
      ok (fits n.val total.val heads.val chunk.val reduce.val) := by
  have two : n ≥ 2#u64 ↔ 2 ≤ n.val := Iff.rfl
  have bound : n ≤ UScalar.cast .U64 core.num.U32.MAX ↔ n.val < 2^32 := by
    change n.val ≤ (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
    rw [widen,show core.num.U32.MAX.val = 2^32-1 from rfl]
    omega
  have order : heads ≤ n ↔ heads.val ≤ n.val := Iff.rfl
  simp only [nvls.fits,lift,bind_ok,two,bound,order,enabled]
  by_cases good : 2 ≤ n.val ∧ n.val < 2^32 ∧ 0 < total.val ∧ 0 < heads.val ∧
      heads.val ≤ n.val ∧ 0 < chunk.val ∧ 0 < reduce.val
  · obtain ⟨lo,hi,ht,hm,inside,hb,hr⟩ := good
    have narrowM : (UScalar.cast .U32 heads).val = heads.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 2^32;omega)
    obtain ⟨k,hk,kv⟩ := count_refines total (UScalar.cast .U32 heads) chunk
      (by rw [narrowM];exact hm) hb
    rw [narrowM] at kv
    obtain ⟨x,hx,xv⟩ := success (U64.mul_spec (x := 2#u64) (y := n) (by scalar_tac))
    obtain ⟨y,hy,yv,_⟩ := success (U64.sub_spec (x := x) (y := 1#u64) (by scalar_tac))
    rw [xv] at yv
    change y.val = 2 * n.val - 1 at yv
    obtain ⟨z,hz,zv⟩ := wide_product (UScalar.cast .U128 k) (UScalar.cast .U128 y)
      (by rw [wide64];scalar_tac) (by rw [wide64];scalar_tac)
    rw [wide64,wide64,kv,yv] at zv
    have le : z ≤ UScalar.cast .U128 core.num.U32.MAX ↔ z.val < 2^32 := by
      change z.val ≤ (UScalar.cast .U128 core.num.U32.MAX).val ↔ _
      rw [wide32,show core.num.U32.MAX.val = 2^32-1 from rfl]
      omega
    have tb : total.val < 2^64 := by scalar_tac
    have cb : chunk.val < 2^64 := by scalar_tac
    have rb : reduce.val < 2^64 := by scalar_tac
    simp only [lo,hi,ht,hm,inside,hb,hr,↓reduceIte,hk,bind_ok,hx,hy,hz,le,zv,
      fits,tb,cb,rb,decide_true,Bool.true_and]
  · have refused : fits n.val total.val heads.val chunk.val reduce.val = false := by
      rw [Bool.eq_false_iff,Ne,fits_iff]
      tauto
    rw [refused]
    repeat' first | rfl | split
    exact (good ⟨by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption⟩).elim


theorem peer_refines (head i : U32) (lo : 0 < i.val) :
    ∃ r, nvls.peer head i = ok r ∧ r.val = peer head.val i.val := by
  have test : i ≤ head ↔ i.val ≤ head.val := Iff.rfl
  simp only [nvls.peer,peer,test]
  split
  · obtain ⟨r,hr,rv,_⟩ := success (U32.sub_spec (x := i) (y := 1#u32) (by scalar_tac))
    exact ⟨r,hr,rv⟩
  · exact ⟨i,rfl,rfl⟩

theorem channel_refines (width j : U32) (bound : width.val + j.val < 2^32) :
    ∃ c, nvls.channel width j = ok c ∧ c.val = channel width.val j.val :=
  success (U32.add_spec (x := width) (y := j) (by scalar_tac))

theorem timer_id_refines (gid : U64) (j : U32) (bound : gid.val < 2^30) :
    ∃ id, nvls.timer_id gid j = ok id ∧ id.val = timerId gid.val j.val := by
  have shift62 : (1#u64 <<< 62#i32 : Result U64) = ok 4611686018427387904#u64 := rfl
  have shift32 : (1#u64 <<< 32#i32 : Result U64) = ok 4294967296#u64 := rfl
  obtain ⟨mul,hm,mv⟩ := success (U64.mul_spec (x := gid) (y := 4294967296#u64) (by scalar_tac))
  change mul.val = gid.val * 2^32 at mv
  obtain ⟨base,hb,bv⟩ := success (U64.add_spec (x := 4611686018427387904#u64) (y := mul)
    (by scalar_tac))
  change base.val = 2^62 + mul.val at bv
  obtain ⟨id,hi,iv⟩ := success (U64.add_spec (x := base) (y := UScalar.cast .U64 j)
    (by rw [widen];scalar_tac))
  refine ⟨id,by simp only [nvls.timer_id,shift62,shift32,hm,hb,hi,lift,bind_ok],?_⟩
  rw [iv,bv,mv,widen,timerId]

/-- The input count is checked before expansion. Its 31-bit bound gives
room for every bit-time product and the reduction addend in u128. -/
theorem timer_refines (rate reduce bytes : U64) (k heads j : U32)
    (hr : 0 < rate.val) (hk : k.val < 2^31) (hm : 0 < heads.val) (hj : j.val < k.val) :
    let expected := timer rate.val reduce.val bytes.val (sharing k.val heads.val j.val)
    ∃ answer, nvls.timer rate reduce bytes k heads j = ok answer ∧
      answer.map (·.val) = if expected < 2^64 then some expected else none := by
  obtain ⟨x,hx,xv,_⟩ := success (U32.sub_spec (x := k) (y := 1#u32) (by scalar_tac))
  obtain ⟨z,hz,zv⟩ := success (U32.rem_spec j (y := heads) (by omega))
  have le := Nat.mod_le j.val heads.val
  change x.val = k.val - 1 at xv
  obtain ⟨gap,hg,gv,_⟩ := success (U32.sub_spec (x := x) (y := z) (by omega))
  obtain ⟨q,hq,qv⟩ := success (U32.div_spec gap (y := heads) (by omega))
  have high := Nat.div_le_self gap.val heads.val
  obtain ⟨c,hc,cv⟩ := success (U32.add_spec (x := 1#u32) (y := q) (by scalar_tac))
  rw [qv,gv,zv,xv] at cv
  change c.val = sharing k.val heads.val j.val at cv
  have bounded : c.val < 2^31 := by
    rw [cv]
    exact Nat.lt_of_le_of_lt (sharing_bounds hj _).2 hk
  have size : bytes.val < 2^64 := by scalar_tac
  obtain ⟨work,hw,wv⟩ := wide_product (UScalar.cast .U128 c) (UScalar.cast .U128 bytes)
    (by rw [wide32]; omega) (by rw [wide64]; exact size)
  rw [wide32,wide64] at wv
  have workBound := Nat.mul_lt_mul_of_lt_of_lt bounded size
  obtain ⟨bits,hb,bv⟩ := success (U128.mul_spec (x := work) (y := 8000000000#u128)
    (by rw [U128.max_eq,show (8000000000#u128).val = 8000000000 from rfl];omega))
  change bits.val = work.val * 8000000000 at bv
  obtain ⟨delay,hd,dv⟩ := success (core.num.U128.div_ceil.spec bits (UScalar.cast .U128 rate)
    (by rw [wide64];omega))
  rw [wide64,ceil_eq] at dv
  have maxDelay := ceilDiv_bound bits.val rate.val
  have base : reduce.val < 2^64 := by scalar_tac
  obtain ⟨endTime,he,ev⟩ := success (U128.add_spec (x := UScalar.cast .U128 reduce) (y := delay)
    (by rw [U128.max_eq,wide64];omega))
  rw [wide64,dv,bv,wv,cv,Nat.mul_comm _ 8000000000] at ev
  change endTime.val = timer rate.val reduce.val bytes.val (sharing k.val heads.val j.val) at ev
  have check : endTime > UScalar.cast .U128 core.num.U64.MAX ↔ ¬endTime.val < 2^64 := by
    change (UScalar.cast .U128 core.num.U64.MAX).val < endTime.val ↔ _
    rw [wide64,show core.num.U64.MAX.val = 2^64-1 from rfl]
    omega
  unfold nvls.timer
  simp only [bind_ok,lift,hx,hz,hg,hq,hc,hw,hb,hd,he,check,← ev]
  by_cases fits : endTime.val < 2^64
  · exact ⟨some (UScalar.cast .U64 endTime),by simp only [fits,not_true_eq_false,↓reduceIte],by simp only [fits,ite_true,
      Option.map_some,narrow endTime fits]⟩
  · exact ⟨none,by rw [ite_eq_left fits],by rw [ite_eq_right fits]; rfl⟩

end NvlsProof
