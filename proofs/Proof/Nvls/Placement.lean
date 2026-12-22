import Proof.Nvls.Exits
import Proof.Nvls.Scan

/-! The one-time placement loop. The two Charon crates each expose the
same public Slot type. Copy its four fields without decoding or adjusting
any value at the crate boundary. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols NvlsSpec CollectiveProof

variable {p : Profile} {a : Rail} {total chunk rate reduce : U64} {width k h : U32}
    {heads : Slice U32} {plan : Table}

abbrev Raw := RustNvls.nvls.Slot

def translateSlot (s : Raw) : Slot :=
  { channel := s.channel, head := s.head, chunk := s.chunk, duration := s.duration }

private theorem at_unique {i : Nat} {u v : Slot} (hu : At p a i u) (hv : At p a i v) :
    u = v := by
  have hc := UScalar.eq_of_val_eq (hu.channel.trans hv.channel.symm)
  have hh := UScalar.eq_of_val_eq (hu.head.trans hv.head.symm)
  have eq := Prod.mk.inj (hu.part.trans hv.part.symm)
  have hp := Prod.ext (UScalar.eq_of_val_eq eq.1) (UScalar.eq_of_val_eq eq.2)
  have hd := UScalar.eq_of_val_eq (hu.duration.trans hv.duration.symm)
  cases u; cases v; simp_all

structure Rows (p : Profile) (a : Rail) (l : List Raw) (j : Nat) : Prop where
  len : l.length = j
  row : ∀ i (hi : i < l.length), At p a i (translateSlot l[i])

private theorem append_row {i : Nat} {l : List Raw} {x : Raw}
    (rows : Rows p a l i) (next : At p a i (translateSlot x)) :
    Rows p a (l ++ [x]) (i+1) := by
  refine ⟨by simp [rows.len],?_⟩
  intro j hj
  by_cases lt : j < l.length
  · rw [List.getElem_append_left lt]
    exact rows.row _ _
  · simp only [List.length_append, List.length_singleton] at hj
    have eq : j = l.length := by omega
    subst j
    simpa [rows.len] using next

def ResultRows (p : Profile) (a : Rail) : Option (alloc.vec.Vec Raw) → Prop
  | some v => Rows p a v.val p.stripes
  | none => ∃ i < p.stripes, 2^64 ≤ p.duration a i

private theorem head_read (vals : heads.val.map (·.val) = p.heads) (i : U32)
    (hi : i.val < p.heads.length) :
    ∃ rank, Slice.index_usize heads (UScalar.cast .Usize i) = ok rank ∧
      rank.val = p.heads.getD i.val 0 := by
  have lt : i.val < heads.val.length := by rw [← vals, List.length_map] at hi; exact hi
  obtain ⟨r,call,eq⟩ := success (Slice.index_usize_spec heads (UScalar.cast .Usize i)
    (by rw [U32.cast_Usize_val_eq];exact lt))
  refine ⟨r,call,?_⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  simp only [eq,U32.cast_Usize_val_eq,← vals,List.getElem_map]

private theorem fill (valid : p.valid = true) (vals : heads.val.map (·.val) = p.heads)
    (ht : total.val = p.total) (hc : chunk.val = p.chunk) (hd : reduce.val = p.reduceNs)
    (hw : width.val = a.width) (hr : rate.val = a.rate) (positive : 0 < a.rate)
    (hk : k.val = p.stripes) (hh : h.val = p.heads.length)
    (bound : ∀ i < p.stripes, a.width + i < 2^32)
    (out : alloc.vec.Vec Raw) (j : U32) (le : j.val ≤ p.stripes) (rows : Rows p a out.val j.val) :
    ∃ result, RustNvls.nvls.slots_loop total heads chunk reduce width rate k h out j = ok result ∧
      ResultRows p a result := by
  rw [RustNvls.nvls.slots_loop.eq_def]
  by_cases lt : j < k
  · rw [ite_eq_left lt]
    have hi : j.val < p.stripes := hk ▸ (show j.val < k.val from lt)
    have hm : 0 < h.val := hh.symm ▸ heads_pos valid
    obtain ⟨off,bytes,part,pair⟩ := NvlsProof.stripe_refines total h chunk j hm
      (by rw [hc]; exact chunk_pos valid) (by rw [ht,hh,hc]; exact hi)
    rw [ht,hh,hc] at pair
    change (off.val,bytes.val) = p.range j.val at pair
    have size : bytes.val = (p.range j.val).2 := congrArg Prod.snd pair
    obtain ⟨time,cost,value⟩ := NvlsProof.timer_refines rate reduce bytes k h j
      (by rw [hr]; exact positive) (by rw [hk]; exact stripes_bound valid) hm lt
    rw [hr,hd,size,hk,hh] at value
    change time.map (·.val) = if p.duration a j.val < 2^64 then some (p.duration a j.val)
      else none at value
    simp only [part,bind_ok,uncurry_apply_pair,cost]
    cases time with
    | none =>
      refine ⟨none,rfl,j.val,hi,?_⟩
      split at value
      · contradiction
      · omega
    | some dur =>
      have durEq : dur.val = p.duration a j.val := by
        split at value
        · exact Option.some.inj value
        · contradiction
      simp only [lift,bind_ok]
      have hcbound : width.val + j.val < 2^32 := hw.symm ▸ bound _ hi
      have callWithBounds := NvlsProof.channel_refines width j hcbound
      rcases callWithBounds with ⟨c,call,cv⟩
      obtain ⟨idx,modulo,iv⟩ := success (U32.rem_spec j (y := h) (by omega))
      rw [hh] at iv
      obtain ⟨r,read,rv⟩ := head_read vals idx (by rw [iv]; exact Nat.mod_lt _ (heads_pos valid))
      rw [iv] at rv
      let row : Raw := { channel := c, head := r, chunk := (off,bytes), duration := dur }
      have atRow : At p a j.val (translateSlot row) :=
        ⟨by rw [hw] at cv; exact cv,rv,pair,durEq⟩
      have room : out.val.length < Usize.max := by
        rw [rows.len]
        have := stripes_bound valid
        scalar_tac
      obtain ⟨out',push,eq⟩ := success (alloc.vec.Vec.push_spec out row room)
      obtain ⟨j',inc,jv⟩ := next_word hi (by have := stripes_bound valid;omega)
      have rows' : Rows p a out'.val j'.val := by rw [eq,jv]; exact append_row rows atRow
      obtain ⟨res,run,post⟩ := fill valid vals ht hc hd hw hr positive hk hh bound out' j'
        (by omega) rows'
      refine ⟨res,?_,post⟩
      unfold row at push
      simp only [call,modulo,read,bind_ok,push,inc,run]
  · rw [ite_eq_right lt]
    have done : j.val = p.stripes := by scalar_tac
    rw [done] at rows
    exact ⟨some out,rfl,rows⟩
termination_by p.stripes - j.val
decreasing_by omega

theorem slots_result (valid : p.valid = true) (vals : heads.val.map (·.val) = p.heads)
    (ht : total.val = p.total) (hc : chunk.val = p.chunk) (hd : reduce.val = p.reduceNs)
    (hw : width.val = a.width) (hr : rate.val = a.rate) (positive : 0 < a.rate)
    (hk : k.val = p.stripes) (bound : ∀ i < p.stripes, a.width + i < 2^32) :
    ∃ result, RustNvls.nvls.slots total heads chunk reduce width rate k = ok result ∧
      ResultRows p a result := by
  have len : (Slice.len heads).val = p.heads.length := by simp [Slice.len,← vals]
  have fits : p.heads.length < 2^32 := lt_of_le_of_lt (limits valid).2.2.2.2.2.1 (rank_bound valid)
  have hh : (UScalar.cast .U32 (Slice.len heads)).val = p.heads.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), len]
  simp only [RustNvls.nvls.slots,lift,bind_ok]
  exact fill valid vals ht hc hd hw hr positive hk hh bound _ 0#u32 (by simp)
    ⟨rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem slots_refines (valid : p.valid = true) (placed : Placed p a plan)
    (ht : total.val = p.total) (hw : width.val = a.width) (hr : rate.val = a.rate)
    (ratePos : 0 < a.rate) :
    ∃ out, RustNvls.nvls.slots total (alloc.vec.Vec.deref plan.heads) plan.chunk plan.reduce
      width rate plan.stripes = ok (some out) ∧ out.val.map translateSlot = plan.slots.val := by
  have bound : ∀ i < p.stripes, a.width + i < 2^32 := by
    intro i hi
    rw [← (placed.slots i (by rwa [placed.count])).channel]
    scalar_tac
  obtain ⟨result,run,res⟩ := slots_result valid (heads := alloc.vec.Vec.deref plan.heads)
    (by simpa using placed.heads) ht placed.chunk placed.reduce hw hr ratePos placed.stripes bound
  cases result with
  | none =>
    obtain ⟨i,hi,fail⟩ := res
    rw [← (placed.slots i (by rwa [placed.count])).duration] at fail
    scalar_tac
  | some v =>
    change Rows p a v.val p.stripes at res
    refine ⟨v,run,?_⟩
    apply List.ext_getElem (by simp [res.len,placed.count])
    intro i hi hi'
    rw [List.getElem_map]
    exact at_unique (res.row _ _) (placed.slots _ _)

end NvlsCompiler
