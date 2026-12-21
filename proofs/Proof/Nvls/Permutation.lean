import Proof.Nvls.Layout

/-!
# What can be reconstructed without the declaration

In a schedule with at least one full round, all heads are visible and
the first stripe has the declared width. With only a partial round the
inactive suffix of the head list and the nominal chunk width are lost.
Trimming those heads and using the first realized width reconstructs
the same stripes, sender sharing, entries, and per-stripe timers.
-/

namespace NvlsSpec

variable {p : Profile} {t m b j k : Nat}

private theorem round_mono {x y : Nat} (h : x ≤ y) :
    ceilDiv x 16384 ≤ ceilDiv y 16384 := by
  apply Nat.div_le_div_right
  omega

/-- The smallest aligned width allowing all nonempty slots is unchanged
when the unused high slots are dropped. -/
theorem trim_tail (ht : 0 < t) (hm : 0 < m) (hk : k = ceilDiv t (tail t m)) :
    tail t k = tail t m := by
  have ne := tail_pos ht hm
  have pos : 0 < k := hk.symm ▸ ceilDiv_pos ht ne
  have len : k ≤ m := hk.symm ▸ partial_bound t hm
  have need : ceilDiv t m ≤ ceilDiv t k := by
    rw [ceilDiv_le hm]
    exact Nat.le_trans (ceilDiv_cover t pos) (Nat.mul_le_mul_left _ len)
  have fits : ceilDiv t k ≤ tail t m := by
    rw [ceilDiv_le pos,Nat.mul_comm,hk]
    exact ceilDiv_cover _ ne
  have aligned : ceilDiv (ceilDiv t k) 16384 = ceilDiv (ceilDiv t m) 16384 := by
    refine Nat.le_antisymm ((ceilDiv_le (by decide : 0 < 16384)).mpr ?_) (round_mono need)
    exact Nat.le_trans fits (Nat.min_le_right _ _)
  rw [tail,aligned]
  rfl

theorem partial_reconstruction (ht : 0 < t) (hm : 0 < m)
    (hw : b = tail t m) (hk : k = ceilDiv t b) :
    count t k b = k ∧ ∀ j < k, stripe t k b j = (j*b,min b (t-j*b)) := by
  have pos : 0 < b := hw.symm ▸ tail_pos ht hm
  have fits : t ≤ k * b := hk.symm ▸ ceilDiv_cover t pos
  rcases Nat.eq_or_lt_of_le fits with exactFit | short
  · have slots : full t k b = k := by
      rw [full,← exactFit,Nat.div_self ht,Nat.one_mul]
    constructor
    · have zero : ceilDiv 0 (tail 0 k) = 0 := Nat.eq_zero_of_le_zero (ceilDiv_bound 0 _)
      simp only [count,slots,← exactFit,Nat.sub_self,zero,Nat.add_zero]
    · intro j hj
      have cap := Nat.mul_le_mul_right b hj
      rw [Nat.succ_mul] at cap
      simp only [stripe,slots,hj,ite_true,Nat.min_eq_left (show b ≤ t - j*b by omega)]
  · have slots : full t k b = 0 := by rw [full,Nat.div_eq_of_lt short,Nat.zero_mul]
    have fixed : tail t k = b := (trim_tail ht hm (hk.trans (congrArg _ hw))).trans hw.symm
    constructor
    · simp only [count,slots,Nat.zero_mul,Nat.sub_zero,fixed,Nat.zero_add]
      exact hk.symm
    · intro j _
      simp only [stripe,slots,Nat.not_lt_zero,↓reduceIte,Nat.zero_mul,Nat.sub_zero,
        fixed,Nat.zero_add]

def Profile.canonical (p : Profile) : Profile :=
  {p with heads := p.heads.take p.stripes, chunk := (p.range 0).2}

theorem active_heads (p : Profile) :
    p.canonical.heads.length = min p.stripes p.heads.length := List.length_take

private theorem full_visible
    (someFull : 0 < full p.total p.heads.length p.chunk) :
    p.canonical = p := by
  have len : p.heads.length ≤ full p.total p.heads.length p.chunk := by
    unfold full at someFull ⊢
    have nonzero := (Nat.pos_of_mul_pos_right someFull)
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ nonzero
  have all : p.heads.length ≤ p.stripes := by
    simp only [Profile.stripes,count]
    omega
  have first : (p.range 0).2 = p.chunk := by
    simp only [Profile.range,stripe,someFull,↓reduceIte]
  simp only [Profile.canonical,first,List.take_of_length_le all]

private theorem partial_visible (h : p.valid = true)
    (noFull : full p.total p.heads.length p.chunk = 0) :
    p.canonical.heads.length = p.stripes ∧ p.canonical.chunk = tail p.total p.heads.length ∧
      p.stripes = ceilDiv p.total p.canonical.chunk := by
  have slots : p.stripes = ceilDiv p.total (tail p.total p.heads.length) := by
    simp only [Profile.stripes,count,noFull,Nat.zero_mul,Nat.sub_zero,Nat.zero_add]
  have active : p.stripes ≤ p.heads.length :=
    Nat.le_trans (Nat.le_of_eq slots) (partial_bound _ (heads_pos h))
  have first : p.canonical.chunk = tail p.total p.heads.length := by
    simp only [Profile.canonical,Profile.range,stripe,noFull,Nat.not_lt_zero,↓reduceIte,
      Nat.zero_mul,Nat.sub_zero,Nat.zero_add]
    exact Nat.min_eq_left (Nat.min_le_left _ _)
  exact ⟨(active_heads p).trans (Nat.min_eq_left active),first,by rw [first,slots]⟩

theorem canonical_stripes (h : p.valid = true) :
    p.canonical.stripes = p.stripes := by
  by_cases pos : 0 < full p.total p.heads.length p.chunk
  · rw [full_visible pos]
  obtain ⟨len,width,slots⟩ := partial_visible h (Nat.eq_zero_of_not_pos pos)
  rw [Profile.stripes,len]
  exact (partial_reconstruction (total_pos h) (heads_pos h) width slots).1

theorem canonical_range (h : p.valid = true) (hj : j < p.stripes) :
    p.canonical.range j = p.range j := by
  by_cases pos : 0 < full p.total p.heads.length p.chunk
  · rw [full_visible pos]
  have none := Nat.eq_zero_of_not_pos pos
  obtain ⟨len,width,slots⟩ := partial_visible h none
  rw [Profile.range,len]
  change stripe p.total _ _ j = _
  rw [(partial_reconstruction (total_pos h) (heads_pos h) width slots).2 j hj]
  simp only [Profile.range,stripe,none,Nat.not_lt_zero,↓reduceIte,Nat.zero_mul,Nat.sub_zero,
    Nat.zero_add,width]

theorem canonical_valid (h : p.valid = true) : p.canonical.valid = true := by
  obtain ⟨fit,unique,bounded⟩ := (valid_iff p).mp h
  obtain ⟨n,nb,t,tb,m,mb,_,_,d,db,cap⟩ := (fits_iff _ _ _ _ _).mp fit
  have first := range_pos h (stripes_pos h)
  have last := range_end h (stripes_pos h)
  have len := active_heads p
  have pos := stripes_pos h
  rw [valid_iff,fits_iff]
  change _ ∧ (p.heads.take p.stripes).Nodup ∧ ∀ x ∈ p.heads.take p.stripes, x < p.ranks
  refine ⟨⟨n,nb,t,tb,by omega,?_,first,?_,d,db,?_⟩,List.Pairwise.take unique,
    fun x hx => bounded x (List.mem_of_mem_take hx)⟩
  · change _ ≤ p.ranks
    omega
  · change (p.range 0).2 < 2^64
    omega
  · change p.canonical.stripes * (2*p.ranks-1) < 2^32
    rw [canonical_stripes h]
    exact cap

theorem canonical_head (hj : j < p.stripes) :
    p.canonical.head j = p.head j := by
  by_cases all : p.heads.length ≤ p.stripes
  · simp only [Profile.head,Profile.canonical,List.take_of_length_le all]
  have lt : j < p.heads.length := by omega
  have shorter : j < p.canonical.heads.length := by rw [active_heads]; omega
  rw [Profile.head,Profile.head,Nat.mod_eq_of_lt shorter,Nat.mod_eq_of_lt lt]
  simp [Profile.canonical,List.getD_eq_getElem?_getD,hj]

theorem canonical_share (h : p.valid = true) (hj : j < p.stripes) :
    sharing p.canonical.stripes p.canonical.heads.length j =
      sharing p.stripes p.heads.length j := by
  rw [canonical_stripes h,active_heads]
  rcases Nat.le_total p.heads.length p.stripes with le | le
  · rw [Nat.min_eq_right le]
  · rw [Nat.min_eq_left le]
    have lt := Nat.lt_of_lt_of_le hj le
    rw [sharing,sharing,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt lt,
      Nat.div_eq_of_lt (show p.stripes-1-j < p.stripes by omega),
      Nat.div_eq_of_lt (show p.stripes-1-j < p.heads.length by omega)]

theorem canonical_duration (h : p.valid = true) (hj : j < p.stripes) (a : Rail) :
    p.canonical.duration a j = p.duration a j := by
  rw [Profile.duration,canonical_share h hj,canonical_range h hj]
  rfl

theorem canonical_actions (h : p.valid = true) : p.canonical.actions = p.actions := by
  have up : ∀ j ∈ List.range p.stripes, p.canonical.up j = p.up j := by
    intro j hj
    have same : p.canonical.gather j = p.gather j := by
      funext r
      rw [Profile.gather,Profile.gather,canonical_head (List.mem_range.mp hj)]
    rw [Profile.up,Profile.up,same]
    rfl
  have down : ∀ j ∈ List.range p.stripes, p.canonical.returns j = p.returns j := by
    intro j hj
    rw [Profile.returns,Profile.returns,canonical_head (List.mem_range.mp hj)]
    rfl
  change (List.range p.canonical.stripes).flatMap p.canonical.up ++
    (List.range p.canonical.stripes).flatMap p.canonical.returns =
    (List.range p.stripes).flatMap p.up ++ (List.range p.stripes).flatMap p.returns
  rw [canonical_stripes h,List.flatMap_def,List.flatMap_def,List.flatMap_def,List.flatMap_def,
    List.map_congr_left up,List.map_congr_left down]

end NvlsSpec
