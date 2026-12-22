import Proof.Nvls.Spec

/-! Arithmetic of the one-channel NVLS schedule. A full round has one
chunk per head. A partial round occupies a prefix of those heads and
uses an aligned stride, possibly wider than the earlier chunks. -/

namespace NvlsSpec

variable {p : Profile} {a : Rail} {hosts : List Nat} {n t b i j r k m w : Nat}

theorem fits_iff (n total heads chunk reduceNs : Nat) :
    fits n total heads chunk reduceNs = true ↔
      2 ≤ n ∧ n < 2^32 ∧ 0 < total ∧ total < 2^64 ∧
      0 < heads ∧ heads ≤ n ∧ 0 < chunk ∧ chunk < 2^64 ∧
      0 < reduceNs ∧ reduceNs < 2^64 ∧ count total heads chunk * (2*n - 1) < 2^32 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem valid_iff (p : Profile) :
    p.valid = true ↔ fits p.ranks p.total p.heads.length p.chunk p.reduceNs = true ∧
      p.heads.Nodup ∧ ∀ r ∈ p.heads, r < p.ranks := by
  simp only [Profile.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

theorem limits (h : p.valid = true) :
    2 ≤ p.ranks ∧ p.ranks < 2^32 ∧ 0 < p.total ∧ p.total < 2^64 ∧
    0 < p.heads.length ∧ p.heads.length ≤ p.ranks ∧ 0 < p.chunk ∧ p.chunk < 2^64 ∧
    0 < p.reduceNs ∧ p.reduceNs < 2^64 ∧ p.stripes * (2*p.ranks - 1) < 2^32 :=
  (fits_iff _ _ _ _ _).mp ((valid_iff p).mp h).1

theorem ranks_two (h : p.valid = true) : 2 ≤ p.ranks := (limits h).1
theorem rank_bound (h : p.valid = true) : p.ranks < 2^32 := (limits h).2.1
theorem total_pos (h : p.valid = true) : 0 < p.total := (limits h).2.2.1
theorem total_bound (h : p.valid = true) : p.total < 2^64 := (limits h).2.2.2.1
theorem heads_pos (h : p.valid = true) : 0 < p.heads.length := (limits h).2.2.2.2.1
theorem chunk_pos (h : p.valid = true) : 0 < p.chunk := (limits h).2.2.2.2.2.2.1

theorem stripes_bound (h : p.valid = true) : p.stripes < 2^31 := by
  have := ranks_two h
  have high := Nat.mul_le_mul_left p.stripes (show 2 ≤ 2*p.ranks - 1 by omega)
  have size := (limits h).2.2.2.2.2.2.2.2.2.2
  omega

theorem admitted_iff (p : Profile) (a : Rail) (hosts : List Nat) :
    p.admitted a hosts = true ↔
    p.valid = true ∧ hosts.length = p.ranks ∧ hosts.Nodup ∧
    (∀ g ∈ hosts, g < a.gpus) ∧ placed hosts a.width = true ∧ a.gpus % a.width = 0 ∧
    a.gpus < 2^32 ∧ a.width + p.stripes ≤ 2^32 ∧
    0 < a.rate ∧ a.rate < 2^64 ∧ 0 < a.mtu ∧ a.mtu < 2^64 ∧ a.prop < 2^64 ∧
    ∀ j < p.stripes, 0 < (p.range j).2 ∧ 1 < a.service (p.range j).2 ∧
      a.service (p.range j).2 < 2^64 ∧ p.duration a j < 2^64 ∧
      (p.ranks - 1) * (p.range j).2 < 2^64 := by
  simp only [Profile.admitted, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem placed_iff (hosts : List Nat) (width : Nat) :
    placed hosts width = true ↔
      0 < width ∧ ∀ g ∈ hosts, g / width = hosts.headD 0 / width := by
  simp only [placed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem same_server (h : p.admitted a hosts = true)
    (hi : i < p.ranks) (hj : j < p.ranks) (hne : i ≠ j) :
    hosts.getD i 0 ≠ hosts.getD j 0 ∧ hosts.getD i 0 < a.gpus ∧
    hosts.getD j 0 < a.gpus ∧ hosts.getD i 0 / a.width = hosts.getD j 0 / a.width := by
  obtain ⟨_,len,nd,all,locality,_⟩ := (admitted_iff _ _ _).mp h
  have same := ((placed_iff _ _).mp locality).2
  have im : i < hosts.length := len.symm ▸ hi
  have jm : j < hosts.length := len.symm ▸ hj
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem im,
    List.getElem?_eq_getElem jm,Option.getD_some]
  refine ⟨?_,all _ (List.getElem_mem im),all _ (List.getElem_mem jm),
    (same _ (List.getElem_mem im)).trans (same _ (List.getElem_mem jm)).symm⟩
  intro eq
  apply hne
  have sameIndex := congrArg (fun x => hosts.idxOf x) eq
  simpa only [nd.idxOf_getElem] using sameIndex

/-! ## Integer ceilings and stripe count -/

theorem ceilDiv_le (hw : 0 < w) : ceilDiv t w ≤ i ↔ t ≤ i*w := by
  rw [ceilDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, Nat.succ_mul]
  omega

theorem lt_ceilDiv (hw : 0 < w) : i < ceilDiv t w ↔ i*w < t := by
  rw [← Nat.not_le, ceilDiv_le hw, Nat.not_le]

theorem ceilDiv_pos (ht : 0 < t) (hw : 0 < w) : 0 < ceilDiv t w :=
  (lt_ceilDiv hw).mpr (by simpa using ht)

theorem ceilDiv_cover (t : Nat) (hw : 0 < w) : t ≤ ceilDiv t w * w :=
  (ceilDiv_le hw).mp (Nat.le_refl _)

theorem ceilDiv_bound (t w : Nat) : ceilDiv t w ≤ t := by
  by_cases hw : 0 < w
  · exact (ceilDiv_le hw).mpr (Nat.le_mul_of_pos_right _ hw)
  · simp [ceilDiv, Nat.eq_zero_of_not_pos hw]

theorem full_bound (t m b : Nat) : full t m b * b ≤ t := by
  rw [full, Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _

theorem rem_eq (t m b : Nat) : t - full t m b * b = t % (m*b) := by
  rw [full, Nat.mul_assoc, Nat.mod_eq_sub_div_mul]

theorem tail_pos (hr : 0 < r) (hm : 0 < m) : 0 < tail r m :=
  Nat.lt_min.mpr ⟨hr,Nat.mul_pos (ceilDiv_pos (ceilDiv_pos hr hm) (by decide)) (by decide)⟩

theorem tail_cover (r : Nat) (hm : 0 < m) : r ≤ tail r m * m := by
  unfold tail
  rcases Nat.le_total r (ceilDiv (ceilDiv r m) 16384 * 16384) with low | high
  · rw [Nat.min_eq_left low]
    exact Nat.le_mul_of_pos_right _ hm
  · rw [Nat.min_eq_right high]
    exact Nat.le_trans (ceilDiv_cover r hm)
      (Nat.mul_le_mul_right m (ceilDiv_cover _ (by decide : 0 < 16384)))

theorem partial_bound (r : Nat) (hm : 0 < m) : ceilDiv r (tail r m) ≤ m := by
  by_cases hr : 0 < r
  · rw [ceilDiv_le (tail_pos hr hm), Nat.mul_comm]
    exact tail_cover r hm
  · have := ceilDiv_bound r (tail r m)
    omega

theorem count_bound (t m : Nat) (hb : 0 < b) : count t m b ≤ t := by
  have high := full_bound t m b
  have low := Nat.le_mul_of_pos_right (full t m b) hb
  have rest := ceilDiv_bound (t - full t m b * b) (tail (t - full t m b * b) m)
  simp only [count]
  omega

theorem count_pos (ht : 0 < t) (hm : 0 < m) (b : Nat) : 0 < count t m b := by
  by_cases pos : 0 < full t m b
  · simp only [count]
    omega
  · have zero := Nat.eq_zero_of_not_pos pos
    simp only [count, zero, Nat.zero_mul, Nat.sub_zero, Nat.zero_add]
    exact ceilDiv_pos ht (tail_pos ht hm)

theorem stripes_pos (h : p.valid = true) : 0 < p.stripes :=
  count_pos (total_pos h) (heads_pos h) _


/-! ## Nonempty, contiguous intervals -/

theorem partial_iff (hm : 0 < m) :
    i < ceilDiv r (tail r m) ↔ i * tail r m < r := by
  by_cases hr : 0 < r
  · exact lt_ceilDiv (tail_pos hr hm)
  · have := ceilDiv_bound r (tail r m)
    omega

theorem stripe_pos (hm : 0 < m) (hb : 0 < b) (hj : j < count t m b) :
    0 < (stripe t m b j).2 := by
  simp only [stripe]
  split
  · exact hb
  · have high := full_bound t m b
    have lo : j - full t m b < ceilDiv (t - full t m b * b) (tail (t - full t m b * b) m) := by
      simp only [count] at hj
      omega
    have lt := (partial_iff hm).mp lo
    exact Nat.lt_min.mpr ⟨tail_pos (by omega) hm, by omega⟩

theorem stripe_end (hm : 0 < m) (hj : j < count t m b) :
    (stripe t m b j).1 + (stripe t m b j).2 ≤ t := by
  simp only [stripe]
  split
  · next low =>
      have high := Nat.le_trans (Nat.mul_le_mul_right b low) (full_bound t m b)
      rw [Nat.succ_mul] at high
      exact high
  · have lo : j - full t m b < ceilDiv (t - full t m b * b) (tail (t - full t m b * b) m) := by
      simp only [count] at hj
      omega
    have lt := (partial_iff hm).mp lo
    omega

theorem stripe_zero (t m b : Nat) : (stripe t m b 0).1 = 0 := by
  by_cases low : 0 < full t m b
  · simp [stripe,low]
  · simp [stripe,Nat.eq_zero_of_not_pos low]

theorem stripe_next (hm : 0 < m) (hj : j+1 < count t m b) :
    (stripe t m b j).1 + (stripe t m b j).2 = (stripe t m b (j+1)).1 := by
  by_cases lt : j < full t m b
  · by_cases lt' : j+1 < full t m b
    · simp only [stripe,lt,lt',ite_true,Nat.succ_mul]
    · have eq : j+1 = full t m b := by omega
      simp only [stripe,lt,ite_true,ite_eq_right lt']
      rw [eq,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      rw [← eq, Nat.succ_mul]
  · have lt' : ¬ j+1 < full t m b := by omega
    have lo : j+1 - full t m b < ceilDiv (t - full t m b * b) (tail (t - full t m b * b) m) := by
      simp only [count] at hj
      omega
    have lt'' := (partial_iff hm).mp lo
    have add : j+1 - full t m b = j - full t m b + 1 := by omega
    rw [add,Nat.succ_mul] at lt''
    simp only [stripe,ite_eq_right lt,ite_eq_right lt',add,Nat.succ_mul]
    omega

theorem stripe_last (hm : 0 < m) (hj : j+1 = count t m b) :
    (stripe t m b j).1 + (stripe t m b j).2 = t := by
  have high := stripe_end hm (show j < count t m b by omega)
  by_cases lt : j < full t m b
  · have eq : j+1 = full t m b := by simp only [count] at hj; omega
    have no : ¬ 0 < ceilDiv (t - full t m b * b) (tail (t - full t m b * b) m) := by
      simp only [count] at hj
      omega
    rw [partial_iff hm,Nat.zero_mul] at no
    simp only [stripe,lt,ite_true]
    rw [← eq, Nat.succ_mul] at no
    have bound := full_bound t m b
    rw [← eq,Nat.succ_mul] at bound
    omega
  · have lo : ¬ j+1 - full t m b < ceilDiv (t - full t m b * b) (tail (t - full t m b * b) m) := by
      simp only [count] at hj
      omega
    rw [partial_iff hm, show j+1-full t m b = j - full t m b + 1 by omega,Nat.succ_mul] at lo
    simp only [stripe,ite_eq_right lt] at high ⊢
    omega

theorem range_pos (h : p.valid = true) (hj : j < p.stripes) : 0 < (p.range j).2 :=
  stripe_pos (heads_pos h) (chunk_pos h) hj

theorem range_end (h : p.valid = true) (hj : j < p.stripes) :
    (p.range j).1 + (p.range j).2 ≤ p.total :=
  stripe_end (heads_pos h) hj

theorem range_next (h : p.valid = true) (hj : j+1 < p.stripes) :
    (p.range j).1 + (p.range j).2 = (p.range (j+1)).1 :=
  stripe_next (heads_pos h) hj

theorem range_last (h : p.valid = true) (hj : j+1 = p.stripes) :
    (p.range j).1 + (p.range j).2 = p.total :=
  stripe_last (heads_pos h) hj


/-! ## Heads, peers and the reserved timer ID -/

theorem head_lt (h : p.valid = true) (j : Nat) : p.head j < p.ranks := by
  have ht := Nat.mod_lt j (heads_pos h)
  simp only [Profile.head, List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
  exact ((valid_iff _).mp h).2.2 _ (List.getElem_mem ht)

theorem head_eq_iff (h : p.valid = true) :
    p.head i = p.head j ↔ i % p.heads.length = j % p.heads.length := by
  have hi := Nat.mod_lt i (heads_pos h)
  have hj := Nat.mod_lt j (heads_pos h)
  have nd := ((valid_iff _).mp h).2.1
  constructor
  · intro eq
    simp only [Profile.head,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.getD_some] at eq
    simpa only [nd.idxOf_getElem] using congrArg (fun x => p.heads.idxOf x) eq
  · intro eq
    rw [Profile.head,Profile.head,eq]

theorem mem_peers : r ∈ peers n m ↔ r < n ∧ r ≠ m := by
  simp [peers]

theorem peers_perm (hm : m < n) : (m :: peers n m).Perm (List.range n) := by
  rw [peers,← List.nodup_range.erase_eq_filter]
  exact (List.perm_cons_erase (List.mem_range.mpr hm)).symm

theorem peers_length (hm : m < n) : (peers n m).length = n-1 := by
  have len := (peers_perm hm).length_eq
  rw [List.length_cons,List.length_range] at len
  omega

theorem step_bounds (hm : m < n) (hr : r < n) (hne : r ≠ m) :
    0 < step m r ∧ step m r < n := by
  unfold step
  split <;> omega

theorem peer_bounds (m : Nat) (lo : 0 < i) (hi : i < n) :
    peer m i < n ∧ peer m i ≠ m := by
  unfold peer
  split <;> omega

theorem step_peer (m : Nat) (lo : 0 < i) : step m (peer m i) = i := by
  simp only [step,peer]
  split <;> split <;> omega

theorem peer_step (hne : r ≠ m) : peer m (step m r) = r := by
  simp only [peer,step]
  split <;> split <;> omega

theorem sharing_bounds (hj : j < k) (m : Nat) : 0 < sharing k m j ∧ sharing k m j ≤ k := by
  have := Nat.div_le_self (k-1-j%m) m
  exact ⟨Nat.add_pos_left (by decide) _, by unfold sharing; omega⟩

theorem timerId_bound (hg : i < 2^30) (hj : j < 2^32) :
    2^62 ≤ timerId i j ∧ timerId i j < 2^63 := by
  unfold timerId
  omega

theorem timerId_inj (hj : j < 2^32) (hk : k < 2^32) :
    timerId i j = timerId r k ↔ i = r ∧ j = k := by
  unfold timerId
  omega

end NvlsSpec
