import Proof.Collective.Ring
import Proof.Hierarchy.Volume

/-! A ring names the block by its destination. The ordinary forwarding
recursion therefore starts one position back during reduce-scatter.
Starting at the sender instead would rotate all reduced slices by one. -/

namespace HierarchySpec

variable {n d j i r : Nat} {p : Profile} {e : Edge}

def back (n d r : Nat) := (r + n - d) % n

theorem back_lt (hn : 0 < n) (d r : Nat) : back n d r < n := Nat.mod_lt _ hn

theorem back_zero (hr : r < n) : back n 0 r = r := by
  simp [back,Nat.mod_eq_of_lt hr]

theorem back_full (hr : r < n) : back n n r = r := by
  simp [back,Nat.mod_eq_of_lt hr]

theorem back_add (hr : r < n) (hd : d ≤ n) : (back n d r + d) % n = r := by
  rw [back, Nat.mod_add_mod, Nat.sub_add_cancel (by omega),
    Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem back_iff (hr : r < n) (hi : i < n) (hd : d ≤ n) :
    (i+d)%n = r ↔ back n d r = i := by
  constructor
  · intro eq
    rw [back,← eq,Nat.add_sub_assoc hd,Nat.mod_add_mod,
      Nat.add_assoc,Nat.add_sub_of_le hd,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  · intro eq
    rw [← eq,back_add hr hd]

/-- Within one revolution, the offset and origin determine each other. -/
theorem back_inverse (hr : r < n) (hd : d < n) :
    back n (back n d r) r = d := by
  rw [← back_iff hr hd (Nat.le_of_lt (back_lt (by omega) d r)),Nat.add_comm]
  exact back_add hr (Nat.le_of_lt hd)

theorem back_unique (hr : r < n) (hi : i < n) (hj : j < n)
    (eq : back n i r = back n j r) : i = j := by
  have same := congrArg (fun x => back n x r) eq
  exact (back_inverse hr hi).symm.trans (same.trans (back_inverse hr hj))

theorem back_perm (hr : r < n) :
    ((List.range n).map (fun j => back n j r)).Perm (List.range n) := by
  have pos : 0 < n := by omega
  have nd : ((List.range n).map (fun j => back n j r)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj lt eq
    exact Nat.ne_of_lt lt (back_unique hr (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr ?_
  intro i
  simp only [List.mem_map,List.mem_range]
  exact ⟨fun ⟨j,_,eq⟩ => eq ▸ back_lt pos j r,
    fun hi => ⟨back n i r,back_lt pos _ _,back_inverse hr hi⟩⟩

private theorem pos (hr : r < n) : CollectiveSpec.posOf (List.range n) r = r := by
  have eq := (List.nodup_range (n := n)).idxOf_getElem r (by simpa using hr)
  rw [List.getElem_range] at eq
  exact eq

theorem back_eq (hr : r < n) (hd : d ≤ n) :
    CollectiveProof.back (List.range n) n d r = back n d r := by
  obtain ⟨lt,eq⟩ := CollectiveProof.posOf_iterate
    (show CollectiveSpec.orders n (List.range n) from .refl _) hr d hd
  rwa [pos lt,pos hr] at eq

theorem back_succ (hr : r < n) (hd : d < n) :
    back n (d+1) r = back n d (back n 1 r) := by
  have hl : 1 ≤ n := by omega
  rw [← back_eq hr hd, ← back_eq (back_lt (by omega) 1 r) (Nat.le_of_lt hd),
    ← back_eq hr hl,CollectiveProof.back_succ']
  rfl

theorem covered_iff (hi : i < n) (hr : r < n) (hd : d < n) :
    covered n d r i ↔ back n i r ≤ d := by
  constructor
  · rintro ⟨j,hj,eq⟩
    have same := (back_iff hr (show j < n by omega) (Nat.le_of_lt hi)).mp
      (by rwa [Nat.add_comm])
    exact same.symm ▸ hj
  · intro bound
    exact ⟨_,bound,by rw [Nat.add_comm,back_add hr (Nat.le_of_lt hi)]⟩

theorem covered_full (hi : i < n) (hr : r < n) : covered n (n-1) r i := by
  have pos : 0 < n := by omega
  exact (covered_iff hi hr (by omega)).mpr (Nat.le_sub_one_of_lt (back_lt pos i r))

theorem covered_succ (hi : i < n) (hr : r < n) (hd : d+1 < n) :
    covered n (d+1) r i ↔ i = r ∨ covered n d (back n 1 r) i := by
  have pos : 0 < n := by omega
  constructor
  · rintro ⟨j,hj,eq⟩
    cases j with
    | zero => exact .inl (by simpa [Nat.mod_eq_of_lt hi] using eq)
    | succ j =>
      rw [back_iff hr hi (by omega),back_succ hr (by omega),
        ← back_iff (back_lt pos 1 r) hi (by omega)] at eq
      exact .inr ⟨j,by omega,eq⟩
  · rintro (rfl | ⟨j,hj,eq⟩)
    · exact ⟨0,Nat.zero_le _,Nat.mod_eq_of_lt hi⟩
    · refine ⟨j+1,by omega,?_⟩
      rw [back_iff hr hi (by omega),back_succ hr (by omega),
        ← back_iff (back_lt pos 1 r) hi (by omega)]
      exact eq

theorem covered_zero (hi : i < n) : covered n 0 r i ↔ i = r := by
  simp [covered,Nat.mod_eq_of_lt hi]

theorem covered_new (hi : i < n) (hr : r < n) (hd : d+1 < n) :
    covered n (d+1) r i ↔ covered n d r i ∨ i = back n (d+1) r := by
  constructor
  · rintro ⟨j,le,eq⟩
    by_cases lt : j ≤ d
    · exact .inl ⟨j,lt,eq⟩
    · rw [show j = d+1 by omega,back_iff hr hi (by omega)] at eq
      exact .inr eq.symm
  · rintro (⟨j,hj,eq⟩ | rfl)
    · exact ⟨j,by omega,eq⟩
    · exact ⟨_,Nat.le_refl _,back_add hr (by omega)⟩

theorem fresh_local (hr : r < n) (hd : d+1 < n) : ¬ covered n d (back n 1 r) r := by
  rintro ⟨j,hj,eq⟩
  have lt : 0 < n := by omega
  rw [back_iff (back_lt lt 1 r) hr (by omega),← back_succ hr (by omega)] at eq
  have := back_unique hr (show j+1 < n by omega) (show 0 < n by omega)
    (eq.trans (back_zero hr).symm)
  omega

theorem fresh_gather (hr : r < n) (hd : d+1 < n) :
    ¬ covered n d r (back n (d+1) r) := by
  have pos : 0 < n := by omega
  rw [covered_iff (back_lt pos _ _) hr (by omega),back_inverse hr hd]
  omega

theorem owner_eq (he : e ∈ edges p) :
    e.owner p = back (e.width p) (e.index p - e.gather.toNat) (e.coord p) := by
  obtain ⟨lo,hi⟩ := index_bounds he
  unfold Edge.owner back
  cases e.gather <;> simp [Bool.toNat]
  rw [show e.coord p + e.width p + 1 - e.index p =
    e.coord p + e.width p - (e.index p - 1) by omega]

theorem incoming_owner (h : p.fits = true) (he : e ∈ edges p) :
    (e.incoming p).owner p =
      back (e.width p) (e.index p - e.gather.toNat + 1) (e.coord p) := by
  have hi := (index_bounds he).2
  rw [owner_eq (incoming_mem h he),incoming_coord h he,
    back_succ (coord_lt h he) (show e.index p - e.gather.toNat < e.width p by omega)]
  rfl

/-- The unmodified ring relay applies after choosing the destination
labelling for the very first block. -/
theorem owner_carried (h : p.fits = true) (he : e ∈ edges p) :
    let ring := List.range (e.width p)
    let start := if e.gather then id else CollectiveSpec.prev ring (e.width p)
    e.owner p = CollectiveSpec.carried ring (e.width p) start (e.coord p) (e.index p) := by
  obtain ⟨lo,hi⟩ := index_bounds he
  have co := coord_lt h he
  dsimp only
  rw [CollectiveProof.carried_iterate _ _ _ lo,owner_eq he]
  cases g : e.gather
  · simp only [Bool.toNat_false,Nat.sub_zero,Bool.false_eq_true,↓reduceIte]
    rw [← back_eq co (Nat.le_of_lt hi)]
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel lo]
    rfl
  · exact (back_eq co (show e.index p - 1 ≤ e.width p by omega)).symm

end HierarchySpec
