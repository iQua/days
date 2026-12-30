import Proof.Nscc.Room
import Proof.Selective.SpecLaws

/-!
# Bytes of packets that wait, lost packets and acknowledged packets

This file is about the specification alone. A timeout lowers the window packet by packet, and an ACK gives bytes back packet by
packet. Both come to one step with the sum, and each sum is the difference of the bytes that wait before and after. The Rust uses
this: it never walks over the packets.
-/

namespace NsccProof

open NsccSpec SelectiveSpec SelectiveProof

theorem sum_split (f : Nat → Nat) (p : Nat → Bool) (l : List Nat) :
    ((l.filter fun x => !p x).map f).sum + ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [h] <;> omega

theorem filter_sorted {l : List Nat} (p : Nat → Bool) (sorted : isSortedNodup l = true) : isSortedNodup (l.filter p) = true := by
  rw [isSortedNodup_iff_pairwise] at sorted ⊢
  exact sorted.filter _

/-- The packets that a step takes off a list, and those that it leaves. -/
theorem sum_less (f : Nat → Nat) {before after : List Nat} (sb : isSortedNodup before = true) (sa : isSortedNodup after = true)
    (sub : ∀ x, mem x after = true → mem x before = true) :
    ((before.filter fun x => !mem x after).map f).sum + (after.map f).sum = (before.map f).sum := by
  have same : before.filter (fun x => mem x after) = after := by
    apply sortedNodup_ext (filter_sorted _ sb) sa
    intro x
    rw [Bool.eq_iff_iff, mem_iff_in, List.mem_filter, ← mem_iff_in]
    exact ⟨fun h => h.2, fun h => ⟨sub x h, h⟩⟩
  have := sum_split f (fun x => mem x after) before
  rwa [same] at this

/-- A record that a step keeps is the record from before. -/
theorem find_kept {β : Type} (keep : Nat → Bool) (ord : Nat) (l : List (Nat × β)) :
    (l.filter fun p => keep p.1).find? (fun p => decide (p.1 = ord)) =
      if keep ord = true then l.find? (fun p => decide (p.1 = ord)) else none := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases same : a.1 = ord
    · subst same
      cases h : keep a.1 with
      | true => simp [h]
      | false => rw [List.filter_cons, h]; simpa [h] using ih
    · cases h : keep a.1 with
      | true => simpa [h, same] using ih
      | false => simpa [h, same] using ih

/-- The size of each packet but the last is the MTU. -/
theorem size_full {mtu total ord : Nat} (pos : 0 < mtu) (before : ord + 1 < totalPackets mtu total) :
    sizeOfOrd mtu total ord = mtu := by
  have := packet_start' pos before
  unfold sizeOfOrd
  rw [Nat.add_mul, Nat.one_mul] at this
  omega
where
  packet_start' {mtu total ord : Nat} (hmtu : 0 < mtu) (hlt : ord < totalPackets mtu total) : ord * mtu < total := by
    unfold totalPackets at hlt
    have h1 : (ord + 1) * mtu ≤ total + mtu - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right mtu hlt) (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

theorem sum_full {mtu total : Nat} (pos : 0 < mtu) (l : List Nat) (below : ∀ x ∈ l, x + 1 < totalPackets mtu total) :
    (l.map (sizeOfOrd mtu total)).sum = l.length * mtu := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, size_full pos (below a (by simp)), ih fun x h => below x (by simp [h]), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **The bytes of packets that wait.** Only the last packet of a flow can be short. -/
theorem sum_sizes {mtu total : Nat} (pos : 0 < mtu) {l : List Nat} (sorted : isSortedNodup l = true)
    (below : ∀ x ∈ l, x < totalPackets mtu total) :
    (l.map (sizeOfOrd mtu total)).sum =
      if mem (totalPackets mtu total - 1) l = true
      then (l.length - 1) * mtu + sizeOfOrd mtu total (totalPackets mtu total - 1) else l.length * mtu := by
  split
  · rename_i last
    have inside := (mem_iff_in _ _).mp last
    have nodup : l.Nodup := ((isSortedNodup_iff_pairwise l).mp sorted).imp Nat.ne_of_lt
    rw [((List.perm_cons_erase inside).map _).sum_nat, List.map_cons, List.sum_cons, Nat.add_comm, sum_full pos,
      List.length_erase_of_mem inside]
    intro x h
    have h' := (List.Nodup.mem_erase_iff nodup).mp h
    have := below x h'.2
    omega
  · rename_i last
    refine sum_full pos l fun x h => ?_
    have := below x h
    have : x ≠ totalPackets mtu total - 1 := by rintro rfl; exact last ((mem_iff_in _ _).mpr h)
    omega

end NsccProof
