import Proof.Dispatch.Sizes
import Proof.Selective.Ring

/-! # The packet that a selective pair sends next

A selective pair sends a missing packet again if it knows of one, and else its first new packet (`next_ordinal`). Both lie
inside its data: the search for a missing packet stops at the first new one. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes

/-- A packet of the flow starts before its end. -/
theorem ordinal_starts {mtu total n : U64} (run : roce_selective.total_packets mtu total = ok n) {ord : Nat}
    (inside : ord < n.val) : ord * mtu.val < total.val := by
  unfold roce_selective.total_packets core.num.U64.div_ceil UScalar.div_ceil at run
  split at run
  · simp at run
  · rename_i some'
    rw [← same run] at inside
    simp only [UScalar.ofNatCore_val_eq] at inside
    by_contra past
    refine absurd ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero some')).mpr ?_) (Nat.not_le.mpr inside)
    rw [Nat.mul_comm]; exact Nat.not_lt.mp past

/-- The lowest bit of a word below `2 ^ n` stands below `n`. -/
private theorem lowest {x : U64} {k : U32} (run : roce_selective.ctz64 x = ok k) (some' : x.val ≠ 0) :
    k.val < 64 ∧ 2 ^ k.val ≤ x.val := by
  obtain ⟨k', run', most, _, bit, zero⟩ := SelectiveProof.ctz64_spec x
  obtain rfl := same (run.symm.trans run')
  have less : k.val < 64 := Nat.lt_of_le_of_ne most fun all => some' (zero.mp all)
  refine ⟨less, ?_⟩
  by_contra small
  have := bit less
  unfold SelectiveProof.bitAt at this
  rw [Nat.div_eq_of_lt (Nat.not_le.mp small)] at this
  simp at this

/-- **The search for a missing packet ends below its limit.** -/
private theorem search_ends (words : Slice U64) (limit count : U64) : ∀ cur,
    Holds (roce_selective.ring_find_first_set_loop words limit count cur) fun found => ∀ ord, found = some ord → ord.val < limit.val := by
  refine roce_selective.ring_find_first_set_loop.fixpoint_induct words limit count
    (fun loop => ∀ cur, Holds (loop cur) fun found => ∀ ord, found = some ord → ord.val < limit.val) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  intro loop ih cur
  dsimp only
  split
  · intro found run
    obtain ⟨i, _, run⟩ := bound run
    obtain ⟨bit, _, run⟩ := bound run
    obtain ⟨rem, left, run⟩ := bound run
    obtain ⟨i1, _, run⟩ := bound run
    obtain ⟨inWord, word, run⟩ := bound run
    obtain ⟨take, least, run⟩ := bound run
    obtain ⟨i2, _, run⟩ := bound run
    obtain ⟨i3, _, run⟩ := bound run
    obtain ⟨w, _, run⟩ := bound run
    obtain ⟨i4, _, run⟩ := bound run
    obtain ⟨shifted, _, run⟩ := bound run
    obtain ⟨masked, mask, run⟩ := bound run
    split at run
    · next some' =>
      obtain ⟨i5, first, run⟩ := bound run
      obtain ⟨i6, wide, run⟩ := bound run
      obtain ⟨i7, sum, run⟩ := bound run
      cases same run
      intro ord is
      cases is
      have some' : masked.val ≠ 0 := fun zero => by
        have : masked = 0#u64 := UScalar.eq_of_val_eq zero
        simp [this] at some'
      obtain ⟨less, big⟩ := lowest first some'
      obtain ⟨_, left⟩ := minus left
      obtain ⟨fits, narrow⟩ : take.val ≤ rem.val ∧ take.val ≤ 64 := by
        have := (minus word).2
        have sixty : (64#u64 : U64).val = 64 := rfl
        by_cases h : inWord < rem
        · rw [ite_eq_left h] at least; cases same least
          have : inWord.val < rem.val := h
          omega
        · rw [ite_eq_right h] at least; cases same least
          have : ¬inWord.val < rem.val := h
          omega
      have within : i5.val < take.val := by
        by_cases all : take = 64#u64
        · rw [ite_eq_left all] at mask; rw [all]; exact less
        · rw [ite_eq_right all] at mask
          have small : take.val < 64 := Nat.lt_of_le_of_ne narrow fun is => all (UScalar.eq_of_val_eq is)
          obtain ⟨j5, short, mask⟩ := bound mask
          obtain ⟨j6, power, mask⟩ := bound mask
          obtain ⟨j7, one, mask⟩ := bound mask
          obtain rfl := same mask
          obtain rfl := same short
          have value : (UScalar.cast .U32 take).val = take.val := by
            rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨p, shift, is, _⟩ := SelectiveProof.bit_mask_spec (UScalar.cast .U32 take) (by omega)
          rw [value] at is
          obtain rfl := same (shift.symm.trans power)
          have last : (shifted &&& j7).val ≤ j7.val := by
            rw [UScalar.val_and]; exact Nat.and_le_right
          have below : j7.val < 2 ^ take.val := by
            have := (minus one).2
            rw [is] at this
            have : (1#u64 : U64).val = 1 := rfl
            have := Nat.one_le_two_pow (n := take.val)
            omega
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt big (Nat.lt_of_le_of_lt last below))
      have whole : i6.val = i5.val := by
        cases same wide
        rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
      have sum : i7.val = cur.val + i6.val := by
        have value := UScalar.add_equiv cur i6
        rw [show cur + i6 = ok i7 from sum] at value
        simp only [Result.match.ok] at value
        exact value.2.1
      omega
    · obtain ⟨cur1, _, run⟩ := bound run
      exact ih _ found run
  · exact Holds.pure nofun

/-- **The next packet of a selective pair is a packet of its data.** `most` says that it has sent no packet past the end. -/
theorem ordinal_inside {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {total ord : U64}
    (count : roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total) (most : s.high_ord.val ≤ total.val)
    (run : roce_selective.next_ordinal r s = ok (some ord)) :
    ord.val < total.val ∧ (¬s.pending_repair_count > 0#u32 → ord = s.high_ord) := by
  have found {start} (run : roce_selective.ring_find_first_set s.pending_repairs start s.high_ord = ok (some ord)) :
      ord.val < s.high_ord.val := by
    unfold roce_selective.ring_find_first_set at run
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · cases same run
    split at run
    · cases same run
    obtain ⟨_, _, run⟩ := bound run
    exact search_ends _ _ _ _ _ run ord rfl
  unfold roce_selective.next_ordinal at run
  split at run
  · cases same run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  split at run
  · next repairs =>
    refine ⟨?_, fun no => absurd repairs no⟩
    obtain ⟨start, _, run⟩ := bound run
    obtain ⟨o, first, run⟩ := bound run
    cases o with
    | none => exact Nat.lt_of_lt_of_le (found run) most
    | some _ => cases same run; exact Nat.lt_of_lt_of_le (found first) most
  · obtain ⟨n, count', run⟩ := bound run
    cases same (count.symm.trans count')
    split at run
    · rename_i less; cases same run; exact ⟨less, fun _ => rfl⟩
    · cases same run

end DispatchProof.HostArm
