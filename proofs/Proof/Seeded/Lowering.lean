import Proof.Seeded.Matrix
import Proof.AllToAll.Walk

/-! Lowering a seeded all-to-all: the compiler's pair walker over the shipped matrix. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem ite_map_length {c : Prop} [Decidable c] {f : Nat → Nat} {m : Nat} {P : List Nat}
    (h : (if c then none else some ((List.range m).map f)) = some P) : P.length = m := by
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; simp

/-- A spec matrix has `n x n` entries. -/
theorem bytes_length {index : Nat} {p : Params} {n : Nat} {P : List Nat}
    (h : bytes index p n = some P) : P.length = n * n := by
  unfold bytes at h
  cases hd : dispatch index p n with
  | none => rw [hd] at h; simp at h
  | some cs =>
    rw [hd, Option.bind_some] at h
    unfold wire at h
    exact ite_map_length h

/-- Whenever `bytes` returns a matrix, its stages are the specified ones: the walker hands each
rank's consumer exactly the nonempty pairs of the specified matrix, by step, and the stage count
is the specified count. -/
theorem lowered_stages {T S E : Type} (R : seeded_matrix.Reserve T) (r : T) (hR : Reserves R r)
    (self : seeded_matrix.SeededAllToAll) (ranks : U64) (v : alloc.vec.Vec U64)
    (run : seeded_matrix.SeededAllToAll.bytes_in R self ranks r = ok (.Ok v))
    (n : U32) (hn : n.val = ranks.val) (small : n.val ≤ 2 ^ 31) :
    ∃ P, bytes Usize.max (params self) ranks.val = some P ∧ AllToAllProof.vals v.slice = P ∧
      (∃ c, RustEndpoints.scenario.compile.all_to_all.count v.slice n = ok c ∧
        c.val = stageCount P n.val) ∧
      ∀ (St : RustEndpoints.scenario.compile.all_to_all.Stages S E) (rank : U32),
        rank.val < n.val →
        ∃ xs, AllToAllProof.proj xs = SeededSpec.sends P n.val rank.val ∧
          ∀ s, RustEndpoints.scenario.compile.all_to_all.sends St v.slice n rank s =
            (do let p ← AllToAllProof.run St s xs; ok (AllToAllProof.flag (!xs.isEmpty) p)) := by
  obtain ⟨res, run', agree, _⟩ := bytes_refines R r hR self ranks
  rw [run] at run'
  have hres : res = .Ok v := by simpa using run'.symm
  subst hres
  cases hb : bytes Usize.max (params self) ranks.val with
  | none => rw [hb] at agree; exact absurd agree (by simp [Agrees])
  | some P =>
    rw [hb] at agree
    have hP : AllToAllProof.vals v.slice = P := agree
    have hlen : v.slice.length = n.val * n.val := by
      have := bytes_length hb
      rw [← hP] at this
      simp only [AllToAllProof.vals, List.length_map] at this
      rw [hn]; exact this
    refine ⟨P, rfl, hP, ?_, ?_⟩
    · obtain ⟨c, hc, cv⟩ := AllToAllProof.count_refines v.slice n hlen small
      exact ⟨c, hc, by rw [cv, hP]⟩
    · intro St rank hr
      obtain ⟨xs, hxs, eq⟩ := AllToAllProof.sends_refines St v.slice n rank hlen hr small
      exact ⟨xs, by rw [hxs, hP], eq⟩

end SeededProof
