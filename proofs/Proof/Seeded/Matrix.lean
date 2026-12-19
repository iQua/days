import Proof.Seeded.Dispatch

/-! The two shipped projections of the seeded matrix: wire bytes and receipts. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- A specified count matrix has `n x n` entries and representable dimensions. -/
theorem dispatch_some {index : Nat} {p : Params} {n : Nat} {cs : List Nat}
    (h : dispatch index p n = some cs) : n ≤ index ∧ cs.length = n * n := by
  unfold dispatch at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Nat.not_lt] at hc
    refine ⟨hc.1.1.2, ?_⟩
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · split at h
      · simp at h
      · cases hm : (List.range n).mapM (copies p (weights p)) with
        | none => rw [hm] at h; simp at h
        | some rows =>
          rw [hm] at h
          change some _ = some cs at h
          rw [Option.some.injEq] at h
          subst h; simp

theorem vals_length' (l : List U64) : (vals l).length = l.length := by simp [vals]

/-- `SeededAllToAll::bytes`, for every input: a value only where the specification
has it, a refusal otherwise, and exactly the specification with unbounded memory. -/
theorem bytes_refines {T : Type} (R : seeded_matrix.Reserve T) (r : T) (hR : Reserves R r)
    (self : seeded_matrix.SeededAllToAll) (ranks : U64) :
    ∃ res, seeded_matrix.SeededAllToAll.bytes_in R self ranks r = ok res ∧
      Agrees res (bytes Usize.max (params self) ranks.val) ∧
      (Unbounded R r → Exact res (bytes Usize.max (params self) ranks.val)) := by
  obtain ⟨d, run, agree, exact⟩ := dispatch_refines R r hR self ranks
  unfold seeded_matrix.SeededAllToAll.bytes_in
  rw [run, bind_ok]
  cases d with
  | Err e =>
    cases e
    refine ⟨.Err (), by simp, agrees_err _, fun h => ?_⟩
    have := exact h
    revert this
    cases hd : dispatch Usize.max (params self) ranks.val with
    | none => intro; simp [bytes, hd, Exact]
    | some cs => intro h'; simp [Exact] at h'
  | Ok counts =>
    cases hd : dispatch Usize.max (params self) ranks.val with
    | none => rw [hd] at agree; exact absurd agree (by simp [Agrees])
    | some cs =>
      rw [hd] at agree
      have hcs : vals counts.val = cs := agree
      obtain ⟨hn, hlen⟩ := dispatch_some hd
      have hcast := cast_usize ranks hn
      obtain ⟨res, loop, hres⟩ := bytes_loop_refines self counts (UScalar.cast .Usize ranks)
        (by rw [hcast, ← hlen, ← hcs, vals_length'])
      refine ⟨res, by simp [lift, loop], ?_, fun _ => ?_⟩
      · rw [hcast, hcs] at hres
        simp only [bytes, hd, Option.bind_some]
        exact hres.agrees
      · rw [hcast, hcs] at hres
        simp only [bytes, hd, Option.bind_some]
        exact hres

/-- `SeededAllToAll::received_copies`, for every input. -/
theorem received_refines {T : Type} (R : seeded_matrix.Reserve T) (r : T) (hR : Reserves R r)
    (self : seeded_matrix.SeededAllToAll) (ranks : U64) :
    ∃ res, seeded_matrix.SeededAllToAll.received_copies_in R self ranks r = ok res ∧
      Agrees res (received Usize.max (params self) ranks.val) ∧
      (Unbounded R r → Exact res (received Usize.max (params self) ranks.val)) := by
  obtain ⟨d, run, agree, exact⟩ := dispatch_refines R r hR self ranks
  unfold seeded_matrix.SeededAllToAll.received_copies_in
  rw [run, bind_ok]
  cases d with
  | Err e =>
    cases e
    refine ⟨.Err (), by simp, agrees_err _, fun h => ?_⟩
    have := exact h
    revert this
    cases hd : dispatch Usize.max (params self) ranks.val with
    | none => intro; simp [received, hd, Exact]
    | some cs => intro h'; simp [Exact] at h'
  | Ok counts =>
    cases hd : dispatch Usize.max (params self) ranks.val with
    | none => rw [hd] at agree; exact absurd agree (by simp [Agrees])
    | some cs =>
      rw [hd] at agree
      have hcs : vals counts.val = cs := agree
      obtain ⟨hn, hlen⟩ := dispatch_some hd
      have hcast := cast_usize ranks hn
      simp only [lift, bind_ok, branch_ok]
      rcases reserve_words hR (UScalar.cast .Usize ranks) with herr | ⟨v, hv, hvl⟩
      · refine ⟨.Err (), by simp [herr], agrees_err _, fun h => absurd herr (h.words _)⟩
      obtain ⟨zeros, hres, hzl, hz⟩ := resize_zeros v _ hvl
      obtain ⟨res, loop, hexact⟩ := received_loop_refines counts (UScalar.cast .Usize ranks) zeros
        (by rw [hcast, ← hlen, ← hcs, vals_length']) hzl hz
      refine ⟨res, by simp [hv, hres, loop], ?_, fun _ => ?_⟩
      · rw [hcast, hcs] at hexact
        rw [received_eq, hd, Option.bind_some]
        exact hexact.agrees
      · rw [hcast, hcs] at hexact
        rw [received_eq, hd, Option.bind_some]
        exact hexact

end SeededProof
