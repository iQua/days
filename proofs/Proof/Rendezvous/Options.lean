import Proof.Rendezvous.Bytes

/-! Admission of a CTS table, including the checks that precede expansion
of the members of a collective set. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result RustEndpoints RendezvousSpec
open RustEndpoints.scenario.compile.rendezvous

/-- A missing table imposes no condition. With a table, the bounds and
defaults come first, then the algorithm and rank checks, in that order. -/
theorem options_refines (table : Option SourceRendezvous)
    (alg : days_executor.image.CollectiveAlgorithm) (ranks : U64) :
    ∃ r, options table alg ranks = ok r ∧
      match table with
      | none => r = .Ok none
      | some t =>
        let c := asked t.slots t.chunk_bytes t.cts_bytes t.cts_priority t.consume_ns
        match r with
        | .Ok none => False
        | .Ok (some cfg) =>
          c.valid ∧ configOf cfg = c ∧ alg ≠ .NvlsAllReduce ∧ 1 < ranks.val
        | .Err .Nvls => c.valid ∧ alg = .NvlsAllReduce
        | .Err .Ranks => c.valid ∧ alg ≠ .NvlsAllReduce ∧ ranks.val ≤ 1
        | .Err e => BadSetting c e := by
  cases table with
  | none => exact ⟨_, rfl, rfl⟩
  | some t =>
    obtain ⟨r, call, rule⟩ :=
      settings_refines t.slots t.chunk_bytes t.cts_bytes t.cts_priority t.consume_ns
    simp only [options, SourceRendezvous.config, call, bind_ok]
    cases r with
    | Err e =>
      refine ⟨.Err e, by simp only [branch_err, bind_ok, residual], ?_⟩
      cases e <;> first | exact rule | exact False.elim rule
    | Ok cfg =>
      obtain ⟨valid, eq⟩ := rule
      have test : ranks ≤ 1#u64 ↔ ranks.val ≤ 1 := by rfl
      by_cases small : ranks.val ≤ 1
      · cases alg <;> simp [branch_ok, test, valid, small]
      · cases alg <;> simp [branch_ok, test, valid, small, eq, Nat.lt_of_not_ge small]

end RendezvousProof
