import Proof.Tcp.Replay

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

theorem word_exists (n : Nat) (h : n ≤ maxU64) : ∃ x : U64, x.val = n := by
  have fit : n < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    unfold maxU64 at h
    omega
  exact ⟨UScalar.ofNatCore n fit, UScalar.ofNatCore_val_eq fit⟩

theorem row_words (r : Row) (d : checkRowDomain r = .ok ()) :
    r.timeNs ≤ maxU64 ∧ r.mssBytes ≤ maxU64 ∧ r.flightBytes ≤ maxU64 := by
  simp only [checkRowDomain, RoceProof.require_iff, List.all_cons, Bool.and_eq_true,
    decide_eq_true_eq] at d
  obtain ⟨⟨t, _, _, _, _, m, f, _⟩, _⟩ := d
  exact ⟨t, m, f⟩

theorem decode (s : TcpCongestionControl) (r : Row) (d : checkRowDomain r = .ok ())
    (accepted : totalTransition r) (alg : r.algorithm = algorithm s)
    (m : r.mssBytes = mss s) (same : r.before = view s) :
    ∃ e : Input, e.positive ∧ e.row r s = r := by
  obtain ⟨t, _, f⟩ := row_words r d
  obtain ⟨time, ht⟩ := word_exists _ t
  obtain ⟨flight, hf⟩ := word_exists _ f
  by_cases k : r.kind = .newAck
  · simp only [checkRowDomain, k, beq_self_eq_true, ite_true, RoceProof.require_iff] at d
    have someRtt := d.2.2
    cases rt : r.rttNs with
    | none => simp only [rt, requireSome] at someRtt; contradiction
    | some sample =>
    cases n : r.ackedBytes with
    | none => simp only [rt, n, requireSome, pure_bind] at someRtt; contradiction
    | some count =>
    cases a : r.acknowledgment with
    | none =>
      cases al : r.algorithm <;>
        simp only [totalTransition, al, Total.renoExpected, checkCubic, k, requireSome, rt, n, a, pure_bind]
          at accepted <;> contradiction
    | some ack =>
      simp only [rt, n, a, requireSome, pure_bind, RoceProof.require_iff, RoceProof.require_last_iff,
        Bool.and_eq_true, Option.all_some, decide_eq_true_eq] at someRtt
      obtain ⟨⟨⟨⟨⟨⟨pos, _⟩, bytes⟩, _⟩, _⟩, noHigh⟩, cn, st, an, _⟩ := someRtt
      obtain ⟨c, hc⟩ := word_exists _ cn
      obtain ⟨z, hz⟩ := word_exists _ st
      obtain ⟨x, hx⟩ := word_exists _ an
      have high := Option.isNone_iff_eq_none.mp noHigh
      refine ⟨.ack c time z flight x, ?_, ?_⟩
      · simp only [Input.positive, hc, hz]
        exact ⟨bytes, pos⟩
      · simp only [Input.row, newRow, ← k, ← alg, ← m, ← same, ht, hf, hc, hz, hx,
          ← rt, ← n, ← a, ← high]
  · simp only [checkRowDomain, beq_iff_eq, k, ite_false, RoceProof.require_iff,
      RoceProof.require_last_iff, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at d
    obtain ⟨_, _, ⟨⟨⟨⟨rt, n⟩, a⟩, _⟩, hasHigh⟩, _, _, _, _, fit⟩ := d
    cases h : r.recoveryHighInput with
    | none => rw [h] at hasHigh; contradiction
    | some high =>
      rw [h, Option.all_some] at fit
      obtain ⟨v, hv⟩ := word_exists _ (of_decide_eq_true fit)
      cases kind : r.kind with
      | newAck => contradiction
      | duplicateAck =>
        refine ⟨.duplicateAck flight time v, trivial, ?_⟩
        simp only [Input.row, lossRow, ← kind, ← alg, ← m, ← same, ht, hf, hv, ← h]
        cases r
        simp only at rt n a
        simp only [rt, n, a]
      | timeout =>
        refine ⟨.timeout flight time v, trivial, ?_⟩
        simp only [Input.row, lossRow, ← kind, ← alg, ← m, ← same, ht, hf, hv, ← h]
        cases r
        simp only at rt n a
        simp only [rt, n, a]

end TcpProof
