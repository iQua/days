import Proof.Tcp.Arith

/-! RFC 6298 §2: the shipped `update_rto_ns` returns the specification's RTO and writes the
specification's SRTT and RTTVAR for every input. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 1000000

private theorem rto_clamp (x : ℕ) :
    max minRto (min (sat x) maxRto) = min maxRto (max minRto x) := by
  simp only [sat, word_eq, minRto, maxRto]; omega

private theorem rto_core (srtt var sample : U64) :
    ∃ r : U64 × U64 × U64, tcp.update_rto_ns srtt var sample = ok r ∧
      ((⟨r.2.1.val, r.2.2.val⟩ : Estimator) = (⟨srtt.val, var.val⟩ : Estimator).sample sample.val ∧
      r.1.val = ((⟨srtt.val, var.val⟩ : Estimator).sample sample.val).rto) := by
  have one : (1#u64).val = 1 := rfl
  have mx : (core.cmp.impls.OrdU64.max sample 1#u64).val = max sample.val 1 := by
    rw [core.cmp.impls.OrdU64.max_val, one]
  have hs := u64_le srtt
  have hv := u64_le var
  have hx := u64_le sample
  rw [word_eq] at hs hv hx
  unfold tcp.update_rto_ns
  simp only [lift, bind_ok]
  refine bind_exists (fun p : U64 × U64 =>
      (⟨p.1.val, p.2.val⟩ : Estimator) = (⟨srtt.val, var.val⟩ : Estimator).sample sample.val) _ ?_ ?_
  · by_cases z : srtt = 0#u64
    · have z' : srtt.val = 0 := by rw [z]; rfl
      obtain ⟨h2, hh2, h2v⟩ := success (U64.div_spec (core.cmp.impls.OrdU64.max sample 1#u64)
        (y := 2#u64) (by decide))
      refine ⟨_, by simp only [z, ite_true, hh2, bind_ok]; rfl, ?_⟩
      have two : (2#u64).val = 2 := rfl
      rw [two, mx] at h2v
      simp only [Estimator.sample, z', ite_true, mx, h2v]
    · have z' : srtt.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
      obtain ⟨d, hd, dv⟩ := distance_eq srtt (core.cmp.impls.OrdU64.max sample 1#u64)
      rw [mx] at dv
      have dle : d.val ≤ 2 ^ 64 - 1 := by rw [← word_eq]; exact u64_le d
      have three : (3#u128).val = 3 := rfl
      have four : (4#u128).val = 4 := rfl
      have seven : (7#u128).val = 7 := rfl
      have eight : (8#u128).val = 8 := rfl
      have w := core.convert.num.FromU128U64.from_val_eq
      obtain ⟨a1, ha1, a1v⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from var)
        (y := 3#u128) (by rw [w, three, U128.max_eq]; omega))
      obtain ⟨a2, ha2, a2v⟩ := success (U128.add_spec (x := a1)
        (y := core.convert.num.FromU128U64.from d) (by rw [a1v, w, w, three, U128.max_eq]; omega))
      obtain ⟨a3, ha3, a3v⟩ := success (U128.div_spec a2 (y := 4#u128) (by decide))
      obtain ⟨b1, hb1, b1v⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from srtt)
        (y := 7#u128) (by rw [w, seven, U128.max_eq]; omega))
      obtain ⟨b2, hb2, b2v⟩ := success (U128.add_spec (x := b1)
        (y := core.convert.num.FromU128U64.from (core.cmp.impls.OrdU64.max sample 1#u64)) (by
          rw [b1v, w, w, seven, mx, U128.max_eq]; omega))
      obtain ⟨b3, hb3, b3v⟩ := success (U128.div_spec b2 (y := 8#u128) (by decide))
      rw [four, a2v, a1v, w, w, three] at a3v
      rw [eight, b2v, b1v, w, w, seven, mx] at b3v
      refine ⟨_, by simp only [z, ite_false, hd, ha1, ha2, ha3, hb1, hb2, hb3, bind_ok]; rfl, ?_⟩
      simp only [Estimator.sample, z', ite_false, mx]
      congr 1
      · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          rw [core.cmp.impls.OrdU128.min_val, w, u64_max_val, word_eq]; simp),
          core.cmp.impls.OrdU128.min_val, w, u64_max_val, word_eq, b3v]
        omega
      · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          rw [core.cmp.impls.OrdU128.min_val, w, u64_max_val, word_eq]; simp),
          core.cmp.impls.OrdU128.min_val, w, u64_max_val, word_eq, a3v, dv]
        omega
  intro ⟨p1, p2⟩ hp
  simp only [uncurry_apply_pair] at hp ⊢
  obtain ⟨m4, hm4, m4v⟩ := product_eq p2 4#u64
  have g : (core.cmp.impls.OrdU64.max m4 tcp.RTO_CLOCK_GRANULARITY_NS).val =
      max (sat (p2.val * 4)) granularity := by
    have four : (4#u64).val = 4 := rfl
    rw [core.cmp.impls.OrdU64.max_val, m4v, four]
    simp [tcp.RTO_CLOCK_GRANULARITY_NS, granularity]
  obtain ⟨c, hc, cv⟩ := clamp_eq (core.num.U64.saturating_add p1
    (core.cmp.impls.OrdU64.max m4 tcp.RTO_CLOCK_GRANULARITY_NS)) tcp.MIN_RTO_NS tcp.MAX_RTO_NS
    (by simp [tcp.MIN_RTO_NS, tcp.MAX_RTO_NS])
  refine ⟨(c, p1, p2), by simp only [hm4, hc, bind_ok], hp, ?_⟩
  rw [cv, sat_add_val, g, ← hp]
  have : (tcp.MIN_RTO_NS).val = minRto := by simp [tcp.MIN_RTO_NS, minRto]
  have : (tcp.MAX_RTO_NS).val = maxRto := by simp [tcp.MAX_RTO_NS, maxRto]
  simp only [*, Estimator.rto]
  simp only [sat, word_eq, minRto, maxRto, granularity]
  omega

theorem rto_refines (srtt var sample : U64) :
    ∃ rto s v, tcp.update_rto_ns srtt var sample = ok (rto, s, v) ∧
      (⟨s.val, v.val⟩ : Estimator) = (⟨srtt.val, var.val⟩ : Estimator).sample sample.val ∧
      rto.val = ((⟨srtt.val, var.val⟩ : Estimator).sample sample.val).rto := by
  obtain ⟨⟨rto, s, v⟩, h, e, r⟩ := rto_core srtt var sample
  exact ⟨rto, s, v, h, e, r⟩

end TcpProof
