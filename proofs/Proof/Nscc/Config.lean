import Proof.Nscc.Steps

/-!
# The parameters, the admission of a flow, and what an ACK says to the controller

`config_new_refines` and `admits_refines` together give `Good`, which the theorems about the steps start from.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime

theorem max_u32 : ∃ m, nscc.MAX_U32 = ok m ∧ m.val = 4294967295 :=
  ⟨_, by simp only [nscc.MAX_U32]; rfl, by rw [wide32]; decide⟩

theorem qa_off_val : nscc.QA_OFF.val = 18446744073709551615 := by simp [nscc.QA_OFF, core.num.U64.MAX]; rfl

/-! ## The defaults -/

theorem default_target_ns_refines (link mtu base : U64) (trimming : Bool) (small : base.val ≤ 4294967295) :
    ∃ r, nscc.default_target_ns base trimming = ok r ∧
      r.val = (NsccSpec.Config.default link.val mtu.val base.val trimming).targetNs := by
  have n3 : (3#u64).val = 3 := by simp
  have n4 : (4#u64).val = 4 := by simp
  unfold nscc.default_target_ns NsccSpec.Config.default
  cases trimming with
  | false => exact ⟨base, by simp, by simp⟩
  | true =>
    obtain ⟨p, e1, v1⟩ := mul64 (x := 3#u64) (y := base) (by rw [n3]; omega)
    obtain ⟨q, e2, v2⟩ := div64 p (y := 4#u64) (by rw [n4]; omega)
    exact ⟨q, by simp [e1, e2], by simp [v2, v1]⟩

/-- How the code writes `qa_threshold`. -/
def thresholdOf (qa : U64) : Option Nat := if qa.val = 18446744073709551615 then none else some qa.val

theorem default_qa_threshold_ns_refines (link mtu base : U64) (trimming : Bool) (small : base.val ≤ 4294967295) :
    ∃ r, nscc.default_qa_threshold_ns base trimming = ok r ∧
      thresholdOf r = (NsccSpec.Config.default link.val mtu.val base.val trimming).qaThresholdNs := by
  have n4 : (4#u64).val = 4 := by simp
  unfold nscc.default_qa_threshold_ns NsccSpec.Config.default thresholdOf
  cases trimming with
  | true => exact ⟨nscc.QA_OFF, by simp, by simp [qa_off_val]⟩
  | false =>
    obtain ⟨p, e1, v1⟩ := mul64 (x := 4#u64) (y := base) (by rw [n4]; omega)
    rw [n4] at v1
    exact ⟨p, by simp [e1], by rw [ite_eq_right (by omega)]; simp [v1]⟩

/-! ## A configuration -/

/-- The four products of a configuration are those of the specification. -/
structure Products (c : nscc.NsccConfig) : Prop where
  bdp : c.bdp_bytes.val = (configOf c).bdp
  fi : c.fair_increase.val = (configOf c).fi
  alpha : c.proportional_q16.val = (configOf c).alphaQ16
  eta : c.eta_bytes.val = (configOf c).eta

theorem Products.good {c : nscc.NsccConfig} {bytes : Nat} (p : Products c) (a : Admitted (configOf c) bytes) : Good c bytes :=
  ⟨a, p.bdp, p.fi, p.alpha, p.eta⟩

theorem valid_iff (c : NsccSpec.Config) (link : c.linkBps ≤ 18446744073709551615)
    (qa : ∀ t ∈ c.qaThresholdNs, t ≤ 18446744073709551615) :
    c.valid = true ↔ 1 ≤ c.linkBps ∧ 1 ≤ c.mtuBytes ∧ c.mtuBytes ≤ 4294967295 ∧ 1 ≤ c.baseRttNs ∧ c.baseRttNs ≤ 4294967295 ∧
      1 ≤ c.targetNs ∧ c.targetNs ≤ 4294967295 ∧ 3 * c.linkBps * c.baseRttNs / 16000000000 ≤ 4294967295 := by
  have all : c.qaThresholdNs.all (fun x => decide (x ≤ NsccSpec.maxU64)) = true := by
    cases h : c.qaThresholdNs with
    | none => rfl
    | some t => exact decide_eq_true (qa t h)
  simp only [NsccSpec.Config.valid, Bool.and_eq_true, decide_eq_true_eq, show NsccSpec.maxU32 = 4294967295 from rfl, all]
  simp only [show NsccSpec.maxU64 = 18446744073709551615 from rfl, NsccSpec.Config.maxWndAt]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, -⟩, h10⟩
    exact ⟨h1, h3, h4, h5, h6, h7, h8, Nat.le_trans (Nat.le_max_right _ _) h10⟩
  · rintro ⟨h1, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, link⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, trivial⟩, Nat.max_le.mpr ⟨h4, h9⟩⟩

theorem configOf_bounds (c : nscc.NsccConfig) :
    (configOf c).linkBps ≤ 18446744073709551615 ∧ ∀ t ∈ (configOf c).qaThresholdNs, t ≤ 18446744073709551615 := by
  have h1 := u64_lt c.link_bps
  have h2 := u64_lt c.qa_threshold_ns
  refine ⟨Nat.le_of_lt_succ h1, fun t h => ?_⟩
  unfold configOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h; omega

/-- **`NsccConfig::new` admits exactly the valid parameters** (and a threshold of at least 1 ns), and its products are right. -/
theorem config_new_refines (link mtu base target qa : U64) :
    ∃ r, nscc.NsccConfig.new link mtu base target qa = ok r ∧
      (∀ c ∈ r, c.link_bps = link ∧ c.mtu_bytes = mtu ∧ c.base_rtt_ns = base ∧ c.target_ns = target ∧
        c.qa_threshold_ns = qa ∧ (configOf c).valid = true ∧ Products c) ∧
      (r = none → ∀ c : nscc.NsccConfig, c.link_bps = link → c.mtu_bytes = mtu → c.base_rtt_ns = base → c.target_ns = target →
        c.qa_threshold_ns = qa → (configOf c).valid = false ∨ qa.val = 0) := by
  obtain ⟨m, em, vm⟩ := max_u32
  have n0 : (0#u64).val = 0 := by simp
  have n3 : (3#u128).val = 3 := by simp
  have n16 : (16000000000#u128).val = 16000000000 := by simp
  have n8 : (8000000000#u128).val = 8000000000 := by simp
  have nfi : (30000#u128).val = 30000 := by simp
  have nal : (450000000#u128).val = 450000000 := by simp
  have net : (1000000#u128).val = 1000000 := by simp
  have linkTop := u64_lt link
  have baseTop := u64_lt base
  -- A refusal names a condition of `valid` that does not hold.
  have refused : ∀ P : Prop, (¬ P) → (∀ c : nscc.NsccConfig, c.link_bps = link → c.mtu_bytes = mtu → c.base_rtt_ns = base →
      c.target_ns = target → (configOf c).valid = true → P) →
      ∀ c : nscc.NsccConfig, c.link_bps = link → c.mtu_bytes = mtu → c.base_rtt_ns = base → c.target_ns = target →
        c.qa_threshold_ns = qa → (configOf c).valid = false ∨ qa.val = 0 := by
    intro P no needs c h1 h2 h3 h4 _
    cases h : (configOf c).valid with
    | false => exact Or.inl rfl
    | true => exact absurd (needs c h1 h2 h3 h4 h) no
  have parts : ∀ c : nscc.NsccConfig, c.link_bps = link → c.mtu_bytes = mtu → c.base_rtt_ns = base → c.target_ns = target →
      ((configOf c).valid = true ↔ 1 ≤ link.val ∧ 1 ≤ mtu.val ∧ mtu.val ≤ 4294967295 ∧ 1 ≤ base.val ∧ base.val ≤ 4294967295 ∧
        1 ≤ target.val ∧ target.val ≤ 4294967295 ∧ 3 * link.val * base.val / 16000000000 ≤ 4294967295) := by
    rintro c rfl rfl rfl rfl
    exact valid_iff _ (configOf_bounds c).1 (configOf_bounds c).2
  unfold nscc.NsccConfig.new
  simp only [em, bind_ok]
  by_cases c1 : link = 0#u64
  · rw [ite_eq_left c1]
    exact ⟨none, rfl, by simp, fun _ => refused (1 ≤ link.val) (by rw [c1, n0]; omega)
      fun c a b d e v => ((parts c a b d e).mp v).1⟩
  rw [ite_eq_right c1]
  by_cases c2 : mtu = 0#u64
  · rw [ite_eq_left c2]
    exact ⟨none, rfl, by simp, fun _ => refused (1 ≤ mtu.val) (by rw [c2, n0]; omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.1⟩
  rw [ite_eq_right c2]
  by_cases c3 : mtu > m
  · rw [ite_eq_left c3]
    have := (UScalar.lt_equiv _ _).mp c3
    exact ⟨none, rfl, by simp, fun _ => refused (mtu.val ≤ 4294967295) (by omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.1⟩
  rw [ite_eq_right c3]
  by_cases c4 : base = 0#u64
  · rw [ite_eq_left c4]
    exact ⟨none, rfl, by simp, fun _ => refused (1 ≤ base.val) (by rw [c4, n0]; omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.2.1⟩
  rw [ite_eq_right c4]
  by_cases c5 : base > m
  · rw [ite_eq_left c5]
    have := (UScalar.lt_equiv _ _).mp c5
    exact ⟨none, rfl, by simp, fun _ => refused (base.val ≤ 4294967295) (by omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.2.2.1⟩
  rw [ite_eq_right c5]
  by_cases c6 : target = 0#u64
  · rw [ite_eq_left c6]
    exact ⟨none, rfl, by simp, fun _ => refused (1 ≤ target.val) (by rw [c6, n0]; omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.2.2.2.1⟩
  rw [ite_eq_right c6]
  by_cases c7 : target > m
  · rw [ite_eq_left c7]
    have := (UScalar.lt_equiv _ _).mp c7
    exact ⟨none, rfl, by simp, fun _ => refused (target.val ≤ 4294967295) (by omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.2.2.2.2.1⟩
  rw [ite_eq_right c7]
  by_cases c8 : qa = 0#u64
  · rw [ite_eq_left c8]
    exact ⟨none, rfl, by simp, fun _ _ _ _ _ _ _ => Or.inr (by rw [c8, n0])⟩
  rw [ite_eq_right c8]
  have pos : ∀ {x : U64}, ¬ x = 0#u64 → 1 ≤ x.val := by
    intro x h
    have : ¬ x.val = 0 := fun z => h (UScalar.eq_of_val_eq (by rw [z, n0]))
    omega
  have top : ∀ {x : U64}, ¬ x > m → x.val ≤ 4294967295 := by
    intro x h
    have := le_of_not_gt h
    omega
  have b1 := pos c1; have b2 := pos c2; have b3 := top c3; have b4 := pos c4; have b5 := top c5; have b6 := pos c6
  have b7 := top c7
  have wide64 : link.val * base.val ≤ 18446744073709551615 * 4294967295 := Nat.mul_le_mul (by omega) b5
  obtain ⟨t, e1, v1⟩ := mul128 (x := 3#u128) (y := UScalar.cast .U128 link) (by rw [n3, wide]; omega)
  rw [n3, wide] at v1
  obtain ⟨p, e2, v2⟩ := mul128 (x := t) (y := UScalar.cast .U128 base) (by rw [wide, v1, Nat.mul_assoc]; omega)
  rw [wide, v1] at v2
  obtain ⟨w, e3, v3⟩ := div128 p (y := 16000000000#u128) (by rw [n16]; omega)
  rw [n16, v2] at v3
  simp only [lift, bind_ok, e1, e2, e3]
  by_cases c9 : w > UScalar.cast .U128 m
  · rw [ite_eq_left c9]
    have := (UScalar.lt_equiv _ _).mp c9
    rw [wide, vm, v3] at this
    exact ⟨none, rfl, by simp, fun _ => refused (3 * link.val * base.val / 16000000000 ≤ 4294967295) (by omega)
      fun c a b d e v => ((parts c a b d e).mp v).2.2.2.2.2.2.2⟩
  rw [ite_eq_right c9]
  have b9 : 3 * link.val * base.val / 16000000000 ≤ 4294967295 := by
    have := le_of_not_gt c9
    rw [wide, vm, v3] at this
    omega
  have b9' : 3 * (link.val * base.val) / 16000000000 ≤ 4294967295 := by rw [← Nat.mul_assoc]; exact b9
  obtain ⟨lb, f1, w1⟩ := mul128 (x := UScalar.cast .U128 link) (y := UScalar.cast .U128 base) (by rw [wide, wide]; omega)
  rw [wide, wide] at w1
  obtain ⟨bdp, f2, w2⟩ := div128 lb (y := 8000000000#u128) (by rw [n8]; omega)
  rw [n8, w1] at w2
  have bdpTop : bdp.val ≤ 2863311530 := by omega
  have prodTop : mtu.val * bdp.val ≤ 4294967295 * 2863311530 := Nat.mul_le_mul b3 bdpTop
  obtain ⟨prod, f3, w3⟩ := mul128 (x := UScalar.cast .U128 mtu) (y := bdp) (by rw [wide]; omega)
  rw [wide] at w3
  obtain ⟨fi, f4, w4⟩ := div128 prod (y := 30000#u128) (by rw [nfi]; omega)
  obtain ⟨sc, f5, w5⟩ := mul128 (x := UScalar.cast .U128 nscc.Q16) (y := prod) (by rw [wide, q16_val]; omega)
  rw [wide, q16_val] at w5
  obtain ⟨al, f6, w6⟩ := div128 sc (y := 450000000#u128) (by rw [nal]; omega)
  obtain ⟨et, f7, w7⟩ := div128 prod (y := 1000000#u128) (by rw [net]; omega)
  rw [nfi] at w4
  rw [nal] at w6
  rw [net] at w7
  simp only [f1, f2, f3, f4, f5, f6, f7, bind_ok]
  refine ⟨_, rfl, ?_, by simp⟩
  intro c hc
  simp only [Option.mem_def, Option.some.injEq] at hc
  have bdpEq : (UScalar.cast .U64 bdp).val = (configOf c).bdp := by
    rw [narrow (by omega), w2, ← hc]; rfl
  have mtuEq : (configOf c).mtuBytes = mtu.val := by rw [← hc]; rfl
  have b := bdpEq
  rw [narrow (by omega)] at b
  refine ⟨by rw [← hc], by rw [← hc], by rw [← hc], by rw [← hc], by rw [← hc], ?_, ?_, ?_, ?_, ?_⟩
  · exact (parts c (by rw [← hc]) (by rw [← hc]) (by rw [← hc]) (by rw [← hc])).mpr ⟨b1, b2, b3, b4, b5, b6, b7, b9⟩
  · rw [show c.bdp_bytes = UScalar.cast .U64 bdp by rw [← hc]]; exact bdpEq
  · rw [show c.fair_increase = UScalar.cast .U64 fi by rw [← hc], narrow (by omega), w4, w3, b]
    unfold NsccSpec.Config.fi; rw [mtuEq]
  · rw [show c.proportional_q16 = UScalar.cast .U64 al by rw [← hc], narrow (by omega), w6, w5, w3, b]
    unfold NsccSpec.Config.alphaQ16; rw [mtuEq, Nat.mul_assoc]; rfl
  · rw [show c.eta_bytes = UScalar.cast .U64 et by rw [← hc], narrow (by omega), w7, w3, b]
    unfold NsccSpec.Config.eta; rw [mtuEq]

/-- **The controller of a flow starts as `init` says.** -/
theorem state_new_refines {c : nscc.NsccConfig} (valid : (configOf c).valid = true) (start : U64) :
    ∃ r, nscc.NsccState.new c start = ok r ∧ stateOf r = NsccSpec.init (configOf c) start.val := by
  have r := ranges valid
  have baseTop : c.base_rtt_ns.val ≤ 4294967295 := r.baseTop
  obtain ⟨w, e, v⟩ := max_window_eq c.link_bps c.mtu_bytes c.base_rtt_ns baseTop
    (Nat.le_trans (Nat.le_max_right _ _) r.window)
  unfold nscc.NsccState.new
  refine ⟨_, by simp only [e, bind_ok]; rfl, ?_⟩
  simp only [stateOf, NsccSpec.init, v]
  rfl

/-! ## The admission of a flow -/

theorem ceil64 (x y : U64) (pos : 0 < y.val) :
    ∃ z, core.num.U64.div_ceil x y = ok z ∧ z.val = (x.val + y.val - 1) / y.val := by
  obtain ⟨z, run, low, high⟩ := success (core.num.U64.div_ceil.spec_bounds x y (by omega))
  refine ⟨z, run, (Nat.div_eq_of_lt_le (by omega) ?_).symm⟩
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem rcvd_units_refines (b : U64) : ∃ u, nscc.rcvd_units b = ok u ∧ u.val = NsccSpec.rcvdUnits b.val := by
  have n : (256#u64).val = 256 := by simp
  obtain ⟨z, run, value⟩ := ceil64 b 256#u64 (by rw [n]; omega)
  exact ⟨z, run, by rw [value, n]; rfl⟩

/-- **`admits` accepts exactly the flows with `Admitted`** whose packets have a number of 32 bits. The size counts in whole units
of 256 bytes, as in the ACK. -/
theorem admits_refines {c : nscc.NsccConfig} (valid : (configOf c).valid = true) (p : Products c) (total : U64) :
    ∃ r, nscc.admits c total = ok r ∧
      (r = .Ok () ↔ Admitted (configOf c) (256 * NsccSpec.rcvdUnits total.val) ∧
        (total.val + c.mtu_bytes.val - 1) / c.mtu_bytes.val ≤ 4294967295) := by
  have r := ranges valid
  have baseTop : c.base_rtt_ns.val ≤ 4294967295 := r.baseTop
  have targetTop : c.target_ns.val ≤ 4294967295 := r.targetTop
  have mtu : 1 ≤ c.mtu_bytes.val := r.mtu
  have windowTop := r.window
  obtain ⟨m, em, vm⟩ := max_u32
  have n256 : (256#u64).val = 256 := by simp
  have w256 : (256#u128).val = 256 := by simp
  have w1 : (1#u128).val = 1 := by simp
  have w7 : (7#u128).val = 7 := by simp
  have i64max : (IScalar.hcast .U128 core.num.I64.MAX).val = 9223372036854775807 := by
    simp [core.num.I64.MAX]; decide
  have u64max : (UScalar.cast .U128 core.num.U64.MAX).val = 18446744073709551615 := by
    rw [wide]; simp [core.num.U64.MAX]; rfl
  obtain ⟨u, e1, v1⟩ := ceil64 total 256#u64 (by rw [n256]; omega)
  obtain ⟨k, e2, v2⟩ := ceil64 total c.mtu_bytes (by omega)
  have units : u.val = NsccSpec.rcvdUnits total.val := by rw [v1, n256]; rfl
  unfold nscc.admits
  simp only [em, e1, bind_ok]
  by_cases c1 : u > m
  · rw [ite_eq_left c1]
    have := (UScalar.lt_equiv _ _).mp c1
    exact ⟨_, rfl, by simp, fun h => by have := h.1.size; omega⟩
  rw [ite_eq_right c1]
  have uTop : u.val ≤ 4294967295 := by have := le_of_not_gt c1; omega
  simp only [e2, bind_ok]
  by_cases c2 : k > m
  · rw [ite_eq_left c2]
    have := (UScalar.lt_equiv _ _).mp c2
    exact ⟨_, rfl, by simp, fun h => by have := h.2; omega⟩
  rw [ite_eq_right c2]
  have kTop : k.val ≤ 4294967295 := by have := le_of_not_gt c2; omega
  obtain ⟨bs, e3, v3⟩ := mul128 (x := 256#u128) (y := UScalar.cast .U128 u) (by rw [w256, wide]; omega)
  rw [w256, wide, units] at v3
  have slopeTop : c.proportional_q16.val * c.target_ns.val ≤ 18446744073709551615 * 4294967295 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ (u64_lt _)) targetTop
  obtain ⟨sl, e4, v4⟩ := mul128 (x := UScalar.cast .U128 c.proportional_q16) (y := UScalar.cast .U128 c.target_ns)
    (by rw [wide, wide]; omega)
  rw [wide, wide, p.alpha] at v4
  have slope_ : sl.val = slope (configOf c) := v4
  obtain ⟨w, e5, v5⟩ := max_window_eq c.link_bps c.mtu_bytes c.base_rtt_ns baseTop
    (Nat.le_trans (Nat.le_max_right _ _) windowTop)
  have window_ : w.val = limit (configOf c) := v5
  simp only [lift, bind_ok, e3, e4, e5]
  by_cases c3 : sl > UScalar.cast .U128 core.num.U64.MAX
  · rw [ite_eq_left c3]
    have := (UScalar.lt_equiv _ _).mp c3
    exact ⟨_, rfl, by simp, fun h => by have := h.1.slope; omega⟩
  rw [ite_eq_right c3]
  have b3 : slope (configOf c) ≤ 18446744073709551615 := by have := le_of_not_gt c3; omega
  obtain ⟨q, e6, v6⟩ := div128 sl (y := UScalar.cast .U128 nscc.Q16) (by rw [wide, q16_val]; omega)
  rw [wide, q16_val, slope_] at v6
  obtain ⟨q1, e7, v7⟩ := add128 (x := q) (y := 1#u128) (by rw [w1]; omega)
  rw [w1, v6] at v7
  have bound : ∀ x : Nat, x ≤ 18446744073709551615 → x * bs.val ≤ 18446744073709551615 * 1099511627520 :=
    fun x h => Nat.mul_le_mul h (by omega)
  obtain ⟨g1, e8, v8⟩ := mul128 (x := q1) (y := bs) (by have := bound q1.val (by omega); omega)
  simp only [e6, e7, e8, bind_ok]
  by_cases c4 : g1 > IScalar.hcast .U128 core.num.I64.MAX
  · rw [ite_eq_left c4]
    have over := (UScalar.lt_equiv _ _).mp c4
    rw [i64max, v8, v7, v3] at over
    refine ⟨_, rfl, by simp, fun h => ?_⟩
    have h1 := h.1.most
    have h2 : (slope (configOf c) / 65536 + 1) * (256 * NsccSpec.rcvdUnits total.val) ≤
        most (configOf c) * (256 * NsccSpec.rcvdUnits total.val) := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    omega
  rw [ite_eq_right c4]
  have b4 : (slope (configOf c) / 65536 + 1) * (256 * NsccSpec.rcvdUnits total.val) ≤ 9223372036854775807 := by
    have := le_of_not_gt c4; rw [i64max, v8, v7, v3] at this; omega
  obtain ⟨g2, e9, v9⟩ := mul128 (x := UScalar.cast .U128 c.fair_increase) (y := bs)
    (by rw [wide]; have := bound c.fair_increase.val (Nat.le_of_lt_succ (u64_lt _)); omega)
  rw [wide, p.fi, v3] at v9
  simp only [e9, bind_ok]
  by_cases c5 : g2 > IScalar.hcast .U128 core.num.I64.MAX
  · rw [ite_eq_left c5]
    have over := (UScalar.lt_equiv _ _).mp c5
    rw [i64max, v9] at over
    refine ⟨_, rfl, by simp, fun h => ?_⟩
    have h1 := h.1.most
    have h2 : (configOf c).fi * (256 * NsccSpec.rcvdUnits total.val) ≤
        most (configOf c) * (256 * NsccSpec.rcvdUnits total.val) := fair_le _ _
    omega
  rw [ite_eq_right c5]
  have b5 : (configOf c).fi * (256 * NsccSpec.rcvdUnits total.val) ≤ 9223372036854775807 := by
    have := le_of_not_gt c5; rw [i64max, v9] at this; omega
  obtain ⟨g3, e10, v10⟩ := mul128 (x := UScalar.cast .U128 c.bdp_bytes) (y := bs)
    (by rw [wide]; have := bound c.bdp_bytes.val (Nat.le_of_lt_succ (u64_lt _)); omega)
  rw [wide, p.bdp, v3] at v10
  simp only [e10, bind_ok]
  by_cases c6 : g3 > IScalar.hcast .U128 core.num.I64.MAX
  · rw [ite_eq_left c6]
    have over := (UScalar.lt_equiv _ _).mp c6
    rw [i64max, v10] at over
    exact ⟨_, rfl, by simp, fun h => by have := h.1.bdp; omega⟩
  rw [ite_eq_right c6]
  have b6 : (configOf c).bdp * (256 * NsccSpec.rcvdUnits total.val) ≤ 9223372036854775807 := by
    have := le_of_not_gt c6; rw [i64max, v10] at this; omega
  obtain ⟨g4, e11, v11⟩ := mul128 (x := 7#u128) (y := UScalar.cast .U128 w) (by rw [w7, wide]; omega)
  rw [w7, wide, window_] at v11
  have winTop : g4.val * c.target_ns.val ≤ 30064771065 * 4294967295 := Nat.mul_le_mul (by omega) targetTop
  obtain ⟨g5, e12, v12⟩ := mul128 (x := g4) (y := UScalar.cast .U128 c.target_ns) (by rw [wide]; omega)
  rw [wide, v11] at v12
  have last : g5.val = 7 * limit (configOf c) * (configOf c).targetNs := v12
  simp only [e11, e12, bind_ok]
  by_cases c7 : g5 > UScalar.cast .U128 core.num.U64.MAX
  · rw [ite_eq_left c7]
    have over := (UScalar.lt_equiv _ _).mp c7
    rw [u64max, last] at over
    exact ⟨_, rfl, by simp, fun h => by have := h.1.window; omega⟩
  rw [ite_eq_right c7]
  have b7 : 7 * limit (configOf c) * (configOf c).targetNs ≤ 18446744073709551615 := by
    have := le_of_not_gt c7; rw [u64max, last] at this; omega
  refine ⟨_, rfl, fun _ => ⟨⟨valid, by omega, b3, ?_, b6, b7⟩, by omega⟩, fun _ => rfl⟩
  rw [most]
  rcases Nat.le_total (slope (configOf c) / 65536 + 1) (configOf c).fi with h | h
  · rw [Nat.max_eq_right h]; exact b5
  · rw [Nat.max_eq_left h]; exact b4

/-! ## What the receiver counts, and the round trip -/

def actionOf : roce_selective.RoceSelectiveReceiverAction → SelectiveSpec.ReceiverAction
  | .Ack => .ack
  | .OutOfOrderAck => .outOfOrderAck
  | .DuplicateAck => .duplicateAck
  | .OutOfWindowDrop => .outOfWindowDrop
  | .OldDuplicateDrop => .oldDuplicateDrop

/-- **`count_received` is `countRcvd`.** -/
theorem count_received_refines (rcvd size : U64) (action : roce_selective.RoceSelectiveReceiverAction)
    (fits : rcvd.val + size.val < 18446744073709551616) :
    ∃ r, nscc.count_received rcvd size action = ok r ∧ r.val = NsccSpec.countRcvd rcvd.val size.val (actionOf action) := by
  obtain ⟨z, e, v⟩ := add64 fits
  unfold nscc.count_received
  cases action <;> first | exact ⟨z, e, v⟩ | exact ⟨rcvd, rfl, rfl⟩

/-- **`round_trip` is `calculateRtt`.** `sent` need only be right for the one copy that can be meant: see `last_copy`. -/
theorem round_trip_refines (record : Option NsccSpec.SendRecord) (resends : Option U8) (retx : Bool) (now sent : U64)
    (service : Nat) (count : record.map (·.resends) = resends.map (·.val))
    (time : ∀ r ∈ record, r.resends = retx.toNat → sent.val = r.sentNs + service) :
    ∃ t, nscc.round_trip resends retx now sent = ok t ∧
      (record.bind fun r => NsccSpec.calculateRtt r now.val service retx) = t.map (·.val) := by
  unfold nscc.round_trip
  cases record with
  | none =>
    cases resends with
    | none => exact ⟨none, rfl, rfl⟩
    | some _ => cases count
  | some r =>
    cases resends with
    | none => cases count
    | some k =>
      have same : r.resends = k.val := by simpa using count
      have cast : (UScalar.cast_fromBool .U8 retx).val = retx.toNat := UScalar.cast_fromBool_val_eq _ _
      have one : (r.resends = 0 ∧ retx = false) ∨ (r.resends = 1 ∧ retx = true) ↔ r.resends = retx.toNat := by
        cases retx <;> simp
      simp only [lift, bind_ok, Option.bind, NsccSpec.calculateRtt, one]
      by_cases h : r.resends = retx.toNat
      · rw [ite_eq_left h, ite_eq_left (UScalar.eq_of_val_eq (by rw [cast, ← h, same]))]
        exact ⟨_, rfl, by simp only [Option.map, sat64, time r rfl h]⟩
      · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [same, e, cast]))]
        exact ⟨none, rfl, rfl⟩

/-! ## The send time need not be stored -/

/-- The record of a packet whose copies left at these times, the last one first. -/
def recordOf : List Nat → Option NsccSpec.SendRecord
  | [] => none
  | t :: before => some (NsccSpec.SendRecord.sentAgain (recordOf before) t)

theorem recordOf_resends (t : Nat) (before : List Nat) :
    recordOf (t :: before) = some { sentNs := t, resends := min 2 before.length } := by
  induction before generalizing t with
  | nil => rfl
  | cons u rest ih =>
    rw [recordOf, ih u]
    simp only [NsccSpec.SendRecord.sentAgain, Option.map_some, Option.getD_some, List.length_cons]
    congr 2
    omega

/-- **The copy that is answered is the last one, whenever the round trip counts.** A copy carries its own send time and whether it
is a retransmission. `after` are the copies that left after it, and `before` those that left before it. So the ACK can return the
time that the packet carries, and the sender keeps only how often it sent the packet again. -/
theorem last_copy (after before : List Nat) (t : Nat) (record : NsccSpec.SendRecord)
    (is : recordOf (after ++ t :: before) = some record) (valid : record.resends = (decide (before ≠ [])).toNat) :
    record.sentNs = t := by
  cases after with
  | nil =>
    rw [List.nil_append, recordOf_resends] at is
    cases is
    rfl
  | cons u rest =>
    rw [List.cons_append, recordOf_resends] at is
    cases is
    simp only [List.length_append, List.length_cons] at valid
    exfalso
    cases before with
    | nil => simp at valid
    | cons _ _ => simp at valid; omega

end NsccProof
