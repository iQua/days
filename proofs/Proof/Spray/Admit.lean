import Proof.Spray.Path

/-!
# Spray admission, cut-state validation, and sorted in-flight choice lookup

Proves `spray::config_valid`, `spray::fabric_shape_valid`,
`validate::spray::validate_flow_spray_state` (including refusal of Go-Back-N RoCE),
`validate::spray::packet_choices_sorted`, `validate::spray::valid_packet_choice`,
and binary-search exactness of `validate::spray::lookup_packet_choice`.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

/-- `spray::config_valid` agrees exactly with `SpraySpec.Config.valid`. -/
theorem config_valid_iff (cfg : spray.SprayConfig) :
    ∃ b, spray.config_valid cfg = ok b ∧ (b = true ↔ (cfgToSpec cfg).valid) := by
  have hmax : spray.MAX_ENTROPY_COUNT.val = maxEntropyCount := by
    unfold spray.MAX_ENTROPY_COUNT maxEntropyCount; simp
  unfold spray.config_valid SpraySpec.Config.valid cfgToSpec
  cases hm : cfg.mode with
  | Random =>
    dsimp only [modeToSpec]
    by_cases h1 : cfg.entropy_count = 0#u32
    · by_cases h2 : cfg.hold_ns = 0#u64
      · refine ⟨decide (cfg.saturated_pct = 0#u8), by simp [h1, h2], ?_⟩
        have h1v : cfg.entropy_count.val = 0 := by rw [h1]; simp
        have h2v : cfg.hold_ns.val = 0 := by rw [h2]; simp
        simp only [decide_eq_true_eq, h1v, h2v, true_and]
        constructor
        · intro h; rw [h]; simp
        · intro h; exact (UScalar.eq_equiv _ _).mpr (by simpa using h)
      · refine ⟨false, by simp [h1, h2], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro ⟨_, h2v, _⟩
        exact h2 ((UScalar.eq_equiv _ _).mpr (by simpa using h2v))
    · refine ⟨false, by simp [h1], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨h1v, _, _⟩
      exact h1 ((UScalar.eq_equiv _ _).mpr (by simpa using h1v))
  | Permute =>
    dsimp only [modeToSpec]
    by_cases h1 : cfg.entropy_count = 0#u32
    · by_cases h2 : cfg.hold_ns = 0#u64
      · refine ⟨decide (cfg.saturated_pct = 0#u8), by simp [h1, h2], ?_⟩
        have h1v : cfg.entropy_count.val = 0 := by rw [h1]; simp
        have h2v : cfg.hold_ns.val = 0 := by rw [h2]; simp
        simp only [decide_eq_true_eq, h1v, h2v, true_and]
        constructor
        · intro h; rw [h]; simp
        · intro h; exact (UScalar.eq_equiv _ _).mpr (by simpa using h)
      · refine ⟨false, by simp [h1, h2], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro ⟨_, h2v, _⟩
        exact h2 ((UScalar.eq_equiv _ _).mpr (by simpa using h2v))
    · refine ⟨false, by simp [h1], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨h1v, _, _⟩
      exact h1 ((UScalar.eq_equiv _ _).mpr (by simpa using h1v))
  | Ecmp =>
    dsimp only [modeToSpec]
    by_cases h1 : cfg.entropy_count >= 1#u32
    · have h1v : 1 ≤ cfg.entropy_count.val := h1
      by_cases h2 : cfg.entropy_count <= spray.MAX_ENTROPY_COUNT
      · have h2v : cfg.entropy_count.val ≤ maxEntropyCount := by rw [← hmax]; exact h2
        by_cases h3 : cfg.hold_ns = 0#u64
        · have h3v : cfg.hold_ns.val = 0 := by rw [h3]; simp
          refine ⟨decide (cfg.saturated_pct = 0#u8), by simp [h1, h2, h3], ?_⟩
          simp only [decide_eq_true_eq, h1v, h2v, h3v, true_and]
          constructor
          · intro h; rw [h]; simp
          · intro h; exact (UScalar.eq_equiv _ _).mpr (by simpa using h)
        · refine ⟨false, by simp [h1, h2, h3], ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro ⟨_, _, h3v, _⟩
          exact h3 ((UScalar.eq_equiv _ _).mpr (by simpa using h3v))
      · refine ⟨false, by simp [h1, h2], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro ⟨_, h2v, _, _⟩
        exact h2 (show cfg.entropy_count.val ≤ spray.MAX_ENTROPY_COUNT.val by rw [hmax]; exact h2v)
    · refine ⟨false, by simp [h1], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨h1v, _, _, _⟩
      exact h1 (show (1#u32).val ≤ cfg.entropy_count.val by simpa using h1v)
  | Feedback =>
    dsimp only [modeToSpec]
    by_cases h1 : cfg.entropy_count >= 1#u32
    · have h1v : 1 ≤ cfg.entropy_count.val := h1
      by_cases h2 : cfg.entropy_count <= spray.MAX_ENTROPY_COUNT
      · have h2v : cfg.entropy_count.val ≤ maxEntropyCount := by rw [← hmax]; exact h2
        by_cases h3 : cfg.hold_ns >= 1#u64
        · have h3v : 1 ≤ cfg.hold_ns.val := h3
          by_cases h4 : cfg.saturated_pct >= 1#u8
          · have h4v : 1 ≤ cfg.saturated_pct.val := h4
            refine ⟨decide (cfg.saturated_pct <= 100#u8), by simp [h1, h2, h3, h4], ?_⟩
            simp only [decide_eq_true_eq, h1v, h2v, h3v, h4v, true_and]
            constructor
            · intro h; simpa using (show cfg.saturated_pct.val ≤ (100#u8).val from h)
            · intro h; exact show cfg.saturated_pct.val ≤ (100#u8).val by simpa using h
          · refine ⟨false, by simp [h1, h2, h3, h4], ?_⟩
            simp only [Bool.false_eq_true, false_iff]
            intro ⟨_, _, _, h4v, _⟩
            exact h4 (show (1#u8).val ≤ cfg.saturated_pct.val by simpa using h4v)
        · refine ⟨false, by simp [h1, h2, h3], ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro ⟨_, _, h3v, _, _⟩
          exact h3 (show (1#u64).val ≤ cfg.hold_ns.val by simpa using h3v)
      · refine ⟨false, by simp [h1, h2], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro ⟨_, h2v, _, _, _⟩
        exact h2 (show cfg.entropy_count.val ≤ spray.MAX_ENTROPY_COUNT.val by rw [hmax]; exact h2v)
    · refine ⟨false, by simp [h1], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨h1v, _, _, _, _⟩
      exact h1 (show (1#u32).val ≤ cfg.entropy_count.val by simpa using h1v)

private theorem u64_checked_mul_eq_some {x y z : U64}
    (h : U64.checked_mul x y = some z) : z.val = x.val * y.val := by
  have hspec := U64.checked_mul_bv_spec x y
  simp only [h] at hspec
  exact hspec.2.1

/-- `spray::fabric_shape_valid` establishes valid canonical fabric dimensions and link table lengths. -/
theorem fabric_shape_valid_sound (fabric : spray.SprayFabric)
    (hok : spray.fabric_shape_valid fabric = ok true) :
    fabric.host_uplink.length = fabric.host_switch.length ∧
    fabric.host_downlink.length = fabric.host_switch.length ∧
    (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).valid ∧
    match fabric.kind with
    | .FatTree =>
        1 ≤ fabric.param_b.val ∧
        fabric.param_a.val = 2 * fabric.param_b.val * fabric.param_b.val ∧
        fabric.param_a.val * fabric.param_b.val ≤ Usize.max ∧
        fabric.link_a.length = fabric.param_a.val * fabric.param_b.val ∧
        fabric.link_b.length = fabric.param_a.val * fabric.param_b.val ∧
        fabric.link_c.length = fabric.param_a.val * fabric.param_b.val ∧
        fabric.link_d.length = fabric.param_a.val * fabric.param_b.val
    | .Rail =>
        1 ≤ fabric.param_a.val ∧ 1 ≤ fabric.param_b.val ∧
        fabric.param_a.val * fabric.param_b.val ≤ Usize.max ∧
        fabric.link_a.length = fabric.param_a.val * fabric.param_b.val ∧
        fabric.link_b.length = fabric.param_a.val * fabric.param_b.val ∧
        fabric.link_c.length = 0 ∧ fabric.link_d.length = 0 := by
  unfold spray.fabric_shape_valid at hok
  simp only [lift, bind_ok] at hok
  split at hok
  · simp at hok
  · rename_i hup_eq
    have hup : fabric.host_uplink.length = fabric.host_switch.length := by
      simpa [bne_iff_ne, alloc.vec.Vec.length] using hup_eq
    split at hok
    · simp at hok
    · rename_i hdn_eq
      have hdn : fabric.host_downlink.length = fabric.host_switch.length := by
        simpa [bne_iff_ne, alloc.vec.Vec.length] using hdn_eq
      have ha64 := u32_to_u64_val fabric.param_a
      have hb64 := u32_to_u64_val fabric.param_b
      have humax64 : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
        have hlt : core.num.Usize.MAX.val < 2 ^ UScalarTy.U64.numBits := by
          rw [show core.num.Usize.MAX.val = Usize.max from rfl, UScalarTy.U64_numBits_eq]
          cases System.Platform.numBits_eq with
          | inl h => simp [Usize.max, Usize.numBits, h]
          | inr h => simp [Usize.max, Usize.numBits, h]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hlt
      cases hkind : fabric.kind with
      | FatTree =>
        simp only [hkind] at hok
        split at hok
        · simp at hok
        · rename_i hb_ne0
          have hb1 : 1 ≤ fabric.param_b.val := by
            by_contra hlt
            have hb0 : fabric.param_b.val = 0 := by omega
            exact hb_ne0 ((UScalar.eq_equiv _ _).mpr (by rw [hb64, hb0]; simp))
          cases hbb : U64.checked_mul (UScalar.cast .U64 fabric.param_b) (UScalar.cast .U64 fabric.param_b) with
          | none => simp [hbb] at hok
          | some bb =>
            have vbb : bb.val = fabric.param_b.val * fabric.param_b.val := by
              rw [u64_checked_mul_eq_some hbb, hb64]
            simp only [hbb] at hok
            cases hexp : U64.checked_mul bb 2#u64 with
            | none => simp [hexp] at hok
            | some exp_l =>
              have vexp : exp_l.val = fabric.param_b.val * fabric.param_b.val * 2 := by
                rw [u64_checked_mul_eq_some hexp, vbb, show (2#u64).val = 2 by simp]
              simp only [hexp] at hok
              split at hok
              · simp at hok
              · rename_i ha_eq_exp
                have ha_eq : fabric.param_a.val = 2 * fabric.param_b.val * fabric.param_b.val := by
                  have hv : fabric.param_a.val = exp_l.val := by simpa [bne_iff_ne, ha64] using ha_eq_exp
                  rw [vexp] at hv; ring_nf at hv ⊢; omega
                cases htl : U64.checked_mul (UScalar.cast .U64 fabric.param_a) (UScalar.cast .U64 fabric.param_b) with
                | none => simp [htl] at hok
                | some tier_links =>
                  have vtl : tier_links.val = fabric.param_a.val * fabric.param_b.val := by
                    rw [u64_checked_mul_eq_some htl, ha64, hb64]
                  simp only [htl] at hok
                  split at hok
                  · simp at hok
                  · rename_i htl_le
                    have hcap : fabric.param_a.val * fabric.param_b.val ≤ Usize.max := by
                      have : ¬ (UScalar.cast .U64 core.num.Usize.MAX).val < tier_links.val := htl_le
                      rw [humax64, vtl] at this; omega
                    have htl_u : (UScalar.cast .Usize tier_links).val = fabric.param_a.val * fabric.param_b.val := by
                      rw [← vtl]
                      apply UScalar.cast_val_mod_pow_of_inBounds_eq
                      have : tier_links.val ≤ Usize.max := by rw [vtl]; exact hcap
                      scalar_tac
                    split at hok
                    · rename_i hla
                      split at hok
                      · rename_i hlb
                        split at hok
                        · rename_i hlc
                          simp only [ok.injEq, decide_eq_true_eq] at hok
                          have hla' : fabric.link_a.length = fabric.param_a.val * fabric.param_b.val := by
                            rw [← htl_u]; exact congrArg UScalar.val hla
                          have hlb' : fabric.link_b.length = fabric.param_a.val * fabric.param_b.val := by
                            rw [← htl_u]; exact congrArg UScalar.val hlb
                          have hlc' : fabric.link_c.length = fabric.param_a.val * fabric.param_b.val := by
                            rw [← htl_u]; exact congrArg UScalar.val hlc
                          have hld' : fabric.link_d.length = fabric.param_a.val * fabric.param_b.val := by
                            rw [← htl_u]; exact congrArg UScalar.val hok
                          refine ⟨hup, hdn, ?_, hb1, ha_eq, hcap, hla', hlb', hlc', hld'⟩
                          unfold fabricOf SpraySpec.Fabric.valid
                          dsimp only; omega
                        · simp at hok
                      · simp at hok
                    · simp at hok
      | Rail =>
        simp only [hkind] at hok
        split at hok
        · simp at hok
        · rename_i ha_ne0
          have ha1 : 1 ≤ fabric.param_a.val := by
            by_contra hlt
            have ha0 : fabric.param_a.val = 0 := by omega
            exact ha_ne0 ((UScalar.eq_equiv _ _).mpr (by rw [ha64, ha0]; simp))
          split at hok
          · simp at hok
          · rename_i hb_ne0
            have hb1 : 1 ≤ fabric.param_b.val := by
              by_contra hlt
              have hb0 : fabric.param_b.val = 0 := by omega
              exact hb_ne0 ((UScalar.eq_equiv _ _).mpr (by rw [hb64, hb0]; simp))
            cases hcb : U64.checked_mul (UScalar.cast .U64 fabric.param_a) (UScalar.cast .U64 fabric.param_b) with
            | none => simp [hcb] at hok
            | some cables =>
              have vcb : cables.val = fabric.param_a.val * fabric.param_b.val := by
                rw [u64_checked_mul_eq_some hcb, ha64, hb64]
              simp only [hcb] at hok
              split at hok
              · simp at hok
              · rename_i hcb_le
                have hcap : fabric.param_a.val * fabric.param_b.val ≤ Usize.max := by
                  have : ¬ (UScalar.cast .U64 core.num.Usize.MAX).val < cables.val := hcb_le
                  rw [humax64, vcb] at this; omega
                have hcb_u : (UScalar.cast .Usize cables).val = fabric.param_a.val * fabric.param_b.val := by
                  rw [← vcb]
                  apply UScalar.cast_val_mod_pow_of_inBounds_eq
                  have : cables.val ≤ Usize.max := by rw [vcb]; exact hcap
                  scalar_tac
                split at hok
                · rename_i hla
                  split at hok
                  · rename_i hlb
                    have hla' : fabric.link_a.length = fabric.param_a.val * fabric.param_b.val := by
                      rw [← hcb_u]; exact congrArg UScalar.val hla
                    have hlb' : fabric.link_b.length = fabric.param_a.val * fabric.param_b.val := by
                      rw [← hcb_u]; exact congrArg UScalar.val hlb
                    have hce : alloc.vec.Vec.is_empty fabric.link_c = ok (decide (fabric.link_c.val = [])) := by
                      simp [alloc.vec.Vec.is_empty]
                    have hde : alloc.vec.Vec.is_empty fabric.link_d = ok (decide (fabric.link_d.val = [])) := by
                      simp [alloc.vec.Vec.is_empty]
                    rw [hce, bind_ok] at hok
                    split at hok
                    · rename_i hlc0
                      rw [hde] at hok
                      simp only [ok.injEq, decide_eq_true_eq] at hok hlc0
                      have hlc_len : fabric.link_c.length = 0 := by simp [alloc.vec.Vec.length, hlc0]
                      have hld_len : fabric.link_d.length = 0 := by simp [alloc.vec.Vec.length, hok]
                      refine ⟨hup, hdn, ?_, ha1, hb1, hcap, hla', hlb', hlc_len, hld_len⟩
                      unfold fabricOf SpraySpec.Fabric.valid; dsimp only; exact ⟨ha1, hb1⟩
                    · simp at hok
                  · simp at hok
                · simp at hok

/-- `validate::spray::validate_flow_spray_state` unconditionally refuses every routed
Go-Back-N RoCE queue pair (`is_roce_gbn = true`), enforcing the R25/R26 selective-recovery
transport boundary (`SpraySpec.transportAllowedForSpray .roceGoBackN = false`). -/
theorem validate_flow_spray_state_refuses_gbn
    (config : spray.SprayConfig) (fabric : spray.SprayFabric)
    (sf : spray.SprayFlowState) (min_pending_time_ns : Option U64) :
    validate.spray.validate_flow_spray_state config fabric sf false true min_pending_time_ns =
      ok false := by
  unfold validate.spray.validate_flow_spray_state
  cases sf.routed <;> rfl

/-- Soundness of `validate::spray::validate_flow_spray_state`: accepted flows satisfy the
transport boundary, host leaf bounds, non-zero candidate path count, and mode-matched
feedback state validation. -/
theorem validate_flow_spray_state_sound
    (config : spray.SprayConfig) (fabric : spray.SprayFabric)
    (sf : spray.SprayFlowState) (route_is_empty is_roce_gbn : Bool)
    (min_pending_time_ns : Option U64)
    (hp : ParamsMatch fabric.kind fabric.param_a fabric.param_b)
    (hok : validate.spray.validate_flow_spray_state config fabric sf route_is_empty is_roce_gbn
      min_pending_time_ns = ok true) :
    match route_is_empty with
    | true => sf.routed = false ∧ sf.send_ordinal = 0#u64 ∧ sf.feedback = none
    | false =>
        sf.routed = true ∧ is_roce_gbn = false ∧
        ∃ (hs : sf.src_slot.val < fabric.host_switch.length)
          (hd : sf.dst_slot.val < fabric.host_switch.length),
          1 ≤ (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).candidateCount
            (fabric.host_switch.val[sf.src_slot.val]'hs).val
            (fabric.host_switch.val[sf.dst_slot.val]'hd).val ∧
          match config.mode with
          | .Feedback =>
              ∃ fb, sf.feedback = some fb ∧
                spray.feedback_fifo_valid fb config.entropy_count config.hold_ns min_pending_time_ns = ok true
          | _ => sf.feedback = none := by
  unfold validate.spray.validate_flow_spray_state at hok
  cases route_is_empty with
  | true =>
    simp only [↓reduceIte] at hok
    cases hr : sf.routed <;> simp [hr] at hok
    split at hok
    · rename_i hord
      simp only [ok.injEq] at hok
      cases hfb : sf.feedback <;> simp [hfb] at hok
      exact ⟨rfl, hord, rfl⟩
    · simp at hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    cases hr : sf.routed <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hok
    · simp at hok
    · cases is_roce_gbn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [lift, bind_ok] at hok
        split at hok
        · simp at hok
        · rename_i hns
          split at hok
          · simp at hok
          · rename_i hnd
            have hs : sf.src_slot.val < fabric.host_switch.length := by
              have : ¬ fabric.host_switch.length ≤ (UScalar.cast .Usize sf.src_slot).val := hns
              rw [u32_to_usize_val] at this; omega
            have hd : sf.dst_slot.val < fabric.host_switch.length := by
              have : ¬ fabric.host_switch.length ≤ (UScalar.cast .Usize sf.dst_slot).val := hnd
              rw [u32_to_usize_val] at this; omega
            obtain ⟨src_sw, hsrc_sw, vsrc_sw⟩ :=
              success (alloc.vec.Vec.index_usize_spec fabric.host_switch (UScalar.cast .Usize sf.src_slot)
                (by rw [u32_to_usize_val]; exact hs))
            obtain ⟨dst_sw, hdst_sw, vdst_sw⟩ :=
              success (alloc.vec.Vec.index_usize_spec fabric.host_switch (UScalar.cast .Usize sf.dst_slot)
                (by rw [u32_to_usize_val]; exact hd))
            obtain ⟨m, hm, vm⟩ := candidate_count_refines fabric.kind fabric.param_a fabric.param_b src_sw dst_sw hp
            simp only [alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw, hm, bind_ok] at hok
            split at hok
            · simp at hok
            · rename_i hm_ne0
              have hm_pos : 1 ≤ m.val := by
                by_contra hlt
                exact hm_ne0 ((UScalar.eq_equiv _ _).mpr (by simp; omega))
              have hsrc_v : src_sw.val = (fabric.host_switch.val[sf.src_slot.val]'hs).val := by
                rw [vsrc_sw]; simp only [u32_to_usize_val]
              have hdst_v : dst_sw.val = (fabric.host_switch.val[sf.dst_slot.val]'hd).val := by
                rw [vdst_sw]; simp only [u32_to_usize_val]
              have hcnt_pos : 1 ≤ (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).candidateCount
                  (fabric.host_switch.val[sf.src_slot.val]'hs).val
                  (fabric.host_switch.val[sf.dst_slot.val]'hd).val := by
                rw [← hsrc_v, ← hdst_v, ← vm]; exact hm_pos
              refine ⟨rfl, rfl, hs, hd, hcnt_pos, ?_⟩
              cases hmode : config.mode <;> simp only [hmode] at hok ⊢
              · cases hfb : sf.feedback <;> simp [core.option.Option.is_none, hfb] at hok ⊢
              · cases hfb : sf.feedback <;> simp [core.option.Option.is_none, hfb] at hok ⊢
              · cases hfb : sf.feedback <;> simp [core.option.Option.is_none, hfb] at hok ⊢
              · cases hfb : sf.feedback with
                | none => simp [hfb] at hok
                | some fb => simp only [hfb] at hok; exact ⟨fb, rfl, hok⟩
      · simp at hok

/-- `validate::spray::valid_packet_choice` agrees exactly with `SpraySpec.choiceDomain`. -/
theorem valid_packet_choice_iff (cfg : spray.SprayConfig) (m value : U32) :
    ∃ b, validate.spray.valid_packet_choice cfg m value = ok b ∧
      (b = true ↔ value.val < SpraySpec.choiceDomain (cfgToSpec cfg) m.val) := by
  obtain ⟨dom, hdom, vdom⟩ := choice_domain_refines cfg m
  refine ⟨decide (value < dom), ?_, ?_⟩
  · unfold validate.spray.valid_packet_choice; simp only [hdom, bind_ok]
  · simp only [decide_eq_true_eq, ← vdom]; rfl

private theorem packet_choices_sorted_loop_sound (choices : Slice spray.SprayPacketChoice) :
    ∀ (n : Nat) (i : Usize),
      1 ≤ i.val →
      i.val ≤ choices.val.length →
      choices.val.length - i.val = n →
      validate.spray.packet_choices_sorted_loop choices true i = ok true →
      ∀ k (_hk1 : i.val ≤ k) (hk2 : k < choices.val.length),
        (choices.val[k - 1]'(by omega)).payload.val < (choices.val[k]'hk2).payload.val := by
  intro n
  induction n with
  | zero =>
    intro i _ hi hsub _ k _hk1 hk2; omega
  | succ n ih =>
    intro i hi1 hi2 hsub hrun k hk1 hk2
    rw [validate.spray.packet_choices_sorted_loop.eq_def] at hrun
    have hi_lt : i.val < choices.val.length := by omega
    have hi_lt' : i < Slice.len choices := hi_lt
    obtain ⟨im1, him1, vim1, _⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by
      rw [show (1#usize).val = 1 by simp]; exact hi1))
    have vim1' : im1.val = i.val - 1 := by rw [vim1, show (1#usize).val = 1 by simp]
    obtain ⟨s0, hs0, vs0⟩ := success (Slice.index_usize_spec choices im1 (by simp [Slice.length]; omega))
    obtain ⟨s1, hs1, vs1⟩ := success (Slice.index_usize_spec choices i (by simp [Slice.length]; exact hi_lt))
    simp only [↓reduceIte, hi_lt', him1, hs0, hs1, bind_ok] at hrun
    split at hrun
    · rw [validate.spray.packet_choices_sorted_loop.eq_def] at hrun; simp at hrun
    · rename_i hnot_ge
      have hlt_p : s0.payload.val < s1.payload.val := Nat.lt_of_not_ge hnot_ge
      have hi_inc : i.val + 1 ≤ Usize.max := by
        have := choices.property; scalar_tac
      obtain ⟨i1, hi1', vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
        rw [show (1#usize).val = 1 by simp]; exact hi_inc))
      have vi1' : i1.val = i.val + 1 := by rw [vi1, show (1#usize).val = 1 by simp]
      simp only [hi1', bind_ok] at hrun
      by_cases hkeq : k = i.val
      · subst hkeq
        rw [vs0, vs1] at hlt_p
        simpa only [vim1'] using hlt_p
      · exact ih i1 (by omega) (by omega) (by omega) hrun k (by omega) hk2

/-- `validate::spray::packet_choices_sorted` ensures strictly increasing payload IDs. -/
theorem packet_choices_sorted_sound (choices : Slice spray.SprayPacketChoice)
    (hok : validate.spray.packet_choices_sorted choices = ok true) :
    ∀ i j (hi : i < choices.val.length) (hj : j < choices.val.length), i < j →
      (choices.val[i]'hi).payload.val < (choices.val[j]'hj).payload.val := by
  by_cases hlen : choices.val.length ≤ 1
  · intro i j hi hj hlt; omega
  · have hadj : ∀ k (hk1 : 1 ≤ k) (hk2 : k < choices.val.length),
        (choices.val[k - 1]'(by omega)).payload.val < (choices.val[k]'hk2).payload.val :=
      packet_choices_sorted_loop_sound choices (choices.val.length - 1) 1#usize
        (by simp) (by simp; omega) (by simp) hok
    intro i j hi hj hlt
    induction j with
    | zero => omega
    | succ m ih =>
      have hstep := hadj (m + 1) (by omega) hj
      by_cases him : i = m
      · subst him; exact hstep
      · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

private theorem lookup_packet_choice_loop_spec
    (choices : Slice spray.SprayPacketChoice) (payload : event.PayloadId)
    (hsorted : ∀ i j (hi : i < choices.val.length) (hj : j < choices.val.length), i < j →
      (choices.val[i]'hi).payload.val < (choices.val[j]'hj).payload.val) :
    ∀ (n : Nat) (lo hi : Usize),
      lo.val ≤ hi.val →
      hi.val ≤ choices.val.length →
      hi.val - lo.val = n →
      ∃ res,
        validate.spray.lookup_packet_choice_loop choices payload lo hi none = ok res ∧
        ∀ v, res = some v ↔
          ∃ (i : Nat) (hi_i : i < choices.val.length), lo.val ≤ i ∧ i < hi.val ∧
            (choices.val[i]'hi_i).payload = payload ∧ (choices.val[i]'hi_i).value = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hle hhi hsub
    rw [validate.spray.lookup_packet_choice_loop.eq_def]
    by_cases hlt : lo.val < hi.val
    · have hlt' : lo < hi := hlt
      obtain ⟨diff, hdiff, vdiff, _⟩ := success (Usize.sub_spec (x := hi) (y := lo) hle)
      obtain ⟨half, hhalf, vhalf⟩ := success (Usize.div_spec diff (y := 2#usize) (by simp))
      have vhalf' : half.val = (hi.val - lo.val) / 2 := by
        rw [vhalf, vdiff, show (2#usize).val = 2 by simp]
      have hmid_le : lo.val + half.val ≤ Usize.max := by
        have h1 : hi.val ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨mid, hmid, vmid⟩ := success (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_lt : mid.val < hi.val := by omega
      have hmid_len : mid.val < choices.val.length := by omega
      obtain ⟨spc, hspc, vspc⟩ := success (Slice.index_usize_spec choices mid hmid_len)
      by_cases heq : spc.payload = payload
      · have hdone : validate.spray.lookup_packet_choice_loop choices payload lo hi (some spc.value) =
            ok (some spc.value) := by
          rw [validate.spray.lookup_packet_choice_loop.eq_def]; simp [core.option.Option.is_none]
        refine ⟨some spc.value, ?_, ?_⟩
        · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hlt', hdiff, hhalf, hmid, hspc, heq,
            bind_ok, hdone]
        · intro v
          simp only [Option.some.injEq]
          constructor
          · intro hv; subst hv
            exact ⟨mid.val, hmid_len, by omega, hmid_lt, vspc ▸ heq, congrArg spray.SprayPacketChoice.value vspc.symm⟩
          · intro ⟨i, hi_i, _, _, hp_i, hv_i⟩
            have hi_eq : i = mid.val := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with h1 | h2
              · have := hsorted i mid.val hi_i hmid_len h1
                rw [hp_i, ← vspc, heq] at this; omega
              · have := hsorted mid.val i hmid_len hi_i h2
                rw [hp_i, ← vspc, heq] at this; omega
            subst hi_eq
            rw [← hv_i, vspc]
      · by_cases hplt : spc.payload.val < payload.val
        · have hplt' : spc.payload < payload := hplt
          have hmid1_le : mid.val + 1 ≤ Usize.max := by
            have h1 : hi.val ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨lo1, hlo1, vlo1⟩ := success (Usize.add_spec (x := mid) (y := 1#usize) (by
            rw [show (1#usize).val = 1 by simp]; exact hmid1_le))
          have vlo1' : lo1.val = mid.val + 1 := by rw [vlo1, show (1#usize).val = 1 by simp]
          obtain ⟨res, hrec, hspec⟩ := ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) hhi rfl
          refine ⟨res, ?_, ?_⟩
          · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hlt', hdiff, hhalf, hmid, hspc,
              heq, hplt', hlo1, bind_ok, hrec]
          · intro v
            rw [hspec v]
            constructor
            · intro ⟨i, hi_i, h1, h2, hp_i, hv_i⟩; exact ⟨i, hi_i, by omega, h2, hp_i, hv_i⟩
            · intro ⟨i, hi_i, h1, h2, hp_i, hv_i⟩
              have hi_gt : mid.val < i := by
                by_contra hle_i
                have : i ≤ mid.val := by omega
                rcases Nat.eq_or_lt_of_le this with rfl | hlt_i
                · exact heq (vspc ▸ hp_i)
                · have := hsorted i mid.val hi_i hmid_len hlt_i
                  rw [hp_i, ← vspc] at this; omega
              exact ⟨i, hi_i, by omega, h2, hp_i, hv_i⟩
        · have hnot_lt : ¬ spc.payload < payload := hplt
          have hpgt : payload.val < spc.payload.val := by
            have hne : spc.payload.val ≠ payload.val := fun h => heq ((UScalar.eq_equiv _ _).mpr h)
            omega
          obtain ⟨res, hrec, hspec⟩ := ih (mid.val - lo.val) (by omega) lo mid (by omega) (by omega) rfl
          refine ⟨res, ?_, ?_⟩
          · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hlt', hdiff, hhalf, hmid, hspc,
              heq, hnot_lt, bind_ok, hrec]
          · intro v
            rw [hspec v]
            constructor
            · intro ⟨i, hi_i, h1, h2, hp_i, hv_i⟩; exact ⟨i, hi_i, h1, by omega, hp_i, hv_i⟩
            · intro ⟨i, hi_i, h1, h2, hp_i, hv_i⟩
              have hi_lt : i < mid.val := by
                by_contra hge_i
                have : mid.val ≤ i := by omega
                rcases Nat.eq_or_lt_of_le this with rfl | hlt_i
                · exact heq (vspc ▸ hp_i)
                · have := hsorted mid.val i hmid_len hi_i hlt_i
                  rw [hp_i, ← vspc] at this; omega
              exact ⟨i, hi_i, h1, hi_lt, hp_i, hv_i⟩
    · have hnot_lt : ¬ lo < hi := hlt
      refine ⟨none, by simp [core.option.Option.is_none, hnot_lt], ?_⟩
      intro v; simp only [reduceCtorEq, false_iff]
      intro ⟨i, _, h1, h2, _, _⟩; omega

/-- Binary-search exactness of `validate::spray::lookup_packet_choice` on sorted choice tables. -/
theorem lookup_packet_choice_spec
    (choices : Slice spray.SprayPacketChoice) (payload : event.PayloadId)
    (hsorted : validate.spray.packet_choices_sorted choices = ok true) :
    ∃ res,
      validate.spray.lookup_packet_choice choices payload = ok res ∧
      ∀ v, res = some v ↔
        ∃ (i : Nat) (hi : i < choices.val.length),
          (choices.val[i]'hi).payload = payload ∧ (choices.val[i]'hi).value = v := by
  obtain ⟨res, hrun, hspec⟩ :=
    lookup_packet_choice_loop_spec choices payload (packet_choices_sorted_sound choices hsorted)
      choices.val.length 0#usize (Slice.len choices) (by simp) (by simp) (by simp)
  refine ⟨res, by unfold validate.spray.lookup_packet_choice; exact hrun, ?_⟩
  intro v
  rw [hspec v]
  constructor
  · intro ⟨i, hi, _, _, hp, hv⟩; exact ⟨i, hi, hp, hv⟩
  · intro ⟨i, hi, hp, hv⟩
    exact ⟨i, hi, by simp, by simpa using hi, hp, hv⟩

end SprayProof
