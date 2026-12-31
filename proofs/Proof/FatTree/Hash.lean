import Proof.FatTree.Mix

/-! The shipped flow seed is the specification's semantic hash. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RustEndpoints.scenario.compile FatTreeSpec

@[simp] theorem tag_explicit : tag "EXPLICIT" = 4996832075144448340 := by decide
@[simp] theorem tag_member : tag "SET_MEMB" = 6000294846836067650 := by decide
@[simp] theorem tag_stage : tag "COLLECTI" = 4850179214164579401 := by decide
@[simp] theorem tag_compute : tag "COMPUTE" = 4850180331125622016 := by decide
@[simp] theorem tag_bytes : tag "BYTES" = 4780945136152477696 := by decide
@[simp] theorem tag_duration : tag "DURATION" = 4923932208139947854 := by decide
@[simp] theorem tag_sack : tag "TCP_SACK" = 6071785092974461771 := by decide
@[simp] theorem tag_reno : tag "TPC_RENO" = 6075429974004026959 := by decide
@[simp] theorem tag_cubic : tag "TPC_CUBI" = 6075429973753414217 := by decide
@[simp] theorem tag_dctcp : tag "TPC_DCTC" = 6075429973769016387 := by decide
@[simp] theorem tag_bbr : tag "TPC_BBR3" = 6075429973735395891 := by decide
@[simp] theorem tag_roce : tag "ROCE_QP" = 5931033199501201408 := by decide
@[simp] theorem tag_selectiv : tag "SELECTIV" = 6000285938907105622 := by decide
@[simp] theorem tag_line : tag "NOCCLINE" = 5642802814440263237 := by decide
@[simp] theorem tag_plb : tag "PLB_CFG" = 5786072598182250240 := by decide
@[simp] theorem tag_swift : tag "SWIFT_CC" = 6005349194533913411 := by decide
@[simp] theorem tag_hpcc : tag "HPCCINT" = 5210738725139403776 := by decide
@[simp] theorem tag_nscc : tag "NSCC_CC" = 5643928714665476864 := by decide
@[simp] theorem tag_falcon : tag "FALCON" = 5062411308118179840 := by decide
@[simp] theorem tag_offset : tag "PAIR_OFF" = 5782984014655604294 := by decide
@[simp] theorem tag_next : tag "PAIR_RAC" = 5782984014655799619 := by decide
@[simp] theorem tag_ecmp : tag "ECMP_HAS" = 4990917819647934803 := by decide
@[simp] theorem iv_eq : iv = 7640891576956012809 := rfl
@[simp] theorem bit_eq (b : Bool) : bit b = b.toNat := by cases b <;> rfl
theorem cast32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac
theorem cast8 (x : U8) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac
theorem bool64 (b : Bool) : (core.convert.num.FromU64Bool.from b).val = b.toNat := by
  cases b <;> rfl
@[simp] theorem lit64 (x : Nat) (h) : (U64.ofNat x h).val = x := by
  simp [U64.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem dcqcn_words (d : DcqcnTrafficKey) :
    ∃ a, DcqcnTrafficKey.seed_words d = ok a ∧ (Array.to_slice a).val.map (·.val) =
      (dcqcnOf d).words := by
  simp only [DcqcnTrafficKey.seed_words, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp [Array.to_slice, Array.make, dcqcnOf, Dcqcn.words, UScalar.cast_val_eq,
    UScalar.cast_fromBool_val_eq]
  constructor <;> scalar_tac

theorem swift_words (s : SwiftTrafficKey) :
    ∃ a, SwiftTrafficKey.seed_words s = ok a ∧ a.val.map (·.val) =
      Swift.words { swiftOf s with plb := none } := by
  simp only [SwiftTrafficKey.seed_words, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp [Array.make, swiftOf, Swift.words, labelWords, cast32, cast8]

/-- The words of a Falcon pair before those of PLB. -/
theorem falcon_words (f : falcon.FalconTrafficKey) :
    ∃ a, falcon.FalconTrafficKey.seed_words f = ok a ∧
      (Array.to_slice a).val.map (·.val) ++ labelWords (swiftOf f.swift).plb =
        tag "FALCON" :: (falconOf f).words := by
  simp only [falcon.FalconTrafficKey.seed_words, SwiftTrafficKey.seed_words, lift, bind_ok]
  cases recovery : f.config.recovery <;>
    simp [Array.index_usize, Array.make, Array.to_slice, falconOf, Falcon.words, swiftOf, Swift.words, labelWords, recovery,
      cast32, cast8]

/-- `mix_plb_seed` absorbs the words of PLB. -/
theorem label_words (state : U64) (s : SwiftTrafficKey) :
    ∃ r, mix_plb_seed state s.plb = ok r ∧ r.val = absorb state.val (labelWords (swiftOf s).plb) := by
  unfold mix_plb_seed
  cases plb : s.plb with
  | none => exact ⟨_, rfl, by simp [swiftOf, plb, labelWords, absorb_nil]⟩
  | some p =>
    simp only [lift, bind_ok, mix_words_eq]
    refine ⟨_, rfl, ?_⟩
    simp [wordsW_val, swiftOf, plb, labelWords, Array.to_slice, Array.make, cast32]

/-- `mix_traffic_seed` absorbs the traffic's words, with its RoCE ordinal resolved in `rs`. -/
theorem traffic_val (state : U64) (t : TrafficKey) (rs : Slice RoceTrafficKey) (T : Traffic)
    (h : trafficOf rs.val t = some T) :
    ∃ r, mix_traffic_seed state t rs = ok r ∧ r.val = absorb state.val T.words := by
  obtain ⟨delay, interval, size, term, kind⟩ := t
  simp only [trafficOf, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  rcases kind with _ | ⟨ta, sack⟩ | i
  · simp only [kindOf, Option.some.injEq] at hk
    subst hk
    cases term <;>
    · simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [Traffic.words, terminationOf, mixW_val, UScalar.val_xor, List.cons_append,
        List.nil_append, absorb_cons, List.append_nil, absorb_nil, lit64, tag_bytes, tag_duration]
  · cases ta <;> cases sack <;> simp only [kindOf, Option.some.injEq] at hk <;> subst hk <;> cases term <;>
    · simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [Traffic.words, terminationOf, mixW_val, UScalar.val_xor, List.cons_append,
        List.nil_append, absorb_cons, absorb_nil, lit64, tag_bytes, tag_duration,
        tag_reno, tag_cubic, tag_dctcp, tag_bbr, tag_sack, Bool.false_eq_true, ↓reduceIte]
  · simp only [kindOf, Option.map_eq_some_iff, Function.comp_apply] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    have hr : roce_key rs i = ok x := entry_some rs i x hx
    obtain ⟨control, rto, every, nack, dup, ack, window, varw, recovery⟩ := x
    by_cases w : window.val = 0
    · have w' : (window != 0#u64) = false := by simp; scalar_tac
      cases control
      case Falcon f =>
        obtain ⟨a, seed, words⟩ := falcon_words f
        cases plb : f.swift.plb <;> cases recovery <;> cases term
        all_goals
          simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte, seed, mix_words_eq,
            mix_plb_seed, RustEndpoints.core.option.Option.as_ref, plb, w', hr]
          refine ⟨_, rfl, ?_⟩
          simp only [swiftOf, plb, Option.map, labelWords] at words
          simp only [Traffic.words, terminationOf, Roce.words, roceOf, controlOf, recoveryOf, ← words, w, absorb_append,
            mixW_val, wordsW_val, UScalar.val_xor, List.cons_append, List.nil_append, absorb_cons,
            List.append_nil, absorb_nil, lit64, tag_bytes, tag_duration, tag_roce, tag_selectiv, tag_plb,
            Array.to_slice, Array.make, List.map_cons, List.map_nil, bit_eq, cast32, Slice.from_val, Array.from_val,
            ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, core.convert.num.FromU64U16.from_val_eq,
            core.convert.num.FromU64U32.from_val_eq, bool64]
      all_goals try (rename_i swift; cases plb : swift.plb)
      all_goals cases recovery <;> cases term
      all_goals
        simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte, DcqcnTrafficKey.seed_words,
          SwiftTrafficKey.seed_words, mix_words_eq, mix_plb_seed, RustEndpoints.core.option.Option.as_ref, *, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        simp only [Traffic.words, terminationOf, Roce.words, roceOf, controlOf, recoveryOf,
          mixW_val, wordsW_val, UScalar.val_xor, List.cons_append, List.nil_append, absorb_cons,
          List.append_nil, absorb_nil, lit64, tag_bytes, tag_duration, tag_roce, tag_selectiv,
          tag_line, tag_swift, tag_plb, Option.map, *, tag_hpcc, tag_nscc, Nscc.words, nsccOf, Dcqcn.words, dcqcnOf, Swift.words, labelWords, swiftOf, Hpcc.words, hpccOf, Array.to_slice, Array.make, List.map_cons, List.map_nil,
          bit_eq, UScalar.cast_fromBool_val_eq, cast32, cast8, Slice.from_val, Array.from_val,
          ne_eq, not_true_eq_false, ↓reduceIte, core.convert.num.FromU64U8.from_val_eq,
          core.convert.num.FromU64U16.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
          bool64]
    · have w' : (window != 0#u64) = true := by simp; scalar_tac
      cases control
      case Falcon f =>
        obtain ⟨a, seed, words⟩ := falcon_words f
        cases plb : f.swift.plb <;> cases recovery <;> cases term
        all_goals
          simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte, seed, mix_words_eq,
            mix_plb_seed, RustEndpoints.core.option.Option.as_ref, plb, w', hr]
          refine ⟨_, rfl, ?_⟩
          simp only [swiftOf, plb, Option.map, labelWords] at words
          simp only [Traffic.words, terminationOf, Roce.words, roceOf, controlOf, recoveryOf, ← words, w, absorb_append,
            mixW_val, wordsW_val, UScalar.val_xor, List.cons_append, List.nil_append, absorb_cons,
            List.append_nil, absorb_nil, lit64, tag_bytes, tag_duration, tag_roce, tag_selectiv, tag_plb,
            Array.to_slice, Array.make, List.map_cons, List.map_nil, bit_eq, cast32, Slice.from_val, Array.from_val,
            ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, core.convert.num.FromU64U16.from_val_eq,
            core.convert.num.FromU64U32.from_val_eq, bool64]
      all_goals try (rename_i swift; cases plb : swift.plb)
      all_goals cases recovery <;> cases term
      all_goals
        simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte, DcqcnTrafficKey.seed_words,
          SwiftTrafficKey.seed_words, mix_words_eq, mix_plb_seed, RustEndpoints.core.option.Option.as_ref, *, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        simp only [Traffic.words, terminationOf, Roce.words, roceOf, controlOf, recoveryOf,
          mixW_val, wordsW_val, UScalar.val_xor, List.cons_append, List.nil_append, absorb_cons,
          List.append_nil, absorb_nil, lit64, tag_bytes, tag_duration, tag_roce, tag_selectiv,
          tag_line, tag_swift, tag_plb, Option.map, *, tag_hpcc, tag_nscc, Nscc.words, nsccOf, Dcqcn.words, dcqcnOf, Swift.words, labelWords, swiftOf, Hpcc.words, hpccOf, Array.to_slice, Array.make, List.map_cons, List.map_nil,
          bit_eq, UScalar.cast_fromBool_val_eq, cast32, cast8, Slice.from_val, Array.from_val,
          ne_eq, not_false_eq_true, ↓reduceIte, core.convert.num.FromU64U8.from_val_eq,
          core.convert.num.FromU64U16.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
          bool64]

/-- A RoCE ordinal outside its table panics. -/
theorem traffic_fail (state : U64) (t : TrafficKey) (rs : Slice RoceTrafficKey)
    (h : trafficOf rs.val t = none) : ∀ r, mix_traffic_seed state t rs ≠ ok r := by
  intro r
  obtain ⟨delay, interval, size, term, kind⟩ := t
  simp only [trafficOf, Option.map_eq_none_iff] at h
  rcases kind with _ | ⟨ta, sack⟩ | i
  · simp [kindOf] at h
  · cases ta <;> simp [kindOf] at h
  · simp only [kindOf, Option.map_eq_none_iff] at h
    have := entry_none rs i h
    cases term <;> simp only [mix_traffic_seed, lift, bind_ok, uncurry, mix_seed_eq, Bool.false_eq_true, ↓reduceIte, roce_key] <;>
      cases e : entry rs i <;> simp_all

/-- The traffic's absorbed state as a word. -/
def trafficW (t : TrafficKey) (rs : Slice RoceTrafficKey) (T : Traffic)
    (h : trafficOf rs.val t = some T) (state : U64) : U64 :=
  UScalar.ofNatCore (absorb state.val T.words) (by
    obtain ⟨r, _, rv⟩ := traffic_val state t rs T h
    rw [← rv]
    exact r.hBounds)

@[simp] theorem trafficW_val (t : TrafficKey) (rs : Slice RoceTrafficKey) (T : Traffic)
    (h : trafficOf rs.val t = some T) (state : U64) :
    (trafficW t rs T h state).val = absorb state.val T.words :=
  UScalar.ofNatCore_val_eq _

theorem traffic_eq (t : TrafficKey) (rs : Slice RoceTrafficKey) (T : Traffic)
    (h : trafficOf rs.val t = some T) (state : U64) :
    mix_traffic_seed state t rs = ok (trafficW t rs T h state) := by
  obtain ⟨r, hr, rv⟩ := traffic_val state t rs T h
  rw [hr]
  congr 1
  exact UScalar.eq_equiv _ _ |>.mpr (by rw [rv, trafficW_val])

theorem channel_shift (c : U32) :
    ∃ z, core.convert.num.FromU64U32.from c <<< 32#i32 = ok z ∧ z.val = c.val * 2 ^ 32 := by
  obtain ⟨z, hz, zv, _⟩ := success (U64.ShiftLeft_IScalar_spec (core.convert.num.FromU64U32.from c)
    32#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [zv, core.convert.num.FromU64U32.from_val_eq, Nat.shiftLeft_eq]
  have : c.val < 2 ^ 32 := by scalar_tac
  have thirty_two : (32#i32).toNat = 32 := by decide
  rw [thirty_two, U64.size, Nat.mod_eq_of_lt (by simp [U64.numBits]; omega)]

theorem priority_val (p : U8) : (core.convert.num.FromU64U8.from p).val = p.val :=
  core.convert.num.FromU64U8.from_val_eq p

/-- The shipped seed of every key that crosses the fabric is the specification's seed of its
resolved key. -/
theorem seed_val {C : Type} (CI : ComputeNames C) (computes : C) (seed : U64) (key : FlowKey)
    (cs : Slice CollectiveKey) (rs : Slice RoceTrafficKey) (K : Key)
    (h : keyOf cs.val rs.val key = some K) :
    ∃ r, generator_seed CI seed key cs computes rs = ok r ∧ r.val = K.seed seed.val := by
  cases key with
  | Explicit e dup =>
    simp only [keyOf, Option.map_eq_some_iff] at h
    obtain ⟨T, hT, rfl⟩ := h
    by_cases hp : e.priority.val = 0
    · have hp' : (e.priority != 0#u8) = false := by simp; scalar_tac
      simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', Bool.false_eq_true, ↓reduceIte,
        traffic_eq _ _ T hT]
      refine ⟨_, rfl, ?_⟩
      simp only [Key.seed, Key.words, priorityWords, hp, ne_eq, not_true_eq_false, ↓reduceIte,
        absorb_append, absorb_cons, absorb_nil, mixW_val, trafficW_val, UScalar.val_xor, lit64,
        iv_eq, tag_explicit]
    · have hp' : (e.priority != 0#u8) = true := by simp; scalar_tac
      simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', ↓reduceIte, traffic_eq _ _ T hT]
      refine ⟨_, rfl, ?_⟩
      simp only [Key.seed, Key.words, priorityWords, hp, ne_eq, not_false_eq_true, ↓reduceIte,
        absorb_append, absorb_cons, absorb_nil, mixW_val, trafficW_val, UScalar.val_xor, lit64,
        iv_eq, tag_explicit, priority_val]
  | SetMember s dup m src dst =>
    simp only [keyOf, Option.map_eq_some_iff] at h
    obtain ⟨T, hT, rfl⟩ := h
    by_cases hp : s.priority.val = 0
    · have hp' : (s.priority != 0#u8) = false := by simp; scalar_tac
      cases hq : s.pairing <;>
      · simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', Bool.false_eq_true, ↓reduceIte,
          traffic_eq _ _ T hT, hq, mix_words_eq]
        refine ⟨_, rfl, ?_⟩
        simp only [Key.seed, Key.words, priorityWords, hp, ne_eq, not_true_eq_false, ↓reduceIte,
          absorb_append, absorb_cons, absorb_nil, mixW_val, trafficW_val, wordsW_val,
          UScalar.val_xor, lit64, iv_eq, tag_member, tag_offset, tag_next, pairingOf, hq,
          Pairing.words, Slice.from_val, Array.from_val, Array.to_slice, Array.make, List.map_cons,
          List.map_nil]
    · have hp' : (s.priority != 0#u8) = true := by simp; scalar_tac
      cases hq : s.pairing <;>
      · simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', ↓reduceIte,
          traffic_eq _ _ T hT, hq, mix_words_eq]
        refine ⟨_, rfl, ?_⟩
        simp only [Key.seed, Key.words, priorityWords, hp, ne_eq, not_false_eq_true, ↓reduceIte,
          absorb_append, absorb_cons, absorb_nil, mixW_val, trafficW_val, wordsW_val,
          UScalar.val_xor, lit64, iv_eq, tag_member, tag_offset, tag_next, pairingOf, hq,
          Pairing.words, Slice.from_val, Array.from_val, Array.to_slice, Array.make, List.map_cons,
          List.map_nil, priority_val]
  | CollectiveStage c dup stage =>
    obtain ⟨phase, channel, rank, step, fields⟩ : ∃ p c r s,
        CollectiveProof.positionWords stage = (p, c, r, s) :=
      by cases h : CollectiveProof.positionWords stage; exact ⟨_, _, _, _, rfl⟩
    simp only [keyOf, fields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, T, hT, rfl⟩ := h
    have he : entry cs c = ok k := entry_some cs c k hk
    by_cases hc : channel.val = 0
    · have hc' : (channel != 0#u32) = false := by simp; scalar_tac
      simp only [generator_seed, lift, bind_ok, CollectiveProof.seed_fields_spec,
        fields, uncurry_apply_pair, mix_seed_eq, he, hc', Bool.false_eq_true,
        ↓reduceIte, traffic_eq _ _ T hT]
      refine ⟨_, rfl, ?_⟩
      simp only [Key.seed, Key.words, hc, ne_eq, not_true_eq_false, ↓reduceIte,
        absorb_cons, mixW_val, trafficW_val, UScalar.val_xor, lit64,
        iv_eq, tag_stage, priority_val, core.convert.num.FromU64U32.from_val_eq, List.nil_append,
        List.cons_append]
    · have hc' : (channel != 0#u32) = true := by simp; scalar_tac
      obtain ⟨z, hz, zv⟩ := channel_shift channel
      simp only [generator_seed, lift, bind_ok, CollectiveProof.seed_fields_spec,
        fields, uncurry_apply_pair, mix_seed_eq, he, hc', ↓reduceIte, hz,
        traffic_eq _ _ T hT]
      refine ⟨_, rfl, ?_⟩
      simp only [Key.seed, Key.words, hc, ne_eq, not_false_eq_true, ↓reduceIte,
        absorb_cons, mixW_val, trafficW_val, UScalar.val_xor, lit64,
        iv_eq, tag_stage, priority_val, core.convert.num.FromU64U32.from_val_eq, zv,
        List.cons_append, List.nil_append]
  | ComputeStage c rank => simp [keyOf] at h

theorem bind_not_ok {α β : Type} {m : Result α} (h : ∀ x, m ≠ ok x) (f : α → Result β) (r : β) :
    (m >>= f) ≠ ok r := by
  intro heq
  cases m with
  | ret x => exact h x rfl
  | vis => simp at heq
  | div => simp at heq

/-- A key with an ordinal outside its table panics: the seed is defined exactly where the
specification's key is. -/
theorem seed_fail {C : Type} (CI : ComputeNames C) (computes : C) (seed : U64) (key : FlowKey)
    (cs : Slice CollectiveKey) (rs : Slice RoceTrafficKey) (h : keyOf cs.val rs.val key = none)
    (routed : ∀ c rank, key ≠ .ComputeStage c rank) :
    ∀ r, generator_seed CI seed key cs computes rs ≠ ok r := by
  intro r
  cases key with
  | Explicit e dup =>
    simp only [keyOf, Option.map_eq_none_iff] at h
    have fails := fun st => traffic_fail st e.traffic rs h
    by_cases hp : e.priority.val = 0
    · have hp' : (e.priority != 0#u8) = false := by simp; scalar_tac
      simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', Bool.false_eq_true, ↓reduceIte]
      exact bind_not_ok (fails _) _ _
    · have hp' : (e.priority != 0#u8) = true := by simp; scalar_tac
      simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', ↓reduceIte]
      exact bind_not_ok (fails _) _ _
  | SetMember s dup m src dst =>
    simp only [keyOf, Option.map_eq_none_iff] at h
    have fails := fun st => traffic_fail st s.traffic rs h
    by_cases hp : s.priority.val = 0
    · have hp' : (s.priority != 0#u8) = false := by simp; scalar_tac
      cases hq : s.pairing <;>
      · simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', Bool.false_eq_true, ↓reduceIte,
          hq]
        exact bind_not_ok (fails _) _ _
    · have hp' : (s.priority != 0#u8) = true := by simp; scalar_tac
      cases hq : s.pairing <;>
      · simp only [generator_seed, lift, bind_ok, mix_seed_eq, hp', ↓reduceIte, hq]
        exact bind_not_ok (fails _) _ _
  | CollectiveStage c dup stage =>
    obtain ⟨phase, channel, rank, step, fields⟩ : ∃ p c r s,
        CollectiveProof.positionWords stage = (p, c, r, s) :=
      by cases h : CollectiveProof.positionWords stage; exact ⟨_, _, _, _, rfl⟩
    simp only [keyOf, fields, Option.bind_eq_none_iff, Option.map_eq_none_iff] at h
    cases hk : cs.val[c.val]? with
    | none =>
      simp only [generator_seed, lift, bind_ok, mix_seed_eq]
      exact bind_not_ok (entry_none cs c hk) _ _
    | some k =>
      have he : entry cs c = ok k := entry_some cs c k hk
      have fails := fun st => traffic_fail st k.traffic rs (h k hk)
      by_cases hc : channel.val = 0
      · have hc' : (channel != 0#u32) = false := by simp; scalar_tac
        simp only [generator_seed, lift, bind_ok, CollectiveProof.seed_fields_spec,
        fields, uncurry_apply_pair, mix_seed_eq, he, hc', Bool.false_eq_true,
          ↓reduceIte]
        exact fails _ _
      · have hc' : (channel != 0#u32) = true := by simp; scalar_tac
        obtain ⟨z, hz, _⟩ := channel_shift channel
        simp only [generator_seed, lift, bind_ok, CollectiveProof.seed_fields_spec,
        fields, uncurry_apply_pair, mix_seed_eq, he, hc', ↓reduceIte, hz]
        exact fails _ _
  | ComputeStage c rank => exact absurd rfl (routed c rank)

/-- The ECMP hash of a flow that crosses the fabric: the shipped seed under the ECMP-tagged image
seed is the specification's hash of its resolved key. -/
theorem hash_val {C : Type} (CI : ComputeNames C) (computes : C) (seed : U64) (key : FlowKey)
    (cs : Slice CollectiveKey) (rs : Slice RoceTrafficKey) (K : Key)
    (h : keyOf cs.val rs.val key = some K) :
    ∃ r, generator_seed CI (seed ^^^ 4990917819647934803#u64) key cs computes rs = ok r ∧
      r.val = K.hash seed.val := by
  obtain ⟨r, hr, rv⟩ := seed_val CI computes _ key cs rs K h
  exact ⟨r, hr, by rw [rv, Key.hash, UScalar.val_xor, lit64, tag_ecmp]⟩

/-- A compute stage's seed absorbs its name's bytes, duration and rank, read through the compute
table's contract. -/
theorem compute_seed_val {C : Type} (CI : ComputeNames C) (computes : C) (seed : U64) (c : U64)
    (rank : U32) (cs : Slice CollectiveKey) (rs : Slice RoceTrafficKey) (bytes : Slice U8)
    (duration : U64) (hn : CI.name computes c = ok bytes)
    (hd : CI.duration_ns computes c = ok duration) :
    ∃ r, generator_seed CI seed (.ComputeStage c rank) cs computes rs = ok r ∧
      r.val = (Key.compute (bytes.val.map (·.val)) duration.val rank.val).seed seed.val := by
  obtain ⟨b, hb, bv⟩ := mix_bytes_val (mixW (mixW (seed ^^^ 7640891576956012809#u64) ^^^
    4850180331125622016#u64)) bytes
  simp only [generator_seed, lift, bind_ok, mix_seed_eq, hn, hb, hd]
  refine ⟨_, rfl, ?_⟩
  simp only [Key.seed, Key.words, absorb_append, absorb_cons, absorb_nil, mixW_val, UScalar.val_xor,
    lit64, iv_eq, tag_compute, bv, core.convert.num.FromU64U32.from_val_eq, List.cons_append,
    List.nil_append]

end FatTreeProof
