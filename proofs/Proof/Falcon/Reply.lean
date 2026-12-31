import Proof.Falcon.Timers

/-!
# An ACK or NACK arrives at a Falcon sender
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec

variable {T k : Nat} {s : falcon.FalconSender} {c : Config} {m : FalconSpec.Sender}

theorem sat_sub (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; simp only [UScalar.val, UScalarTy.U64_numBits_eq] at this ⊢; omega)

theorem spec_if {α : Type} {p : Prop} [Decidable p] {a b : Result α} {Q : α → Prop} (isTrue : p → a ⦃ x => Q x ⦄)
    (isFalse : ¬ p → b ⦃ x => Q x ⦄) : (if p then a else b) ⦃ x => Q x ⦄ := by
  split
  · exact isTrue ‹_›
  · exact isFalse ‹_›

/-! ## Bitmaps -/

/-- The bitmap of 128 bits in two words. -/
def bitmapOf (b : Array U64 2#usize) : Nat := (b.val[0]!).val + 2 ^ 64 * (b.val[1]!).val

theorem index_bitmap (b : Array U64 2#usize) :
    Array.index_usize b 0#usize ⦃ x => x = b.val[0]! ⦄ ∧ Array.index_usize b 1#usize ⦃ x => x = b.val[1]! ⦄ := by
  have hl : b.val.length = 2 := by simp
  constructor
  · step as ⟨x, hx⟩; rw [hx]; simp [hl]
  · step as ⟨x, hx⟩; rw [hx]; simp [hl]

theorem bitmap_testBit (b : Array U64 2#usize) (n : Nat) :
    (bitmapOf b).testBit n = if n < 64 then (b.val[0]!).val.testBit n else (b.val[1]!).val.testBit (n - 64) := by
  have h0 : (b.val[0]!).val < 2 ^ 64 := (b.val[0]!).hBounds
  unfold bitmapOf
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h0]

theorem shift_zero {a n : Nat} : a >>> n = 0 ↔ a < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]

theorem bits_fit_spec (b : Array U64 2#usize) (sent : U64) :
    falcon.bits_fit b sent ⦃ r => r = decide (bitmapOf b < 2 ^ sent.val) ⦄ := by
  unfold falcon.bits_fit bitmapOf
  obtain ⟨i0, i1⟩ := index_bitmap b
  have h0 : (b.val[0]!).val < 2 ^ 64 := (b.val[0]!).hBounds
  have h1 : (b.val[1]!).val < 2 ^ 64 := (b.val[1]!).hBounds
  generalize b.val[0]! = lo at i0 h0 ⊢
  generalize b.val[1]! = hi at i1 h1 ⊢
  have hzero : ∀ x : U64, x = 0#u64 ↔ x.val = 0 := fun x => ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  split
  case isTrue hlt =>
    have hlt : sent.val < 64 := hlt
    have hp : 2 ^ sent.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    step with i0 as ⟨x, hx⟩
    obtain ⟨y, hy, yv⟩ := success (U64.ShiftRight_spec (x := x) (y := sent) (by simpa using hlt))
    rw [hy, bind_ok]
    have yz : y = 0#u64 ↔ lo.val < 2 ^ sent.val := by rw [hzero, yv.1, hx, shift_zero]
    split
    case isTrue hz =>
      have hz := yz.mp hz
      step with i1 as ⟨z, hzv⟩
      simp only [decide_eq_decide, hzero, hzv]
      constructor
      · intro h; rw [h]; omega
      · intro h; omega
    case isFalse hz =>
      have hz : ¬ lo.val < 2 ^ sent.val := fun h => hz (yz.mpr h)
      simp only [WP.spec_ok]
      symm; rw [decide_eq_false_iff_not]; omega
  case isFalse hge =>
    have hge : ¬ sent.val < 64 := hge
    have hsplit : 64 ≤ sent.val := by omega
    split
    case isTrue hlt =>
      have hlt : sent.val < 128 := hlt
      step with i1 as ⟨x, hx⟩
      step as ⟨d, hd⟩
      obtain ⟨y, hy, yv⟩ := success (U64.ShiftRight_spec (x := x) (y := d) (by show d.val < 64; omega))
      rw [hy, bind_ok]
      simp only [WP.spec_ok, decide_eq_decide, hzero]
      rw [yv.1, hx, shift_zero]
      have hpow : 2 ^ sent.val = 2 ^ 64 * 2 ^ d.val := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      constructor
      · intro h
        have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this
        omega
      · intro h
        apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 64)
        omega
    case isFalse hge2 =>
      have hge2 : ¬ sent.val < 128 := hge2
      simp only [WP.spec_ok]
      symm; rw [decide_eq_true_eq]
      have : 2 ^ 128 ≤ 2 ^ sent.val := Nat.pow_le_pow_right (by decide) (by omega)
      have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at this
      omega

theorem log2_div {n k : Nat} (h : 2 ^ k ≤ n) : (n / 2 ^ k).log2 + k = n.log2 := by
  have hk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hq : n / 2 ^ k ≠ 0 := by
    intro hz; rw [Nat.div_eq_zero_iff_lt hk] at hz; omega
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hq).mp rfl
  symm
  rw [Nat.log2_eq_iff (by omega)]
  constructor
  · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le hk).mp h1
  · rw [show (n / 2 ^ k).log2 + k + 1 = (n / 2 ^ k).log2 + 1 + k by omega, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul hk).mp h2

/-- One step of the search for the highest bit. -/
theorem highest_bit_loop_spec (word : Nat) (hword : word.log2 < 64) : ∀ (n : Nat) (rest bit : U64) (step : U32), n ≤ 6 →
    step.val = 2 ^ n / 2 → 0 < rest.val → rest.val < 2 ^ (2 ^ n) → bit.val + rest.val.log2 = word.log2 → bit.val < 64 →
    falcon.highest_bit_loop rest bit step ⦃ r => r.val = word.log2 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rest bit step _ hs hpos hlt hinv _
    unfold falcon.highest_bit_loop
    rw [ite_eq_right (show ¬ step > 0#u32 by show ¬ (0#u32).val < step.val; rw [hs]; decide)]
    simp only [WP.spec_ok]
    have : rest.val = 1 := by omega
    rw [this] at hinv
    simpa using hinv
  | succ n ih =>
    intro rest bit step hn hs hpos hlt hinv hbit
    have hs : step.val = 2 ^ n := by rw [hs, Nat.pow_succ]; omega
    have hpn : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hle : 2 ^ n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold falcon.highest_bit_loop
    rw [ite_eq_left (show step > 0#u32 by show (0#u32).val < step.val; rw [hs]; exact hpn)]
    obtain ⟨i, hi, iv⟩ := success (U64.ShiftRight_spec (x := rest) (y := step) (by show step.val < 64; omega))
    rw [hi, bind_ok]
    have iv : i.val = rest.val / 2 ^ 2 ^ n := by rw [iv.1, hs, Nat.shiftRight_eq_div_pow]
    have hhalf : ∀ st : U32, st.val = step.val / 2 → st.val = 2 ^ n / 2 := fun st h => by rw [h, hs]
    have hlog : rest.val.log2 < 64 := (Nat.log2_lt (by omega)).mpr rest.hBounds
    split
    case isTrue hne =>
      have hne : i.val ≠ 0 := by
        intro h0
        have : i = 0#u64 := UScalar.eq_of_val_eq h0
        simp [this] at hne
      have hge : 2 ^ 2 ^ n ≤ rest.val := by
        by_contra hx
        rw [iv, Nat.div_eq_of_lt (by omega)] at hne
        exact hne rfl
      have hl : i.val.log2 + 2 ^ n = rest.val.log2 := by
        rw [iv]; exact log2_div hge
      simp only [lift, bind_ok]
      have hc : (UScalar.cast .U64 step).val = 2 ^ n := by rw [← hs]; simp
      step as ⟨b2, hb2⟩
      step as ⟨st, hst⟩
      apply ih i b2 st (by omega) (hhalf st hst) (by omega)
      · rw [iv]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']; exact hlt
      · omega
      · omega
    case isFalse he =>
      have he : i.val = 0 := by
        by_contra h0
        apply he
        have : i ≠ 0#u64 := fun hx => h0 (by rw [hx]; rfl)
        simpa using this
      simp only [bind_ok]
      step as ⟨st, hst⟩
      apply ih rest bit st (by omega) (hhalf st hst) hpos _ hinv hbit
      rw [iv, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))] at he
      exact he

theorem highest_bit_spec (word : U64) (h : 0 < word.val) : falcon.highest_bit word ⦃ r => r.val = word.val.log2 ⦄ := by
  unfold falcon.highest_bit
  exact highest_bit_loop_spec word.val ((Nat.log2_lt (by omega)).mpr word.hBounds) 6 word 0#u64 32#u32 (by omega) (by decide) h word.hBounds (by simp) (by decide)

theorem log2_high {lo hi : Nat} (h0 : lo < 2 ^ 64) (h1 : 0 < hi) : (lo + 2 ^ 64 * hi).log2 = 64 + hi.log2 := by
  have h2 : (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi := by omega
  have h3 := log2_div (n := lo + 2 ^ 64 * hi) (k := 64) (by omega)
  rw [h2] at h3
  omega

/-- The first PSN that the distance rule does not take. -/
theorem distance_limit_spec (h : Sends T s c k m) (b : Array U64 2#usize) :
    falcon.distance_limit s b ⦃ r => ∀ x, m.base ≤ x → (x < r.val ↔
      bitmapOf b ≠ 0 ∧ x + c.oooThreshold < m.base + (bitmapOf b).log2) ⦄ := by
  unfold falcon.distance_limit
  obtain ⟨i0, i1⟩ := index_bitmap b
  have h0 : (b.val[0]!).val < 2 ^ 64 := (b.val[0]!).hBounds
  have h1 : (b.val[1]!).val < 2 ^ 64 := (b.val[1]!).hBounds
  have hbase := h.window.baseEq
  have hbd := h.window.bound
  have hthr : (UScalar.cast .U64 s.config.ooo_threshold).val = c.oooThreshold := by rw [← h.params.oooThreshold]; simp
  have hzero : ∀ x : U64, (x != 0#u64) = true ↔ 0 < x.val := fun x => by
    rw [bne_iff_ne, Nat.pos_iff_ne_zero]
    exact not_congr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  unfold bitmapOf
  generalize b.val[0]! = lo at i0 h0 ⊢
  generalize b.val[1]! = hi at i1 h1 ⊢
  step with i1 as ⟨x, hx⟩
  subst hx
  split
  case isTrue hne =>
    have hne := (hzero _).mp hne
    have hl : x.val.log2 < 64 := (Nat.log2_lt (by omega)).mpr h1
    step as ⟨a, ha⟩
    step with highest_bit_spec x hne as ⟨g, hg⟩
    step as ⟨e, he⟩
    simp only [lift, bind_ok, WP.spec_ok]
    intro y hy
    rw [sat_sub, hthr, log2_high h0 hne]
    have : (lo.val + 2 ^ 64 * x.val ≠ 0) := by omega
    simp only [this, not_false_eq_true, true_and, ne_eq]
    omega
  case isFalse hne =>
    have hz : x.val = 0 := by
      by_contra hc; exact hne ((hzero x).mpr (by omega))
    rw [hz, Nat.mul_zero, Nat.add_zero]
    step with i0 as ⟨z, hz2⟩
    subst hz2
    split
    case isTrue hne2 =>
      have hne2 := (hzero _).mp hne2
      have hl : z.val.log2 < 64 := (Nat.log2_lt (by omega)).mpr h0
      step with highest_bit_spec z hne2 as ⟨g, hg⟩
      step as ⟨e, he⟩
      simp only [lift, bind_ok, WP.spec_ok]
      intro y hy
      rw [sat_sub, hthr]
      have : z.val ≠ 0 := by omega
      simp only [this, not_false_eq_true, true_and, ne_eq]
      omega
    case isFalse hne2 =>
      have hz2 : z.val = 0 := by
        by_contra hc; exact hne2 ((hzero z).mpr (by omega))
      simp only [WP.spec_ok]
      intro y hy
      rw [hz2]
      simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      omega

/-! ## Times with a factor -/

theorem times_rtt_spec (rtt : U64) (f : U32) :
    falcon.times_rtt rtt f ⦃ r => r.val = min (SwiftSpec.divCeil (rtt.val * f.val) SwiftSpec.Q16) never ⦄ := by
  unfold falcon.times_rtt
  simp only [lift, bind_ok]
  have b1 : (UScalar.cast .U128 swift.SWIFT_Q16).val = SwiftSpec.Q16 := by rw [← q16]; simp
  have b2 : (UScalar.cast .U128 rtt).val = rtt.val := by simp
  have b3 : (UScalar.cast .U128 f).val = f.val := by simp
  have b4 : (UScalar.cast .U128 core.num.U64.MAX).val = never := by
    rw [show never = (core.num.U64.MAX).val from rfl]; simp
  have h1 : rtt.val < 2 ^ 64 := rtt.hBounds
  have h2 : f.val < 2 ^ 32 := f.hBounds
  have h3 : rtt.val * f.val ≤ 2 ^ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 rtt) (y := UScalar.cast .U128 f) (by
    rw [b2, b3, SwiftProof.u128_max_val]; exact h3.trans (by decide)))
  rw [hp, bind_ok]
  obtain ⟨t, ht, tv⟩ := SwiftProof.div_ceil_u128_refines p (UScalar.cast .U128 swift.SWIFT_Q16)
  rw [show RustSwift.swift.div_ceil_u128 = swift.div_ceil_u128 by with_unfolding_all rfl] at ht
  rw [ht, bind_ok]
  have tv : t.val = SwiftSpec.divCeil (rtt.val * f.val) SwiftSpec.Q16 := by rw [tv, pv, b1, b2, b3]
  split
  case isTrue hgt =>
    have hgt : (UScalar.cast .U128 core.num.U64.MAX).val < t.val := hgt
    simp only [WP.spec_ok]
    rw [b4] at hgt
    rw [← tv, show (core.num.U64.MAX).val = never from rfl]; omega
  case isFalse hle =>
    have hle : ¬ (UScalar.cast .U128 core.num.U64.MAX).val < t.val := hle
    rw [b4] at hle
    simp only [WP.spec_ok]
    rw [UScalar.cast_val_eq, ← tv, Nat.mod_eq_of_lt (by simp; unfold never at hle; omega)]
    omega

/-! ## The search after an EACK -/

theorem rack_after (h : Sends T s c k m) {now xmit R : Nat} (hr : m.rackRtoNs = R) (hx : m.rackXmitNs = xmit)
    (hl : s.rack_sent_ns.val ≤ xmit) : ∀ (i : Nat) (p : Packet),
      (change (rackSees m) (fun p => { p with rackDueNs := some (p.sentNs + m.rackRtoNs) }) m.base m.packets)[i]? = some p →
      p.place ≠ .acked → p.rackDueNs =
        if p.place = .inFlight ∧ m.base + i < m.base + 128 ∧ p.sentNs ≤ xmit then some (p.sentNs + R) else none := by
  intro i q hq ha
  rw [change_getElem?] at hq
  obtain ⟨R0, _, r2⟩ := h.rack
  have hlim := h.rackLimit
  rcases hp : m.packets[i]? with _ | p
  · rw [hp] at hq; cases hq
  · rw [hp] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    have hsees : rackSees m (m.base + i) p = true ↔ m.base + i < m.base + 128 ∧ p.sentNs ≤ xmit := by
      unfold rackSees FalconSpec.bitmapBits; rw [hx]; simp
    by_cases hc : p.place = .inFlight ∧ rackSees m (m.base + i) p = true
    · rw [ite_eq_left hc] at hq
      subst hq
      dsimp only
      rw [ite_eq_left ⟨hc.1, hsees.mp hc.2⟩, hr]
    · rw [ite_eq_right hc] at hq
      subst hq
      rw [r2 i p hp ha, ite_eq_right (fun hx => hc ⟨hx.1, hsees.mpr ⟨by omega, by omega⟩⟩),
        ite_eq_right (fun hx => hc ⟨hx.1, hsees.mpr hx.2⟩)]

/-- The search for lost packets. The sender has the state after the reply: `R` in the specification is set, in the code it is not. -/
theorem after_extended_ack_spec (h : Sends T s c k m) (hc : TxConfig c) (bitmap : Array U64 2#usize) (own : Bool) (rtt now : U64)
    (hT : T = now.val) (hrtt : rtt.val ≤ now.val) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs)
    (hx : m.rackXmitNs < now.val) (hR : m.rackRtoNs = rackRto c rtt.val m.control.smoothedRttNs) :
    falcon.after_extended_ack s bitmap own rtt now ⦃ s' =>
      Sends T s' c k (afterEack c (bitmapOf bitmap) own rtt.val now.val m) ⦄ := by
  unfold falcon.after_extended_ack afterEack
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have hbase := h.window.baseEq
  have hnext := h.window.nextEq
  have hbd := h.window.bound
  have hrec := h.params.recovery
  rcases hr : c.recovery with _ | _ <;> rw [hr] at hrec <;> rw [hrec] <;> dsimp only
  · refine WP.spec_bind (Pₘ := fun r => r.1 = s.window ∧ ∀ i, i < m.packets.length → (m.base + i < r.2.val ↔
        own = true ∨ (bitmapOf bitmap ≠ 0 ∧ m.base + i + c.oooThreshold < m.base + (bitmapOf bitmap).log2))) ?_ ?_
    · split
      case isTrue ho =>
        simp only [WP.spec_ok]
        refine ⟨by simp, fun i hi => ⟨fun _ => .inl ho, fun _ => by omega⟩⟩
      case isFalse ho =>
        step with distance_limit_spec h bitmap as ⟨l, hl⟩
        exact fun i hi => by rw [hl _ (by omega)]; simp [ho]
    rintro ⟨w, limit⟩ ⟨rfl, hlimit⟩
    dsimp only at hlimit ⊢
    step as ⟨bound, hbound⟩
    have := lose_spec h hc .Early (t := lostByBitmap c m.base (bitmapOf bitmap) own rtt.val now.val) (limit := limit) (bound := bound)
      now (by unfold never; omega) (by
        intro i p hp _
        rw [hlimit i (List.getElem?_eq_some_iff.mp hp).1, hbound]
        unfold lostByBitmap rttPassed
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩) (fun hx => by cases hx)
    apply WP.spec_mono this
    rintro s' ⟨h1, _⟩
    exact h1
  · have h128 : (falcon.FALCON_BITMAP_PACKETS).val = 128 := by simp [falcon.FALCON_BITMAP_PACKETS]
    step as ⟨limit, hlimit⟩
    step with times_rtt_spec s.control.smoothed_rtt_ns s.config.rack_factor_q16 as ⟨d, hd⟩
    simp only [lift, bind_ok]
    have hwait : (core.num.U64.saturating_add rtt d).val = min m.rackRtoNs never := by
      rw [sat_add, hd, hR, h.control.srtt, h.params.rackFactor]
      unfold rackRto
      omega
    have hxv := h.rackXmit
    step with lose_overdue_spec h hc .Early (limit := limit) (sent := s.rack_xmit_ns) (wait := core.num.U64.saturating_add rtt d)
      (t := fun psn p => rackSees m psn p && decide (p.sentNs + m.rackRtoNs ≤ now.val)) now hnow (by
        intro i p hp _
        have : rackSees m (m.base + i) p = true ↔ m.base + i < m.base + 128 ∧ p.sentNs ≤ m.rackXmitNs := by
          unfold rackSees FalconSpec.bitmapBits; simp
        rw [Bool.and_eq_true, this, hwait, decide_eq_true_eq, hlimit, hbase, h128, hxv]
        unfold never
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩) (fun hx => by cases hx) as ⟨s1, h1, o1⟩
    try simp only [WP.spec_ok]
    -- What the search leaves alone.
    generalize hm1 : FalconSpec.lose c (causeOf .Early) (fun psn p => rackSees m psn p && decide (p.sentNs + m.rackRtoNs ≤ now.val))
      now.val m = m1 at h1 ⊢
    have hm1' : FalconSpec.lose c FalconSpec.Cause.early (fun psn p => rackSees m psn p && decide (p.sentNs + m.rackRtoNs ≤ now.val))
      now.val m = m1 := hm1
    rw [hm1']
    have f1 : m1.base = m.base ∧ m1.rackXmitNs = m.rackXmitNs ∧ m1.rackRtoNs = m.rackRtoNs := by
      rw [← hm1]; unfold FalconSpec.lose; dsimp only
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    have hsees : rackSees m = rackSees m1 := by
      unfold rackSees; rw [f1.1, f1.2.1]
    rw [hsees, ← f1.2.2, ← f1.1]
    have ho1 : s1.rack_sent_ns = s.rack_sent_ns := by rw [o1]
    have hafter := rack_after h1 (now := now.val) (R := m1.rackRtoNs) (xmit := m1.rackXmitNs) rfl rfl (by
      rw [ho1, f1.2.1, ← hxv]; exact h.rackSent)
    have hget : ∀ {i : Nat} {q : Packet}, (change (rackSees m1) (fun p => { p with rackDueNs := some (p.sentNs + m1.rackRtoNs) })
        m1.base m1.packets)[i]? = some q → ∃ p, m1.packets[i]? = some p ∧ bare q = bare p := by
      intro i q hq
      rw [change_getElem?] at hq
      rcases hp : m1.packets[i]? with _ | p
      · rw [hp] at hq; cases hq
      · rw [hp] at hq
        simp only [Option.map_some, Option.some.injEq] at hq
        refine ⟨p, rfl, ?_⟩
        rw [← hq]; split <;> rfl
    have hbare : ∀ {q p : Packet}, bare q = bare p → q.place = p.place ∧ q.sentNs = p.sentNs := by
      intro q p hb
      have e1 := congrArg Packet.place hb
      have e2 := congrArg Packet.sentNs hb
      exact ⟨e1, e2⟩
    constructor
    case params => exact h1.params
    case packets => exact h1.packets
    case control => exact h1.control
    case window =>
      apply h1.window.congr
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, change_getElem?]
      rcases m1.packets[i]? with _ | p
      · rfl
      · simp only [Option.map_some, Option.some.injEq]; split <;> rfl
    case room => exact h1.room
    case next => show m1.base + (change _ _ _ _).length ≤ _; rw [change_length]; exact h1.next
    case probe =>
      intro i q pr hq hw
      obtain ⟨p, p1, p2⟩ := hget hq
      exact h1.probe i p pr p1 (by rw [← (hbare p2).1]; exact hw)
    case probeOff =>
      intro hp
      obtain ⟨p, p1, p2⟩ := h1.probeOff hp
      show ∃ q, (change _ _ _ _)[0]? = some q ∧ _
      rw [change_getElem?, p1]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split <;> exact p2
    case rack =>
      refine ⟨m1.rackRtoNs, by rw [f1.2.2]; exact hwait, fun i q hq ha => ?_⟩
      show q.rackDueNs = if q.place = .inFlight ∧ m1.base + i < limit.val ∧ q.sentNs ≤ s.rack_xmit_ns.val then _ else _
      rw [hafter i q hq ha, hlimit, hbase, h128, hxv, f1.1, f1.2.1]
    case rackLimit => show limit.val ≤ m1.base + 128; rw [f1.1]; omega
    case rackSent => show s.rack_xmit_ns.val ≤ s1.rack_xmit_ns.val; rw [o1]
    case rackOld => right; show s.rack_xmit_ns.val < T; omega
    case rackXmit => exact h1.rackXmit
    case rackXmitLt => exact h1.rackXmitLt
    case tlp => exact h1.tlp
    case lastActivity => exact h1.lastActivity
    case sent =>
      intro i q hq hf
      obtain ⟨p, p1, p2⟩ := hget hq
      rw [(hbare p2).2]
      exact h1.sent i p p1 (by rw [← (hbare p2).1]; exact hf)
    case departures => exact h1.departures
    case lastSend => exact h1.lastSend
    case hasSent => exact h1.hasSent
    case probed => exact h1.probed
    case failed => exact h1.failed
    case time => exact h1.time

/-! ## The reply -/

/-- The reply of the code is the reply of the specification. The packet carries `T3 - T2` in place of the two times. -/
structure ReplyIs (r : falcon.FalconReply) (t3 : Nat) (e : Reply) : Prop where
  kind : match r.kind, e.kind with
    | .Ack, .back => True
    | .Nack, .nack _ => True
    | .ExtendedAck, .eack bitmap own => bitmap = bitmapOf r.bitmap ∧ own = decide (r.header.acknowledgment.val / 2 ^ 32 ≠ 0)
    | _, _ => False
  base : e.base = r.header.acknowledgment.val % 2 ^ 32
  t1 : e.t1Ns = r.header.t1_ns.val
  valid : SwiftProof.ackMetaValidNat r.header.meta.val = true
  departed : SwiftProof.ackMetaDepartedNat r.header.meta.val = true
  between : SwiftProof.ackMetaTimeNat r.header.meta.val = t3 - e.t2Ns
  level : SwiftProof.ackMetaLevelNat r.header.meta.val = e.rxLevel

/-- The times of a reply that has gone through the network. A round trip takes time. -/
structure Arrives (e : Reply) (t3 now : Nat) : Prop where
  trip : e.t1Ns < now
  arrived : e.t1Ns ≤ e.t2Ns
  waited : e.t2Ns ≤ t3
  returned : t3 ≤ now

theorem reply_base_spec (word : U64) : falcon.reply_base word ⦃ r => r.val = word.val % 2 ^ 32 ⦄ := by
  unfold falcon.reply_base
  simp only [lift, bind_ok, WP.spec_ok]
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod word.val 32

theorem reply_detail_spec (word : U64) : falcon.reply_detail word ⦃ r => r.val = word.val / 2 ^ 32 ⦄ := by
  unfold falcon.reply_detail
  obtain ⟨y, hy, yv⟩ := success (U64.ShiftRight_IScalar_spec (x := word) (y := 32#i32) (by decide) (by decide))
  rw [hy]
  simp only [WP.spec_ok]
  rw [yv.1, Nat.shiftRight_eq_div_pow]; rfl

theorem reply_fits_spec (h : Sends T s c k m) {r : falcon.FalconReply} {t3 now : Nat} {e : Reply} (hr : ReplyIs r t3 e)
    (ha : Arrives e t3 now) (base rtt : U64) (hb : base.val = e.base) (hrtt : rtt.val = now - e.t1Ns) :
    falcon.reply_fits s r base rtt ⦃ x => x = e.fits m t3 now ⦄ := by
  unfold falcon.reply_fits
  obtain ⟨i, hi, iv⟩ := SwiftProof.ack_meta_time_refines r.header.meta
  rw [show RustSwift.swift.ack_meta_time = swift.ack_meta_time by with_unfolding_all rfl] at hi
  rw [hi, bind_ok]
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hbt := hr.between
  have hnext := h.window.nextEq
  have hlev : e.rxLevel ≤ SwiftSpec.maxRxLevel := by
    rw [← hr.level]
    unfold SwiftProof.ackMetaLevelNat
    have : SwiftSpec.maxRxLevel = 31 := rfl
    omega
  have hfit : e.fits m t3 now = (decide (e.base ≤ m.next) && decide (e.bits < 2 ^ (m.next - e.base)) &&
      decide (e.bits < 2 ^ FalconSpec.bitmapBits)) := by
    unfold Reply.fits
    simp [a2, a3, a4, hlev]
  have hmn : m.next = m.base + m.packets.length := rfl
  split
  case isTrue hgt =>
    have : rtt.val < i.val := hgt
    omega
  case isFalse _ =>
  split
  case isTrue hgt =>
    have hgt : s.window.next.val < base.val := hgt
    simp only [WP.spec_ok]
    rw [hfit, show decide (e.base ≤ m.next) = false by simp; omega]; rfl
  case isFalse hle =>
    have hle : ¬ s.window.next.val < base.val := hle
    rw [hfit, show decide (e.base ≤ m.next) = true by simp; omega]
    have hk := hr.kind
    have hzero : e.bits = 0 → true = (true && decide (e.bits < 2 ^ (m.next - e.base)) && decide (e.bits < 2 ^ FalconSpec.bitmapBits)) := by
      intro h0; rw [h0]; simp
    revert hk
    rcases hk1 : r.kind <;> rcases hk2 : e.kind <;> dsimp only <;> intro hk <;> try exact hk.elim
    · simp only [WP.spec_ok]; exact hzero (by unfold Reply.bits; rw [hk2])
    · rename_i bitmap own
      step as ⟨d, hd⟩
      have := bits_fit_spec r.bitmap d
      apply WP.spec_mono this
      intro x hx
      have hbits : e.bits = bitmapOf r.bitmap := by unfold Reply.bits; rw [hk2]; exact hk.1
      have h0 : (r.bitmap.val[0]!).val < 2 ^ 64 := (r.bitmap.val[0]!).hBounds
      have h1 : (r.bitmap.val[1]!).val < 2 ^ 64 := (r.bitmap.val[1]!).hBounds
      have hall : bitmapOf r.bitmap < 2 ^ FalconSpec.bitmapBits := by
        unfold bitmapOf FalconSpec.bitmapBits
        have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
        have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt h1)
        rw [Nat.mul_succ] at this
        omega
      rw [hx, hbits, show d.val = m.next - e.base by omega]
      simp [hall]
    · simp only [WP.spec_ok]; exact hzero (by unfold Reply.bits; rw [hk2])

/-! ## Packets are acknowledged -/

theorem ackBits_eq (b : Nat) (ps : List Packet) : ackBits b ps = ackWhere b.testBit ps := rfl

theorem ackWhere_ackWhere (t u : Nat → Bool) (ps : List Packet) : ackWhere u (ackWhere t ps) = ackWhere (fun n => t n || u n) ps := by
  apply List.ext_getElem?
  intro n
  rw [ackWhere_getElem?, ackWhere_getElem?, ackWhere_getElem?]
  rcases ps[n]? with _ | p
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    cases t n <;> cases u n <;> simp [acked]

theorem Sends.acknowledged (h : Sends T s c k m) {d : Nat} (hd : d ≤ m.packets.length) (t : Nat → Bool) {w : FalconWindow}
    (hw : Holds w k (m.base + d) (ackWhere t (m.packets.drop d))) :
    Sends T { s with window := w, probe := if d = 0 then s.probe else false } c k
      { m with base := m.base + d, packets := ackWhere t (m.packets.drop d) } := by
  have hget : ∀ {i : Nat} {q : Packet}, (ackWhere t (m.packets.drop d))[i]? = some q →
      ∃ p, m.packets[d + i]? = some p ∧ (q = p ∨ (q = acked p)) := by
    intro i q hq
    rw [ackWhere_getElem?, List.getElem?_drop] at hq
    rcases hp : m.packets[d + i]? with _ | p
    · rw [hp] at hq; cases hq
    · rw [hp] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      refine ⟨p, rfl, ?_⟩
      split at hq
      · exact .inr hq.symm
      · exact .inl hq.symm
  obtain ⟨R, r1, r2⟩ := h.rack
  have hnx := h.next
  have hlim := h.rackLimit
  constructor
  case params => exact h.params
  case packets => exact h.packets
  case control => exact h.control
  case window => exact hw
  case room => exact h.room
  case next =>
    show m.base + d + (ackWhere _ _).length ≤ _
    rw [ackWhere_length, List.length_drop]; omega
  case probe =>
    intro i q pr hq hqw
    obtain ⟨p, p1, rfl | rfl⟩ := hget hq
    · have := h.probe _ q pr p1 hqw
      show pr = ((if d = 0 then s.probe else false) && decide (i = 0))
      rw [this]
      by_cases h0 : d = 0
      · simp [h0]
      · simp [h0]
    · cases hqw
  case probeOff =>
    intro hp
    have hp : (if d = 0 then s.probe else false) = true := hp
    by_cases h0 : d = 0
    · rw [ite_eq_left h0] at hp
      obtain ⟨p, p1, p2⟩ := h.probeOff hp
      show ∃ q, (ackWhere _ _)[0]? = some q ∧ _
      rw [ackWhere_getElem?, List.getElem?_drop, h0, p1]
      refine ⟨_, rfl, ?_⟩
      split
      · exact fun hx => by cases hx
      · exact p2
    · rw [ite_eq_right h0] at hp; cases hp
  case rack =>
    refine ⟨R, r1, fun i q hq ha => ?_⟩
    obtain ⟨p, p1, rfl | rfl⟩ := hget hq
    · have := r2 _ q p1 ha
      rw [← Nat.add_assoc] at this
      exact this
    · exact absurd rfl ha
  case rackLimit => show s.rack_limit.val ≤ m.base + d + 128; omega
  case rackSent => exact h.rackSent
  case rackOld => exact h.rackOld
  case rackXmit => exact h.rackXmit
  case rackXmitLt => exact h.rackXmitLt
  case tlp => exact h.tlp
  case lastActivity => exact h.lastActivity
  case sent =>
    intro i q hq hf
    obtain ⟨p, p1, rfl | rfl⟩ := hget hq
    · exact h.sent _ q p1 hf
    · cases hf
  case departures => exact h.departures
  case lastSend => exact h.lastSend
  case hasSent => exact h.hasSent
  case probed => exact h.probed
  case failed => exact h.failed
  case time => exact h.time

theorem acknowledge_reply_spec (h : Sends T s c k m) {r : falcon.FalconReply} {t3 now : Nat} {e : Reply} (hr : ReplyIs r t3 e)
    (hf : e.fits m t3 now = true) (base : U64) (hb : base.val = e.base) (hge : m.base ≤ e.base) :
    falcon.acknowledge_reply s r base ⦃ x =>
      x.1.val = dorc m.packets - dorc (ackBits e.bits (m.packets.drop (e.base - m.base))) ∧
      Sends T x.2 c k { m with base := e.base, packets := ackBits e.bits (m.packets.drop (e.base - m.base)) } ⦄ := by
  unfold falcon.acknowledge_reply
  unfold Reply.fits at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨_, hle⟩, hbits⟩, _⟩, _⟩ := hf
  have hmn : m.next = m.base + m.packets.length := rfl
  have hbase := h.window.baseEq
  have hbd := h.window.bound
  obtain ⟨d, hd⟩ : ∃ d, e.base = m.base + d := ⟨e.base - m.base, by omega⟩
  have hdl : d ≤ m.packets.length := by omega
  rw [show e.base - m.base = d by omega]
  have hbitin : ∀ j, e.bits.testBit j = true → j < (m.packets.drop d).length := by
    intro j hj
    rw [List.length_drop]
    by_contra hx
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbits (Nat.pow_le_pow_right (by decide) (by omega)))] at hj
    cases hj
  -- The packets below the base.
  refine WP.spec_bind (Pₘ := fun x => x.2.1 = (if d = 0 then s.probe else false) ∧
      x.2.2.val + dorc (m.packets.drop d) = dorc m.packets ∧ Holds x.1 k (m.base + d) (m.packets.drop d)) ?_ ?_
  · split
    case isTrue hgt =>
      have hgt : s.window.base.val < base.val := hgt
      have hbel := acknowledge_below_spec s.window m.packets h.window d hdl base (by omega)
      apply WP.spec_bind hbel
      rintro ⟨n, w⟩ ⟨h1, h2⟩
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      exact ⟨by rw [ite_eq_right (by omega)], h1, h2⟩
    case isFalse hle2 =>
      have hle2 : ¬ s.window.base.val < base.val := hle2
      have h0 : d = 0 := by omega
      subst h0
      simp only [WP.spec_ok, List.drop_zero, Nat.add_zero]
      exact ⟨by simp, by simp, h.window⟩
  rintro ⟨w, b, count⟩ ⟨rfl, hcount, hw⟩
  dsimp only at hcount hw ⊢
  rw [hd]
  have hdorc : dorc m.packets ≤ m.packets.length := dorc_le _
  have hplain : e.bits = 0 → count.val = dorc m.packets - dorc (ackBits e.bits (m.packets.drop d)) ∧
      Sends T { s with window := w, probe := if d = 0 then s.probe else false } c k
        { m with base := m.base + d, packets := ackBits e.bits (m.packets.drop d) } := by
    intro h0
    have hsame : ackBits e.bits (m.packets.drop d) = m.packets.drop d := by
      rw [ackBits_eq, h0]; exact ackWhere_none (fun n _ => Nat.zero_testBit n)
    refine ⟨by rw [hsame]; omega, ?_⟩
    rw [ackBits_eq]
    apply h.acknowledged hdl
    rw [← ackBits_eq, hsame]; exact hw
  have hk := hr.kind
  revert hk
  rcases hk1 : r.kind <;> rcases hk2 : e.kind <;> dsimp only <;> intro hk <;> try exact hk.elim
  · change WP.spec (ok _) _; rw [WP.spec_ok]; exact hplain (by unfold Reply.bits; rw [hk2])
  · have hbe : e.bits = bitmapOf r.bitmap := by unfold Reply.bits; rw [hk2]; exact hk.1
    obtain ⟨i0, i1⟩ := index_bitmap r.bitmap
    have h0 : (r.bitmap.val[0]!).val < 2 ^ 64 := (r.bitmap.val[0]!).hBounds
    have hbit : ∀ n, e.bits.testBit n = ((decide (0 ≤ n) && (r.bitmap.val[0]!).val.testBit (n - 0)) ||
        (decide (64 ≤ n) && (r.bitmap.val[1]!).val.testBit (n - 64))) := by
      intro n
      rw [hbe, bitmap_testBit]
      by_cases hn : n < 64
      · simp [hn, show ¬ 64 ≤ n by omega]
      · rw [ite_eq_right hn, Nat.sub_zero,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ n)))]
        simp [show 64 ≤ n by omega]
    step with i0 as ⟨b0, hb0⟩
    have hs1 := acknowledge_bits_spec (off := 0) w (m.packets.drop d) hw base b0 (by omega) (by
      intro j hj
      rw [Nat.zero_add]
      apply hbitin
      rw [hbit, ← hb0]; simp [hj])
    apply WP.spec_bind hs1
    rintro ⟨n1, w1⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl1 : dorc (m.packets.drop d) ≤ (m.packets.drop d).length := dorc_le _
    rw [List.length_drop] at hl1
    step as ⟨c1, hc1⟩
    step as ⟨b64, hb64⟩
    step with i1 as ⟨b1, hb1⟩
    have hs2 := acknowledge_bits_spec (off := 64) w1 _ a2 b64 b1 (by omega) (by
      intro j hj
      rw [ackWhere_length]
      apply hbitin
      rw [hbit, ← hb1]; simp [hj])
    apply WP.spec_bind hs2
    rintro ⟨n2, w2⟩ ⟨a3, a4⟩
    dsimp only at a3 a4 ⊢
    step as ⟨c2, hc2⟩
    have hall : ackWhere (fun n => decide (64 ≤ n) && b1.val.testBit (n - 64))
        (ackWhere (fun n => decide (0 ≤ n) && b0.val.testBit (n - 0)) (m.packets.drop d)) =
        ackWhere e.bits.testBit (m.packets.drop d) := by
      rw [ackWhere_ackWhere]
      congr 1
      funext n
      rw [hbit, hb0, hb1]
    rw [hall] at a3 a4
    rw [ackBits_eq]
    exact ⟨by omega, h.acknowledged hdl _ a4⟩
  · change WP.spec (ok _) _; rw [WP.spec_ok]; exact hplain (by unfold Reply.bits; rw [hk2])

/-! ## The whole step -/

/-- The event of a reply for the controller. -/
def specEvent (e : Reply) (t3 now acked : Nat) : ReplyEvent :=
  { nack := match e.kind with | .nack _ => true | _ => false
    rttNs := now - e.t1Ns, delayNs := now - e.t1Ns - (t3 - e.t2Ns), rxLevel := e.rxLevel, numAcked := acked, nowNs := now }

theorem control_reply_spec (h : Sends T s c k m) (hc : TxConfig c) {table : swift.SwiftScaleTable} (ht : TableOk c table)
    {r : falcon.FalconReply} {t3 : Nat} {e : Reply} (hr : ReplyIs r t3 e) (event : falcon_cc.FalconReplyEvent) (acked : Nat)
    (ha : Arrives e t3 event.now_ns.val) (hT : T = event.now_ns.val) (he : eventOf event = specEvent e t3 event.now_ns.val acked) :
    falcon.control_reply s table r event ⦃ s' => Sends T s' c k
      (let rtt := event.now_ns.val - e.t1Ns
       let control := m.control.onReply c (specEvent e t3 event.now_ns.val acked)
       let m1 := { m with control := control, rackXmitNs := max m.rackXmitNs e.t1Ns,
                          rackRtoNs := rackRto c rtt control.smoothedRttNs, tlpPtoNs := tlpPto c control.smoothedRttNs }
       match e.kind with | .eack bitmap own => afterEack c bitmap own rtt event.now_ns.val m1 | _ => m1) ⦄ := by
  unfold falcon.control_reply
  have hnow := h.time
  have hrtt : event.rtt_ns.val = event.now_ns.val - e.t1Ns := congrArg ReplyEvent.rttNs he
  have htrip := ha.trip
  step with on_reply_event_spec h.control hc.toCcConfig ht event (by omega) as ⟨g, hg, hk⟩
  rw [he] at hg
  have ht1 := hr.t1
  have hx := h.rackXmit
  have hxl := h.rackXmitLt
  have hsent := h.rackSent
  refine WP.spec_bind (Pₘ := fun x : U64 => x.val = max m.rackXmitNs e.t1Ns) ?_ ?_
  · split
    case isTrue hgt =>
      have : s.rack_xmit_ns.val < r.header.t1_ns.val := hgt
      simp only [WP.spec_ok]; omega
    case isFalse hle =>
      have : ¬ s.rack_xmit_ns.val < r.header.t1_ns.val := hle
      simp only [WP.spec_ok]; omega
  intro x hxv
  step with times_rtt_spec g.smoothed_rtt_ns s.config.tlp_factor_q16 as ⟨tlp, htlp⟩
  rw [hg.srtt, h.params.tlpFactor] at htlp
  refine WP.spec_bind (Pₘ := fun y : U64 => y.val = min (tlpPto c (m.control.onReply c (specEvent e t3 event.now_ns.val acked)).smoothedRttNs)
      never) ?_ ?_
  · have hmin := h.params.minTlp
    have hb : s.config.min_tlp_ns.val < 2 ^ 64 := s.config.min_tlp_ns.hBounds
    unfold tlpPto
    have hnv : never = 2 ^ 64 - 1 := rfl
    split
    case isTrue hge =>
      have : s.config.min_tlp_ns.val ≤ tlp.val := hge
      simp only [WP.spec_ok]; omega
    case isFalse hlt =>
      have : ¬ s.config.min_tlp_ns.val ≤ tlp.val := hlt
      simp only [WP.spec_ok]; omega
  intro y hy
  obtain ⟨k1, k2, k3, k4⟩ := hk
  have hnew : Sends T { s with control := g, rack_xmit_ns := x, tlp_pto_ns := y } c k
      { m with control := m.control.onReply c (specEvent e t3 event.now_ns.val acked), rackXmitNs := max m.rackXmitNs e.t1Ns
               rackRtoNs := rackRto c (event.now_ns.val - e.t1Ns) (m.control.onReply c (specEvent e t3 event.now_ns.val acked)).smoothedRttNs
               tlpPtoNs := tlpPto c (m.control.onReply c (specEvent e t3 event.now_ns.val acked)).smoothedRttNs } :=
    { params := h.params, packets := h.packets, control := hg, window := h.window, room := h.room, next := h.next, probe := h.probe
      probeOff := h.probeOff, rack := h.rack, rackLimit := h.rackLimit
      rackSent := by show s.rack_sent_ns.val ≤ x.val; omega
      rackOld := h.rackOld
      rackXmit := hxv
      rackXmitLt := by show max m.rackXmitNs e.t1Ns = 0 ∨ max m.rackXmitNs e.t1Ns < T; omega
      tlp := hy, lastActivity := h.lastActivity, sent := h.sent, departures := h.departures
      lastSend := by show g.last_send_ns.val = _; rw [k1]; exact h.lastSend
      hasSent := by show g.has_sent = _; rw [k2]; exact h.hasSent
      probed := h.probed, failed := h.failed, time := h.time }
  have hkind := hr.kind
  revert hkind
  rcases hk1 : r.kind <;> rcases hk2 : e.kind <;> dsimp only <;> intro hkind <;> try exact hkind.elim
  · simp only [WP.spec_ok]; exact hnew
  · rename_i bitmap own
    step with reply_detail_spec r.header.acknowledgment as ⟨o, ho⟩
    have hown : (o != 0#u64) = own := by
      rw [hkind.2, ← ho, Bool.eq_iff_iff, bne_iff_ne]
      simp only [decide_eq_true_eq]
      exact not_congr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [hown, hkind.1, ← hrtt]
    apply after_extended_ack_spec
    · rw [hrtt]; exact hnew
    · exact hc
    · exact hT
    · omega
    · omega
    · show max m.rackXmitNs e.t1Ns < _; omega
    · rw [hrtt]
  · simp only [WP.spec_ok]; exact hnew

def plbOf (f : falcon_cc.FalconPlbEvent) : PlbSpec.AckEvent :=
  { numAcked := f.packets_acked.val, smoothedDelayNs := f.smoothed_delay_ns.val
    delayTargetNs := f.delay_target_ns.val, oldWindowQ16 := f.old_window_q16.val }

/-- PLB takes the new delay sample but the target and windows from before the reply. -/
def plbInput (c : Config) (k : Control) (event : ReplyEvent) (enabled : Bool) : Option PlbSpec.AckEvent :=
  if enabled && !event.nack then
    some { numAcked := event.numAcked
           smoothedDelayNs := (k.onReply c event).smoothedDelayNs
           delayTargetNs := SwiftSpec.fabricDelayTarget c.swift.baseTargetNs c.swift.hopNs c.swift.forwardHops
             c.swift.flowScaleNs k.fcwndQ16 c.swift.minCwndQ16 c.swift.maxCwndQ16
           oldWindowQ16 := min k.fcwndQ16 k.ncwndQ16 }
  else none

/-- Only a live sender can complete. The final reply still counts newly acknowledged packets,
    but neither it nor an ignored reply reaches the controller. -/
def OutcomeIs (o : falcon.FalconReplyOutcome) (c : Config) (m : FalconSpec.Sender) (e : Reply) (t3 now : Nat) (plb : Bool) : Prop :=
  if m.failed ∨ c.packets ≤ m.base ∨ e.base < m.base then
    o.packets_acked.val = 0 ∧ o.completed = false ∧ o.plb = none
  else
    let acked := dorc m.packets - dorc (ackBits e.bits (m.packets.drop (e.base - m.base)))
    o.packets_acked.val = acked ∧ o.completed = decide (c.packets ≤ e.base) ∧
      o.plb.map plbOf = if c.packets ≤ e.base then none else plbInput c m.control (specEvent e t3 now acked) plb

/-- A refusal leaves the state alone. A successful reply returns its outcome and the new state. -/
def ReplyStep (T : Nat) (s : falcon.FalconSender) (c : Config) (k : Nat)
    (m : FalconSpec.Sender) (e : Reply) (t3 : Nat) (plb : Bool)
    (r : core.result.Result falcon.FalconReplyOutcome falcon.FalconRefusal × falcon.FalconSender) :
    Except Refusal FalconSpec.Sender → Prop
  | .error _ => r = (.Err .Invalid, s)
  | .ok m' => ∃ o, r.1 = .Ok o ∧ OutcomeIs o c m e t3 T plb ∧ Sends T r.2 c k m'

/-- **A reply arrives.** -/
theorem on_reply_spec (h : Sends T s c k m) (hc : TxConfig c) {table : swift.SwiftScaleTable} (ht : TableOk c table)
    {r : falcon.FalconReply} {t3 : Nat} {e : Reply} (hr : ReplyIs r t3 e) (stop : Nat) (now : U64) (ha : Arrives e t3 now.val)
    (hT : T ≤ now.val) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) (plb : Bool) :
    falcon.on_reply s table r now plb ⦃ x => ReplyStep now.val s c k m e t3 plb x (onReply c m stop t3 now.val e) ⦄ := by
  unfold falcon.on_reply
  rw [max_time, bind_ok]
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  apply spec_if <;> intro
  case isTrue hgt =>
    have : (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < now.val := hgt
    rw [max_time_val] at this; omega
  case isFalse _ =>
  have h := h.later hT hnow
  have hv := SwiftProof.ack_meta_valid_refines r.header.meta
  have hd := SwiftProof.ack_meta_departed_refines r.header.meta
  obtain ⟨tm, htm, tmv⟩ := SwiftProof.ack_meta_time_refines r.header.meta
  obtain ⟨lv, hlv, lvv⟩ := SwiftProof.ack_meta_level_refines r.header.meta
  rw [show RustSwift.swift.ack_meta_valid = swift.ack_meta_valid by with_unfolding_all rfl, hr.valid] at hv
  rw [show RustSwift.swift.ack_meta_departed = swift.ack_meta_departed by with_unfolding_all rfl, hr.departed] at hd
  rw [show RustSwift.swift.ack_meta_time = swift.ack_meta_time by with_unfolding_all rfl] at htm
  rw [show RustSwift.swift.ack_meta_level = swift.ack_meta_level by with_unfolding_all rfl] at hlv
  rw [hv, bind_ok, ite_eq_left rfl, hd, bind_ok, ite_eq_left rfl]
  have htrip := ha.trip
  have ht1 := hr.t1
  have hsettle : ∀ {s' : falcon.FalconSender} {m' : FalconSpec.Sender}, Sends now.val s' c k m' →
      Sends now.val s' c k (settle c now.val stop m') := fun h => { h with }
  apply spec_if <;> intro
  case isTrue hgt =>
    have : now.val < r.header.t1_ns.val := hgt
    omega
  case isFalse _ =>
  step with reply_base_spec r.header.acknowledgment as ⟨base, hbase⟩
  rw [← hr.base] at hbase
  step as ⟨rtt, hrtt⟩
  step with reply_fits_spec h hr ha base rtt hbase (by omega) as ⟨fit, hfit⟩
  subst hfit
  unfold onReply
  apply spec_if <;> intro
  case isFalse hno =>
    rw [ite_eq_left (show (!e.fits m t3 now.val) = true by simpa using hno)]
    simp only [WP.spec_ok]; rfl
  case isTrue hyes =>
  rw [ite_eq_right (show ¬ (!e.fits m t3 now.val) = true by simp [hyes])]
  have hfl := h.failed
  have hpk := h.packets
  have hwb := h.window.baseEq
  apply spec_if <;> intro
  case isTrue hf =>
    rw [ite_eq_left (show m.failed = true ∨ c.packets ≤ m.base from .inl (by rw [← hfl]; exact hf))]
    simp only [WP.spec_ok]
    exact ⟨_, rfl, by simp [OutcomeIs, ← hfl, hf], h⟩
  case isFalse hf =>
  apply spec_if <;> intro
  case isTrue hle =>
    have hle : s.packets.val ≤ s.window.base.val := hle
    rw [ite_eq_left (show m.failed = true ∨ c.packets ≤ m.base from .inr (by omega))]
    simp only [WP.spec_ok]
    exact ⟨_, rfl, by simp [OutcomeIs, show c.packets ≤ m.base by omega], h⟩
  case isFalse hgt =>
  have hgt : ¬ s.packets.val ≤ s.window.base.val := hgt
  rw [ite_eq_right (show ¬ (m.failed = true ∨ c.packets ≤ m.base) by
                       rintro (hx | hx)
                       · exact hf (by rw [hfl]; exact hx)
                       · omega)]
  dsimp only
  have h1 : Sends now.val { s with last_activity_ns := now, probed := false } c k { m with lastActivityNs := now.val, probed := false } :=
    { h with lastActivity := rfl, probed := rfl }
  apply spec_if <;> intro
  case isTrue hlt =>
    have hlt : base.val < s.window.base.val := hlt
    rw [ite_eq_left (show e.base < m.base by omega)]
    simp only [WP.spec_ok]
    exact ⟨_, rfl, by simp [OutcomeIs, show e.base < m.base by omega], hsettle h1⟩
  case isFalse hge =>
  have hge : ¬ base.val < s.window.base.val := hge
  rw [ite_eq_right (show ¬ e.base < m.base by omega)]
  have live : ¬ (m.failed = true ∨ c.packets ≤ m.base ∨ e.base < m.base) := by
    rw [← hfl]; exact not_or.mpr ⟨hf, by omega⟩
  step with acknowledge_reply_spec h1 hr hyes base hbase (by show m.base ≤ e.base; omega) as ⟨n, s1, hn, h2⟩
  change n.val = dorc m.packets - dorc (ackBits e.bits (m.packets.drop (e.base - m.base))) at hn
  have hp1 : s1.packets.val = c.packets := h2.packets
  apply spec_if <;> intro
  case isTrue hle =>
    have hle : s1.packets.val ≤ base.val := hle
    rw [ite_eq_left (show c.packets ≤ e.base by omega)]
    simp only [WP.spec_ok]
    refine ⟨_, rfl, ?_, hsettle h2⟩
    simp [OutcomeIs, live, hn, show c.packets ≤ e.base by omega]
  case isFalse hgt2 =>
  have hgt2 : ¬ s1.packets.val ≤ base.val := hgt2
  rw [ite_eq_right (show ¬ c.packets ≤ e.base by omega)]
  refine WP.spec_bind (Pₘ := fun x => x = (r.kind, match e.kind with | .nack _ => true | _ => false)) ?_ ?_
  · have hk := hr.kind
    revert hk
    rcases r.kind <;> rcases e.kind <;> simp
  rintro x rfl
  rw [htm]
  change WP.spec (Std.bind (ok tm) _) _
  rw [bind_ok]
  have hbt := hr.between
  obtain ⟨a1, a2, a3, a4⟩ := ha
  step as ⟨delay, hdelay⟩
  rw [hlv, bind_ok]
  let event : falcon_cc.FalconReplyEvent :=
    { nack := match e.kind with | .nack _ => true | _ => false, rtt_ns := rtt, delay_ns := delay, rx_level := lv
      packets_acked := n, now_ns := now }
  have hev : eventOf event = specEvent e t3 now.val n.val := by
    simp only [eventOf, specEvent, event]
    rw [lvv, hr.level, hrtt, hdelay, tmv, hbt, ht1, hrtt]
  refine WP.spec_bind (Pₘ := fun o : Option falcon_cc.FalconPlbEvent =>
    o.map plbOf = plbInput c m.control (eventOf event) plb) ?_ ?_
  · apply spec_if <;> intro
    case isTrue hp =>
      apply spec_if <;> intro
      case isTrue hnack =>
        have hnack : event.nack = true := hnack
        simp [plbInput, eventOf, hnack]
      case isFalse hack =>
        have hack : ¬ event.nack = true := hack
        apply WP.spec_bind (plb_event_spec h2.control hc.toCcConfig ht event)
        rintro f ⟨fp, fs, ft, fw⟩
        rw [WP.spec_ok, Option.map_some, plbInput, ite_eq_left (by simp [hp, eventOf, hack])]
        unfold plbOf
        rw [fp, fs, ft, fw]
        rfl
    case isFalse hp => simp [plbInput, hp]
  intro o ho
  rw [hev] at ho
  have hctl := control_reply_spec h2 hc ht (r := { r with kind := r.kind }) hr event n.val ⟨a1, a2, a3, a4⟩ rfl hev
  apply WP.spec_bind hctl
  intro s2 h3
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_, hsettle ?_⟩
  · have pending : ¬ c.packets ≤ e.base := by omega
    simp only [OutcomeIs, ite_eq_right live, decide_eq_false pending, ite_eq_right pending]
    exact ⟨hn, trivial, by rw [← hn]; exact ho⟩
  · rw [hn] at h3
    exact h3

end FalconProof
