import Proof.Falcon.Pool
import Proof.Falcon.Window

/-!
# The receiver of Falcon
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime SelectiveProof
open SelectiveSpec (closePrefix mem)
open FalconSpec

/-! ## The ring of the packets that have arrived -/

/-- The ring as a slice. -/
abbrev arrivals (a : Array U64 8#usize) : Slice U64 := Array.to_slice a

theorem arrivals_length (a : Array U64 8#usize) : (arrivals a).length = 8 := by simp [arrivals]

/-- Places at the end are free. -/
theorem ring_grow_to {ws : Slice U64} {lo hi : Nat} (h : RingInv ws lo hi) : ∀ n, hi + n - lo ≤ ws.length * 64 →
    RingInv ws lo (hi + n) ∧ ∀ y, hi ≤ y → y < hi + n → bit ws y = false := by
  intro n
  induction n with
  | zero => intro _; exact ⟨h, fun y a b => by omega⟩
  | succ n ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := ring_grow h1 (by omega)
    refine ⟨h3, fun y a b => ?_⟩
    by_cases hy : y = hi + n
    · rw [hy]; exact h4
    · exact h2 y a (by omega)

structure ArrivedIs (a : Array U64 8#usize) (base : Nat) (window : Nat) (bitmap : Nat) : Prop where
  inv : RingInv (arrivals a) base (base + window)
  bits : ∀ n, bitmap.testBit n = (decide (n < window) && bit (arrivals a) (base + n))
  /-- The packet at the base has not arrived. -/
  hole : bitmap.testBit 0 = false

theorem lowOnes_spec : ∀ (fuel bits : Nat), lowOnes fuel bits ≤ fuel ∧ (∀ j, j < lowOnes fuel bits → bits.testBit j = true) ∧
    (lowOnes fuel bits < fuel → bits.testBit (lowOnes fuel bits) = false) := by
  intro fuel
  induction fuel with
  | zero => intro bits; exact ⟨Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ fuel ih =>
    intro bits
    unfold lowOnes
    split
    case isTrue h1 =>
      obtain ⟨a, b, c⟩ := ih (bits / 2)
      refine ⟨by omega, fun j hj => ?_, fun hl => ?_⟩
      · cases j with
        | zero => rw [Nat.testBit_zero]; simpa using h1
        | succ j => rw [Nat.testBit_succ]; exact b j (by omega)
      · rw [Nat.testBit_succ]; exact c (by omega)
    case isFalse h1 =>
      refine ⟨by omega, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ => ?_⟩
      rw [Nat.testBit_zero]; simpa using h1

theorem lowOnes_unique {fuel bits n : Nat} (h1 : n ≤ fuel) (h2 : ∀ j, j < n → bits.testBit j = true)
    (h3 : n < fuel → bits.testBit n = false) : lowOnes fuel bits = n := by
  obtain ⟨a, b, c⟩ := lowOnes_spec fuel bits
  rcases Nat.lt_trichotomy (lowOnes fuel bits) n with h | h | h
  · have := h2 _ h; rw [c (by omega)] at this; cases this
  · exact h
  · have := b _ h; rw [h3 (by omega)] at this; cases this

/-- What stays above the new base. -/
theorem arrived_shift {a : Array U64 8#usize} {base window n : Nat} {bits : Nat} (hw : window ≤ 512) (hn : n ≤ window)
    (hinv : RingInv (arrivals a) (base + n) (base + window))
    (hb : ∀ j, n ≤ j → bits.testBit j = (decide (j < window) && bit (arrivals a) (base + j))) (hz : bits.testBit n = false) :
    ArrivedIs a (base + n) window (bits >>> n) := by
  have hl := arrivals_length a
  obtain ⟨h1, h2⟩ := ring_grow_to hinv n (by omega)
  constructor
  case inv => rw [show base + n + window = base + window + n by omega]; exact h1
  case bits =>
    intro j
    rw [Nat.testBit_shiftRight, hb (n + j) (by omega), ← Nat.add_assoc]
    by_cases h3 : n + j < window
    · simp [h3, show j < window by omega]
    · by_cases h4 : j < window
      · rw [h2 (base + n + j) (by omega) (by omega)]; simp
      · simp [h3, h4]
  case hole => rw [Nat.testBit_shiftRight, Nat.add_zero]; exact hz

theorem or_bit (b x n : Nat) : (b ||| 1 <<< x).testBit n = (b.testBit n || decide (n = x)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  congr 1
  rw [decide_eq_decide]; exact eq_comm

theorem mark_arrived_spec {c : Config} (hc : RxConfig c) (r : falcon.FalconReceiver) (bitmap : Nat)
    (h : ArrivedIs r.arrived r.base.val c.rxWindow bitmap) (hw : r.config.rx_window.val = c.rxWindow) (hb : r.base.val < 2 ^ 32)
    (psn : U64) (h1 : r.base.val ≤ psn.val) (h2 : psn.val < r.base.val + c.rxWindow) :
    falcon.mark_arrived r psn ⦃ x => ∃ b a, x = { r with base := b, arrived := a } ∧
      b.val = r.base.val + lowOnes c.rxWindow (bitmap ||| 1 <<< (psn.val - r.base.val)) ∧
      ArrivedIs a b.val c.rxWindow
        ((bitmap ||| 1 <<< (psn.val - r.base.val)) >>> lowOnes c.rxWindow (bitmap ||| 1 <<< (psn.val - r.base.val))) ⦄ := by
  unfold falcon.mark_arrived
  obtain ⟨hinv, hbits, hhole⟩ := h
  have hwin := hc.rxWindow
  have hl := arrivals_length r.arrived
  have hback : ∀ (a : Array U64 8#usize) (s : Slice U64), s.length = 8 → arrivals (Array.from_slice a s) = s := by
    intro a s hs
    apply Slice.eq_iff _ _ |>.mpr
    rw [Array.val_to_slice, Array.from_slice_val _ _ (by simpa [Slice.length] using hs)]
  have hbase0 : bit (arrivals r.arrived) r.base.val = false := by
    have := hbits 0
    rw [hhole, Nat.add_zero] at this
    simpa [show 0 < c.rxWindow by omega] using this.symm
  have hcast : (UScalar.cast .U64 r.config.rx_window).val = c.rxWindow := by rw [← hw]; simp
  -- The bit is set.
  have hset := ring_set_bit (ws := arrivals r.arrived) (x := psn) hinv h1 h2
  by_cases hp : psn = r.base
  · subst hp
    rw [Nat.sub_self]
    have hbit : ∀ n, (bitmap ||| 1 <<< 0).testBit n = (bitmap.testBit n || decide (n = 0)) := or_bit bitmap 0
    simp only [if_true, lift, bind_ok]
    step as ⟨i, hi⟩
    rw [ring_test_refines (arrivals r.arrived) i hinv.1 hinv.2.1, bind_ok]
    have hnext : sliceBit (arrivals r.arrived) ((i.val / 64) % (arrivals r.arrived).length) (i.val % 64) =
        bit (arrivals r.arrived) (r.base.val + 1) := by rw [hi]; rfl
    rw [hnext]
    have hone : (bitmap ||| 1 <<< 0).testBit 1 = (decide (1 < c.rxWindow) && bit (arrivals r.arrived) (r.base.val + 1)) := by
      rw [hbit, hbits 1]; simp
    split
    case isFalse hf =>
      have hf : bit (arrivals r.arrived) (r.base.val + 1) = false := by simpa using hf
      have hn : lowOnes c.rxWindow (bitmap ||| 1 <<< 0) = 1 := by
        apply lowOnes_unique (by omega)
        · intro j hj; rw [hbit]; simp [show j = 0 by omega]
        · intro _; rw [hone, hf]; simp
      simp only [WP.spec_ok]
      refine ⟨i, r.arrived, rfl, by rw [hn]; exact hi, ?_⟩
      rw [hn, hi]
      apply arrived_shift hwin.2 (by omega)
      · apply ring_raise hinv (by omega) (by omega)
        intro y a b; rw [show y = r.base.val by omega]; exact hbase0
      · intro j hj; rw [hbit, hbits j]; simp [show j ≠ 0 by omega]
      · rw [hone, hf]; simp
    case isTrue ht =>
      simp only [Array.to_slice_mut, bind_ok]
      apply WP.spec_bind hset
      rintro ⟨b, s2⟩ ⟨s1, s3, s4⟩
      dsimp only at s1 s3 s4 ⊢
      change WP.spec (Std.bind (r.base + UScalar.cast .U64 r.config.rx_window) _) _
      step as ⟨limit, hlimit⟩
      have hs8 : s2.length = 8 := by omega
      have hsl : Array.to_slice (Array.from_slice r.arrived s2) = s2 := hback _ _ hs8
      change WP.spec (Std.bind (roce_selective.ring_close_prefix (Array.to_slice (Array.from_slice r.arrived s2)) r.base limit) _) _
      rw [hsl]
      have hinv2 : RingInv s2 r.base.val limit.val := by rw [hlimit, hcast]; exact s3
      obtain ⟨nb, s5, hrun, hlen, hset2, hinv3⟩ := ring_close_prefix_refines s2 r.base limit hinv2
      rw [hrun, bind_ok]
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      have hlv : limit.val = r.base.val + c.rxWindow := by omega
      have hcp := closePrefix_spec r.base.val limit.val (sliceSet s2 r.base.val limit.val) (sliceSet_sorted _ _ _) hinv2.2.2.1
      dsimp only at hcp
      rw [← hset2] at hcp
      dsimp only at hcp
      obtain ⟨p1, p2, p3, p4, _, p6⟩ := hcp
      have hall : ∀ j, j < c.rxWindow → (bitmap ||| 1 <<< 0).testBit j = bit s2 (r.base.val + j) := by
        intro j hj
        rw [hbit, hbits j, s4 _ (by omega) (by omega)]
        by_cases h0 : j = 0
        · simp [h0]
        · simp [h0, hj]
      obtain ⟨d, hd⟩ : ∃ d, nb.val = r.base.val + d := ⟨nb.val - r.base.val, by omega⟩
      have hclear : d < c.rxWindow → (bitmap ||| 1 <<< 0).testBit d = false := by
        intro hdl
        rw [hall d hdl, ← hd, ← mem_bit hinv2 p1 (by omega)]
        exact p4 (by omega)
      have hn : lowOnes c.rxWindow (bitmap ||| 1 <<< 0) = d := by
        apply lowOnes_unique (by omega) _ hclear
        intro j hj
        rw [hall j (by omega), ← mem_bit hinv2 (by omega) (by omega)]
        exact p3 _ ⟨by omega, by omega⟩
      have h58 : s5.length = 8 := by omega
      refine ⟨nb, _, rfl, by rw [hn]; exact hd, ?_⟩
      rw [hn, hd]
      have hsl2 : arrivals (Array.from_slice (Array.from_slice r.arrived s2) s5) = s5 := hback _ _ h58
      apply arrived_shift hwin.2 (by omega)
      · rw [hsl2, ← hd, ← hlv]; exact hinv3
      · intro j hj
        rw [hsl2]
        by_cases hjw : j < c.rxWindow
        · rw [hall j hjw, ← mem_bit hinv2 (by omega) (by omega), ← mem_bit hinv3 (by omega) (by omega), p6]
          simp [hjw, show nb.val ≤ r.base.val + j by omega]
        · rw [hbit, hbits j]; simp [hjw, show j ≠ 0 by omega]
      · by_cases hdl : d < c.rxWindow
        · exact hclear hdl
        · rw [hbit, hbits d]; simp [hdl, show d ≠ 0 by omega]
  · have hne : psn.val ≠ r.base.val := fun hx => hp (UScalar.eq_of_val_eq hx)
    rw [ite_eq_right hp]
    simp only [lift, Array.to_slice_mut, bind_ok]
    apply WP.spec_bind hset
    rintro ⟨b, s2⟩ ⟨s1, s3, s4⟩
    dsimp only at s1 s3 s4 ⊢
    change WP.spec (if psn = r.base then _ else _) _
    rw [ite_eq_right hp]
    simp only [WP.spec_ok]
    have hsl : arrivals (Array.from_slice r.arrived s2) = s2 := hback _ _ (by omega)
    have hbit := or_bit bitmap (psn.val - r.base.val)
    have h0 : (bitmap ||| 1 <<< (psn.val - r.base.val)).testBit 0 = false := by
      rw [hbit, hhole]; simp; omega
    have hn : lowOnes c.rxWindow (bitmap ||| 1 <<< (psn.val - r.base.val)) = 0 :=
      lowOnes_unique (by omega) (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun _ => h0)
    refine ⟨r.base, _, rfl, by rw [hn]; rfl, ?_⟩
    rw [hn, Nat.shiftRight_zero]
    refine ⟨by rw [hsl]; exact s3, fun n => ?_, h0⟩
    rw [hsl, hbit, hbits n]
    by_cases hnw : n < c.rxWindow
    · rw [s4 _ (by omega) (by omega)]
      by_cases h5 : n = psn.val - r.base.val
      · simp [h5, show r.base.val + (psn.val - r.base.val) = psn.val by omega]; omega
      · simp [h5, hnw, show r.base.val + n ≠ psn.val by omega]
    · simp [hnw]; omega

/-! ## Whether a packet is missing -/

theorem word_zero (w : U64) : w.val = 0 ↔ ∀ b, b < 64 → w.val.testBit b = false := by
  constructor
  · intro h b _; rw [h]; exact Nat.zero_testBit b
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hb : b < 64
    · exact h b hb
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.hBounds (Nat.pow_le_pow_right (by decide) (by simpa using (by omega : 64 ≤ b))))

theorem has_hole_loop_spec (ws : Slice U64) : ∀ (n : Nat) (any : U64) (word : Usize), ws.length - word.val = n →
    falcon.has_hole_loop ws any word ⦃ r => r.val = 0 ↔ any.val = 0 ∧ ∀ i, word.val ≤ i → ∀ x, ws.val[i]? = some x → x.val = 0 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro any word hn
    unfold falcon.has_hole_loop
    have hsl : (Slice.len ws).val = ws.length := Slice.len_val _
    dsimp only
    rw [ite_eq_right (show ¬ word < Slice.len ws by show ¬ word.val < (Slice.len ws).val; omega)]
    simp only [WP.spec_ok]
    refine ⟨fun h => ⟨h, fun i hi x hx => ?_⟩, fun h => h.1⟩
    have := (List.getElem?_eq_some_iff.mp hx).1
    simp [Slice.length] at hn
    omega
  | succ n ih =>
    intro any word hn
    unfold falcon.has_hole_loop
    have hsl : (Slice.len ws).val = ws.length := Slice.len_val _
    dsimp only
    rw [ite_eq_left (show word < Slice.len ws by show word.val < (Slice.len ws).val; omega)]
    have hlt0 : word.val < ws.length := by omega
    step as ⟨x, hx⟩
    have hmax : ws.length ≤ Usize.max := by scalar_tac
    step as ⟨any1, hany1⟩
    step as ⟨w1, hw1⟩
    apply WP.spec_mono (ih any1 w1 (by omega))
    intro r hr
    rw [hr, hany1, UScalar.val_or, Nat.or_eq_zero_iff]
    have hlt : word.val < ws.val.length := by simpa [Slice.length] using (by omega : word.val < ws.length)
    have hxs : ws.val[word.val]? = some x := by rw [List.getElem?_eq_getElem hlt, hx]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi y hy => ?_⟩
      by_cases h4 : i = word.val
      · rw [h4, hxs, Option.some.injEq] at hy; rw [← hy]; exact h2
      · exact h3 i (by omega) y hy
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 _ (Nat.le_refl _) x hxs⟩, fun i hi y hy => h2 i (by omega) y hy⟩

theorem has_hole_spec {a : Array U64 8#usize} {base window bitmap : Nat} (h : ArrivedIs a base window bitmap) :
    falcon.has_hole (arrivals a) ⦃ r => r = (bitmap != 0) ⦄ := by
  unfold falcon.has_hole
  apply WP.spec_bind (has_hole_loop_spec (arrivals a) _ 0#u64 0#usize rfl)
  intro r hr
  simp only [WP.spec_ok]
  have hz : r = 0#u64 ↔ bitmap = 0 := by
    have h0 : r = 0#u64 ↔ r.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [h0, hr]
    have hbitw : ∀ w b, w < (arrivals a).length → sliceBit (arrivals a) w b = ((arrivals a).val[w]!).val.testBit b := by
      intro w b hw
      unfold sliceBit
      have hw' : w < (arrivals a).val.length := by simpa [Slice.length] using hw
      rw [testBit_bitAt]
      unfold wordVal
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hw']; rfl
    constructor
    · rintro ⟨_, h1⟩
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.zero_testBit, h.bits n]
      have hw := Nat.mod_lt ((base + n) / 64) h.inv.1
      have hb : bit (arrivals a) (base + n) = false := by
        unfold bit
        rw [hbitw _ _ hw]
        have hlt : (base + n) / 64 % (arrivals a).length < (arrivals a).val.length := by simpa [Slice.length] using hw
        have hx := h1 _ (Nat.zero_le _) _ (List.getElem?_eq_getElem hlt)
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hx]
        exact Nat.zero_testBit _
      rw [hb]; simp
    · intro h1
      refine ⟨rfl, fun i _ x hx => ?_⟩
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      have hi' : i < (arrivals a).length := by simpa [Slice.length] using hi
      rw [word_zero]
      intro b hb
      by_contra hc
      have hc : x.val.testBit b = true := by simpa using hc
      have hs : sliceBit (arrivals a) i b = true := by
        rw [hbitw i b hi', List.getElem!_eq_getElem?_getD, hx]; exact hc
      obtain ⟨o, e1, e2, e3, e4⟩ := h.inv.2.2.2.2 i hi' b hb hs
      have := h.bits (o - base)
      rw [h1, Nat.zero_testBit, show base + (o - base) = o by omega] at this
      unfold bit at this
      rw [e3, e4, hs] at this
      simp at this
      omega
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  exact not_congr hz

end FalconProof
