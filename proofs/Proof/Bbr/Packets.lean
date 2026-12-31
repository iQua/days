import Proof.Bbr.State

/-!
# The records of the packets

A record is six words; the last one holds P.tx_in_flight and four flags. The store keeps packet `i` in slot `i` modulo a
power of two. `view` is what it finds for packet `i`, and `packetOf` the packet of the specification that this record stands
for.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime

set_option linter.unusedSimpArgs false

/-! ## The word of the flags -/

theorem app_limited_val : bbr.packets.APP_LIMITED.val = 2 ^ 0 := by simp [bbr.packets.APP_LIMITED]
theorem delivered_val : bbr.packets.DELIVERED.val = 2 ^ 1 := by simp [bbr.packets.DELIVERED]
theorem lost_val : bbr.packets.LOST.val = 2 ^ 2 := by simp [bbr.packets.LOST]
theorem again_val : bbr.packets.AGAIN.val = 2 ^ 3 := by simp [bbr.packets.AGAIN]
theorem flag_bits_val : bbr.packets.FLAG_BITS.val = 4 := by simp [bbr.packets.FLAG_BITS]

theorem and_flag (word mask : U64) {i : ℕ} (h : mask.val = 2 ^ i) : ((word &&& mask) != 0#u64) = word.val.testBit i := by
  have value : (word &&& mask).val = (word.val.testBit i).toNat * 2 ^ i := by rw [UScalar.val_and, h, Nat.and_two_pow]
  have zero : (word &&& mask) = 0#u64 ↔ (word &&& mask).val = 0 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  cases bit : word.val.testBit i
  · rw [bit] at value
    have : (word &&& mask) = 0#u64 := zero.mpr (by rw [value]; simp)
    simp [this]
  · rw [bit] at value
    have : ¬ (word &&& mask) = 0#u64 := fun e => by
      have := zero.mp e
      rw [value] at this
      simp at this
    simpa using this

/-- The packet of the specification for record `p` of packet `i`. -/
def packetOf (f : bbr.Flow) (i : ℕ) (p : bbr.packets.Packet) : BbrSpec.Packet where
  start := i * f.smss.val
  stop := i * f.smss.val + min f.smss.val (f.total.val - i * f.smss.val)
  sendTime := p.send_time.val
  firstSendTime := p.first_send_time.val
  deliveredTime := p.delivered_time.val
  delivered := p.delivered.val
  lost := p.lost.val
  txInFlight := p.word.val / 16
  appLimited := p.word.val.testBit 0
  isDelivered := p.word.val.testBit 1
  isLost := p.word.val.testBit 2
  again := p.word.val.testBit 3

variable (f : bbr.Flow) (i : ℕ) (p : bbr.packets.Packet)

theorem packetOf_size : (packetOf f i p).size = min f.smss.val (f.total.val - i * f.smss.val) := by
  unfold BbrSpec.Packet.size packetOf; dsimp only; omega

theorem tx_in_flight_eq : ∃ x, bbr.packets.Packet.tx_in_flight p = ok x ∧ x.val = (packetOf f i p).txInFlight ∧
    x.val ≤ 1152921504606846976 := by
  have bound := u64_lt p.word
  refine ⟨⟨p.word.bv.ushiftRight 4⟩, ?_, ?_⟩
  · unfold bbr.packets.Packet.tx_in_flight
    simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight, flag_bits_val]
    rfl
  · have value : (⟨p.word.bv.ushiftRight 4⟩ : U64).val = p.word.val / 16 := by
      show (p.word.bv >>> 4).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [value]
    exact ⟨rfl, by omega⟩

theorem app_limited_eq : bbr.packets.Packet.app_limited p = ok (packetOf f i p).appLimited := by
  unfold bbr.packets.Packet.app_limited
  simp only [lift, bind_ok, and_flag _ _ app_limited_val]; rfl

theorem is_delivered_eq : bbr.packets.Packet.is_delivered p = ok (packetOf f i p).isDelivered := by
  unfold bbr.packets.Packet.is_delivered
  simp only [lift, bind_ok, and_flag _ _ delivered_val]; rfl

theorem is_lost_eq : bbr.packets.Packet.is_lost p = ok (packetOf f i p).isLost := by
  unfold bbr.packets.Packet.is_lost
  simp only [lift, bind_ok, and_flag _ _ lost_val]; rfl

theorem again_eq : bbr.packets.Packet.again p = ok (packetOf f i p).again := by
  unfold bbr.packets.Packet.again
  simp only [lift, bind_ok, and_flag _ _ again_val]; rfl

theorem in_flight_eq : bbr.packets.Packet.in_flight p = ok (packetOf f i p).inFlight := by
  have value : (p.word &&& (bbr.packets.DELIVERED ||| bbr.packets.LOST)).val =
      (p.word.val.testBit 1).toNat * 2 ^ 1 ||| (p.word.val.testBit 2).toNat * 2 ^ 2 := by
    rw [UScalar.val_and, UScalar.val_or, delivered_val, lost_val, Nat.and_or_distrib_left, Nat.and_two_pow, Nat.and_two_pow]
  unfold bbr.packets.Packet.in_flight
  simp only [lift, bind_ok]
  refine congrArg ok ?_
  show _ = (!p.word.val.testBit 1 && !p.word.val.testBit 2)
  simp only [eq_word, value]
  cases p.word.val.testBit 1 <;> cases p.word.val.testBit 2 <;> decide

/-- A flag is set, and the rest of the word stays. -/
theorem or_flag (word mask : U64) {j : ℕ} (h : mask.val = 2 ^ j) (small : j < 4) :
    (word ||| mask).val / 16 = word.val / 16 ∧
      ∀ k, (word ||| mask).val.testBit k = (word.val.testBit k || decide (k = j)) := by
  rw [UScalar.val_or, h]
  constructor
  · have : ∀ x : ℕ, x / 16 = x >>> 4 := fun x => (Nat.shiftRight_eq_div_pow x 4).symm
    rw [this, this, Nat.shiftRight_or_distrib]
    have : 2 ^ j >>> 4 = 0 := by
      have : 2 ^ j < 2 ^ 4 := Nat.pow_lt_pow_right (by decide) small
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt this
    rw [this, Nat.or_zero]
  · intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    exact congrArg _ (decide_eq_decide.mpr eq_comm)

theorem packetOf_delivered : packetOf f i { p with word := p.word ||| bbr.packets.DELIVERED } =
    { packetOf f i p with isDelivered := true } := by
  obtain ⟨tx, bits⟩ := or_flag p.word bbr.packets.DELIVERED delivered_val (by decide)
  unfold packetOf
  dsimp only
  rw [tx, bits, bits, bits, bits]
  simp

theorem packetOf_lost : packetOf f i { p with word := p.word ||| bbr.packets.LOST } =
    { packetOf f i p with isLost := true } := by
  obtain ⟨tx, bits⟩ := or_flag p.word bbr.packets.LOST lost_val (by decide)
  unfold packetOf
  dsimp only
  rw [tx, bits, bits, bits, bits]
  simp

/-- The word of a packet that leaves now. -/
theorem word_spec (tx : U64) (limited again : Bool) (small : tx.val < 1152921504606846976) :
    ∃ w, bbr.packets.Packet.impl.word tx limited again = ok w ∧ w.val / 16 = tx.val ∧ w.val.testBit 0 = limited ∧
      w.val.testBit 1 = false ∧ w.val.testBit 2 = false ∧ w.val.testBit 3 = again := by
  have shift : tx <<< bbr.packets.FLAG_BITS = ok (⟨tx.bv.shiftLeft 4⟩ : U64) := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, flag_bits_val]
    rfl
  have value : (⟨tx.bv.shiftLeft 4⟩ : U64).val = tx.val * 16 := by
    show (tx.bv <<< 4).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    show tx.val * 2 ^ 4 % 2 ^ 64 = _
    omega
  have low : ∀ k < 4, (tx.val * 16).testBit k = false := by
    intro k hk
    have : tx.val * 16 = tx.val * 2 ^ 4 := rfl
    rw [this, Nat.testBit_mul_two_pow]
    simp; omega
  unfold bbr.packets.Packet.impl.word
  rw [shift, bind_ok]
  generalize (⟨tx.bv.shiftLeft 4⟩ : U64) = x at value ⊢
  have same : ∀ y : U64, y = y ||| 0#u64 := fun y => UScalar.eq_of_val_eq (by rw [UScalar.val_or]; exact (Nat.or_zero _).symm)
  have first : ∃ y : U64, (do
      let i1 ← if limited then ok bbr.packets.APP_LIMITED else ok 0#u64
      lift (x ||| i1) : Result U64) = ok y ∧ y.val / 16 = tx.val ∧
      ∀ k < 4, y.val.testBit k = (limited && decide (k = 0)) := by
    cases limited
    · refine ⟨x, ?_, by omega, fun k hk => by rw [value, low k hk]; rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift, ← same]
    · obtain ⟨tx', bits⟩ := or_flag x bbr.packets.APP_LIMITED app_limited_val (by decide)
      refine ⟨x ||| bbr.packets.APP_LIMITED, ?_, by omega, fun k hk => by rw [bits, value, low k hk]; rfl⟩
      simp only [↓reduceIte, bind_ok, lift]
  obtain ⟨y, run, high, bits⟩ := first
  have runs : ∀ g : U64 → Result U64, (do
      let i1 ← if limited then ok bbr.packets.APP_LIMITED else ok 0#u64
      let i2 ← lift (x ||| i1)
      g i2) = g y := by
    intro g
    cases limited
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift, Result.ok.injEq] at run ⊢
      rw [run]
    · simp only [↓reduceIte, bind_ok, lift, Result.ok.injEq] at run ⊢
      rw [run]
  rw [runs]
  cases again
  · refine ⟨y, ?_, high, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, ← same]
    all_goals (rw [bits _ (by decide)]; simp)
  · obtain ⟨tx', bits'⟩ := or_flag y bbr.packets.AGAIN again_val (by decide)
    refine ⟨y ||| bbr.packets.AGAIN, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, bind_ok]
    all_goals (rw [bits', bits _ (by decide)]; simp)

end BbrProof
