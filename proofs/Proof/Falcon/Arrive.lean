import Proof.Falcon.Receiver
import Proof.Falcon.Reply

/-!
# A data packet arrives at a Falcon receiver, and the replies
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime SelectiveProof
open SelectiveSpec (mem encodeSackBits)
open FalconSpec

/-- The packets that have arrived. -/
def arrivedCount (c : Config) (R : FalconSpec.Receiver) : Nat :=
  (List.range c.packets).countP fun x => decide (x < R.base) || R.bitmap.testBit (x - R.base)

/-- The host's posted event is distinct from the coalescing deadline in the specification. -/
def ackTimer (r : falcon.FalconReceiver) : event.PayloadId × Bool :=
  (r.ack_timer_payload, r.ack_timer_armed)

structure RecvIs (T : Nat) (r : falcon.FalconReceiver) (c : Config) (R : FalconSpec.Receiver) : Prop where
  params : Params r.config c
  mtu : r.mtu_bytes.val = c.swift.mtuBytes
  total : r.total_bytes.val = c.swift.totalBytes
  packets : r.packets.val = c.packets
  ema : r.ema_q16.val = c.swift.emaQ16
  base : r.base.val = R.base
  arrived : ArrivedIs r.arrived R.base c.rxWindow R.bitmap
  baseLe : R.base ≤ c.packets
  inside : ∀ n, R.bitmap.testBit n = true → R.base + n < c.packets
  t1 : r.t1_ns.val = R.t1Ns
  t2 : r.t2_ns.val = R.t2Ns
  t2Le : R.t2Ns ≤ SwiftSpec.maxSwiftTimeNs
  label : r.label.val = R.label
  own : r.own = R.own
  ackDue : r.ack_due_ns.map (·.val) = R.ackDueNs.map (min · never)
  pool : PoolIs T r.pool c R.pool
  heldLe : R.pool.held.length ≤ c.rxPackets
  /-- Every packet in the buffer has arrived. -/
  count : R.pool.held.length ≤ arrivedCount c R

variable {T : Nat} {r : falcon.FalconReceiver} {c : Config} {R : FalconSpec.Receiver}

theorem RecvIs.ringRoom (h : RecvIs T r c R) : R.pool.held.length ≤ r.pool.ring.length := by
  have h1 := h.pool.entries
  have h2 := h.count
  have h3 := h.heldLe
  have h4 : arrivedCount c R ≤ c.packets := by
    unfold arrivedCount; exact (List.countP_le_length).trans (by simp)
  omega

/-! ## Packets leave the buffer -/

theorem drained_facts (c : Config) (now : Nat) : ∀ (n : Nat) (P : Pool), (drained c now n P).held.length ≤ P.held.length := by
  intro n
  induction n with
  | zero => intro P; exact Nat.le_refl _
  | succ n ih =>
    intro P
    unfold drained
    split
    · refine (ih _).trans ?_
      unfold Pool.drain
      rcases hP : P.held with _ | ⟨x, rest⟩
      · simp [hP]
      · show rest.length ≤ _; simp
    · exact Nat.le_refl _

/-- The state of the specification after the events of the buffer before `now`. -/
def Receiver.before (c : Config) (now : Nat) (R : FalconSpec.Receiver) : FalconSpec.Receiver := { R with pool := Pool.before c now R.pool }

theorem drain_before_spec (hc : RxConfig c) (h : RecvIs T r c R) (now : U64) (hT : T ≤ now.val) :
    falcon.drain_before r now ⦃ r' => (∃ p, r' = { r with pool := p }) ∧ RecvIs now.val r' c (Receiver.before c now.val R) ∧
      (∀ x ∈ (Receiver.before c now.val R).pool.held, now.val ≤ x.finishNs) ⦄ := by
  unfold falcon.drain_before
  apply WP.spec_bind (drain_before_loop_spec hc now r.ema_q16 h.ema _ T r.pool R.pool h.pool h.ringRoom rfl hT)
  rintro ⟨a, b, d, e, f, g, ring⟩ ⟨h1, h2, h3⟩
  change WP.spec (ok _) _
  rw [WP.spec_ok]
  have hl := drained_facts c now.val R.pool.held.length R.pool
  refine ⟨⟨_, rfl⟩, { h with
    pool := h1
    heldLe := hl.trans h.heldLe
    count := hl.trans h.count }, ?_⟩
  exact drained_after now.val _ R.pool rfl h.pool.mono

/-! ## The replies -/

/-- The reply that the receiver hands to its card. The card replaces the time `T2` by `T3 - T2`. -/
structure ReplyBuilt (a : falcon.FalconReply) (e : Reply) : Prop where
  kind : match a.kind, e.kind with
    | .Ack, .back => True
    | .Nack, .nack psn => a.header.acknowledgment.val / 2 ^ 32 = psn
    | .ExtendedAck, .eack bitmap own => bitmap = bitmapOf a.bitmap ∧ own = decide (a.header.acknowledgment.val / 2 ^ 32 ≠ 0)
    | _, _ => False
  base : e.base = a.header.acknowledgment.val % 2 ^ 32
  t1 : e.t1Ns = a.header.t1_ns.val
  valid : SwiftProof.ackMetaValidNat a.header.meta.val = true
  waiting : SwiftProof.ackMetaDepartedNat a.header.meta.val = false
  t2 : SwiftProof.ackMetaTimeNat a.header.meta.val = e.t2Ns
  level : SwiftProof.ackMetaLevelNat a.header.meta.val = e.rxLevel

theorem reply_word_spec (base detail : U64) (h1 : base.val < 2 ^ 32) (h2 : detail.val < 2 ^ 32) :
    falcon.reply_word base detail ⦃ x => x.val = 2 ^ 32 * detail.val + base.val ⦄ := by
  unfold falcon.reply_word
  obtain ⟨y, hy, yv⟩ := success (U64.ShiftLeft_IScalar_spec (x := detail) (y := 32#i32) (by decide) (by decide))
  rw [hy]
  simp only [bind_ok, WP.spec_ok]
  have hs : y.val = detail.val <<< 32 := by
    rw [yv.1]
    apply Nat.mod_eq_of_lt
    rw [show (32#i32).toNat = 32 from rfl, Nat.shiftLeft_eq]
    have : detail.val * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
    scalar_tac
  rw [UScalar.val_or, hs, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, Nat.mul_comm]

theorem reply_of_spec (hc : RxConfig c) (h : RecvIs T r c R) (kind : falcon.FalconReplyKind) (detail : U64) (hd : detail.val < 2 ^ 32)
    (bitmap : Array U64 2#usize) (k : ReplyKind)
    (hk : match kind, k with
      | .Ack, .back => True
      | .Nack, .nack psn => detail.val = psn
      | .ExtendedAck, .eack bits own => bits = bitmapOf bitmap ∧ own = decide (detail.val ≠ 0)
      | _, _ => False) :
    falcon.reply_of r kind detail bitmap ⦃ a => ReplyBuilt a (R.reply c k) ⦄ := by
  unfold falcon.reply_of
  have hp := hc.packets
  have hb := h.baseLe
  have hbv := h.base
  step with reply_word_spec r.base detail (by omega) hd as ⟨w, hw⟩
  step with pool_level_spec h.pool h.params.rxPackets h.params.rxBytes as ⟨l, hl, hll⟩
  obtain ⟨m, hm, m1, m2, m3, m4⟩ := SwiftProof.pack_ack_meta_refines r.t2_ns l false (by rw [h.t2]; exact h.t2Le) hll
  rw [show RustSwift.swift.pack_ack_meta = swift.pack_ack_meta by with_unfolding_all rfl] at hm
  rw [hm, bind_ok]
  simp only [WP.spec_ok]
  have hdiv : w.val / 2 ^ 32 = detail.val := by rw [hw]; omega
  constructor
  case kind =>
    revert hk
    cases kind <;> cases k <;> simp only [Receiver.reply, false_implies, imp_self, true_implies] <;> intro hk
    · rw [hdiv]; exact hk
    · rw [hdiv]; exact hk
  case base => show R.base = w.val % 2 ^ 32; omega
  case t1 => exact h.t1.symm
  case valid => exact m1
  case waiting => exact m4
  case t2 => show SwiftProof.ackMetaTimeNat m.val = R.t2Ns; rw [m2, h.t2]
  case level => show SwiftProof.ackMetaLevelNat m.val = R.pool.level c; rw [m3, hl]

/-- The bitmap of an EACK. -/
theorem sack_bits (h : RecvIs T r c R) (hc : RxConfig c) (start limit m : U64) (off : Nat) (hs : start.val = R.base + off)
    (hl : limit.val = R.base + c.rxWindow)
    (hm : m.val = encodeSackBits (sliceSet (arrivals r.arrived) R.base (R.base + c.rxWindow)) start.val limit.val) (j : Nat) :
    m.val.testBit j = (decide (j < 64) && R.bitmap.testBit (off + j)) := by
  by_cases hj : j < 64
  · have := encodeSackBits_bit (sliceSet (arrivals r.arrived) R.base (R.base + c.rxWindow)) start.val limit.val j hj
    rw [← hm] at this
    rw [testBit_bitAt]
    unfold bitAt
    rw [this, h.arrived.bits (off + j), hs, hl]
    by_cases hlt : off + j < c.rxWindow
    · rw [Nat.add_assoc, mem_bit h.arrived.inv (by omega) (by omega)]
      simp [hj, hlt]
    · simp [hlt]; omega
  · have : m.val.testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le m.hBounds (Nat.pow_le_pow_right (by decide) (by simpa using (by omega : 64 ≤ j)))
    simp [this, hj]

theorem receiver_ack_spec (hc : RxConfig c) (h : RecvIs T r c R) (eack : Bool) :
    falcon.acknowledge r eack ⦃ a r' =>
      ReplyBuilt a (R.ack c eack).2 ∧ RecvIs T r' c (R.ack c eack).1 ∧ ackTimer r' = ackTimer r ⦄ := by
  unfold falcon.acknowledge
  have hw := hc.rxWindow
  have hbv := h.base
  have hp := hc.packets
  have hb := h.baseLe
  have hcast : (UScalar.cast .U64 r.config.rx_window).val = c.rxWindow := by rw [← h.params.rxWindow]; simp
  refine WP.spec_bind (Pₘ := fun x => x = (r, eack || R.bitmap != 0 || R.own)) ?_ ?_
  · cases eack
    · rw [ite_eq_right (by simp)]
      have hown := h.own
      cases hro : r.own
      · rw [hro] at hown
        simp only [Bool.false_eq_true, if_false, lift, bind_ok]
        apply WP.spec_bind (has_hole_spec h.arrived)
        intro b hb
        simp only [WP.spec_ok]
        rw [hb, ← hown]; simp
      · rw [hro] at hown
        simp only [if_true, bind_ok, WP.spec_ok]
        rw [← hown]; simp
    · simp
  rintro x rfl
  dsimp only
  have hnext : ∀ (q : falcon.FalconReceiver), q = { r with own := false, ack_due_ns := none } → RecvIs T q c (R.ack c eack).1 := by
    rintro q rfl
    exact { h with own := rfl, ackDue := rfl }
  have hsnd : (R.ack c eack).2 = R.reply c (if (eack || R.bitmap != 0 || R.own) = true then .eack (R.bitmap % 2 ^ FalconSpec.bitmapBits) R.own
      else .back) := rfl
  rw [hsnd]
  change WP.spec (if (eack || R.bitmap != 0 || R.own) = true then _ else _) _
  apply spec_if <;> intro
  case isTrue hx =>
    rw [ite_eq_left hx]
    simp only [lift, bind_ok]
    step as ⟨limit, hlimit⟩
    have hlim : limit.val = R.base + c.rxWindow := by omega
    have hinv := h.arrived.inv
    have hlen := arrivals_length r.arrived
    obtain ⟨lo, hlo, lov⟩ := ring_extract_sack_refines (arrivals r.arrived) r.base limit hinv (by omega) (by omega)
    change WP.spec (Std.bind (roce_selective.ring_extract_sack (arrivals r.arrived) r.base limit) _) _
    rw [hlo, bind_ok]
    step as ⟨b64, hb64⟩
    obtain ⟨hi, hhi, hiv⟩ := ring_extract_sack_refines (arrivals r.arrived) b64 limit hinv (by omega) (by omega)
    change WP.spec (Std.bind (roce_selective.ring_extract_sack (arrivals r.arrived) b64 limit) _) _
    rw [hhi, bind_ok]
    have hob : (UScalar.cast_fromBool .U64 r.own).val = if R.own then 1 else 0 := by
      rw [h.own]; cases R.own <;> simp
    have hbits : R.bitmap % 2 ^ FalconSpec.bitmapBits = bitmapOf (Array.make 2#usize [lo, hi]) := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_mod_two_pow, bitmap_testBit]
      have e0 : (Array.make 2#usize [lo, hi]).val[0]! = lo := rfl
      have e1 : (Array.make 2#usize [lo, hi]).val[1]! = hi := rfl
      rw [e0, e1, sack_bits h hc r.base limit lo 0 (by omega) hlim lov, sack_bits h hc b64 limit hi 64 (by omega) hlim hiv]
      unfold FalconSpec.bitmapBits
      by_cases h1 : n < 64
      · simp [h1, show n < 128 by omega]
      · by_cases h2 : n < 128
        · simp [h1, h2, show n - 64 < 64 by omega, show 64 + (n - 64) = n by omega]
        · simp [h1, h2, show ¬ n - 64 < 64 by omega]
    apply WP.spec_bind (reply_of_spec hc h .ExtendedAck (UScalar.cast_fromBool .U64 r.own) (by rw [hob]; split <;> decide)
      (Array.make 2#usize [lo, hi]) (.eack (R.bitmap % 2 ^ FalconSpec.bitmapBits) R.own)
      ⟨hbits, by rw [hob]; cases R.own <;> simp⟩)
    intro a ha
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    exact ⟨ha, hnext _ rfl, rfl⟩
  case isFalse hx =>
    rw [ite_eq_right hx]
    apply WP.spec_bind (reply_of_spec hc h .Ack 0#u64 (by decide) _ .back (by trivial))
    intro a ha
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    exact ⟨ha, hnext _ rfl, rfl⟩

/-! ## What the bits of a packet ask for -/

def verdictOf : falcon.FalconVerdict → Verdict
  | .Accept => .accept
  | .Duplicate => .duplicate
  | .Outside => .outside
  | .NoRoom => .noRoom

def ReplyMaybe : Option falcon.FalconReply → Option Reply → Prop
  | none, none => True
  | some a, some e => ReplyBuilt a e
  | _, _ => False

theorem answer_spec (hc : RxConfig c) (h : RecvIs T r c R) (v : falcon.FalconVerdict) (now : U64) (atOnce eack : Bool) :
    falcon.answer r v now atOnce eack ⦃ a r' =>
      a.verdict = v ∧ a.completed = false ∧ ReplyMaybe a.reply (R.answer c (verdictOf v) now.val atOnce eack).reply ∧
        RecvIs T r' c (R.answer c (verdictOf v) now.val atOnce eack).receiver ∧ r'.packets = r.packets ∧
        (R.answer c (verdictOf v) now.val atOnce eack).verdict = verdictOf v ∧
        (R.answer c (verdictOf v) now.val atOnce eack).receiver.base = R.base ∧ ackTimer r' = ackTimer r ⦄ := by
  unfold falcon.answer Receiver.answer
  cases atOnce
  · simp only [Bool.false_eq_true, if_false]
    have hdue := h.ackDue
    rcases hro : r.ack_due_ns with _ | d
    · rw [hro] at hdue
      have hn : R.ackDueNs = none := by
        rcases hR : R.ackDueNs with _ | x
        · rfl
        · rw [hR] at hdue; simp at hdue
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, lift, bind_ok]
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      refine ⟨by trivial, by trivial, by trivial, { h with ackDue := ?_ }, by trivial, by trivial, by trivial, rfl⟩
      simp only [Receiver.coalesce, Option.map_some, sat_add, h.params.ackTimeout, hn, Option.getD_none]
    · rw [hro] at hdue
      obtain ⟨x, hx⟩ : ∃ x, R.ackDueNs = some x := by
        rcases hR : R.ackDueNs with _ | x
        · rw [hR] at hdue; simp at hdue
        · exact ⟨x, rfl⟩
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      refine ⟨by trivial, by trivial, by trivial, { h with ackDue := ?_ }, by trivial, by trivial, by trivial, rfl⟩
      show r.ack_due_ns.map _ = some _
      rw [hro, hdue, hx]; rfl
  · simp only [if_true]
    apply WP.spec_bind (receiver_ack_spec hc h eack)
    rintro ⟨a, r'⟩ ⟨h1, h2, ht⟩
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    refine ⟨by trivial, by trivial, h1, h2, ?_, by trivial, by trivial, ht⟩
    apply UScalar.eq_of_val_eq
    rw [h2.packets, h.packets]

/-! ## A data packet arrives -/

theorem verdict_of_spec (hc : RxConfig c) (h : RecvIs T r c R) (psn bytes : U64) (p : DataPacket) (h1 : psn.val = p.psn)
    (h2 : bytes.val = p.bytes) : falcon.verdict_of r psn bytes ⦃ v => verdictOf v = R.verdict c p ⦄ := by
  unfold falcon.verdict_of Receiver.verdict
  have hbv := h.base
  have hp := hc.packets
  have hb := h.baseLe
  have hw := hc.rxWindow
  have hcast : (UScalar.cast .U64 r.config.rx_window).val = c.rxWindow := by rw [← h.params.rxWindow]; simp
  split
  case isTrue hlt =>
    have hlt : psn.val < r.base.val := hlt
    rw [ite_eq_left (show p.psn < R.base by omega)]
    simp [verdictOf]
  case isFalse hge =>
  have hge : ¬ psn.val < r.base.val := hge
  rw [ite_eq_right (show ¬ p.psn < R.base by omega)]
  simp only [lift, bind_ok]
  step as ⟨limit, hlimit⟩
  split
  case isTrue hge2 =>
    have hge2 : limit.val ≤ psn.val := hge2
    rw [ite_eq_left (show p.psn ≥ R.base + c.rxWindow by omega)]
    simp [verdictOf]
  case isFalse hlt2 =>
  have hlt2 : ¬ limit.val ≤ psn.val := hlt2
  rw [ite_eq_right (show ¬ p.psn ≥ R.base + c.rxWindow by omega)]
  have ht := ring_test_refines (arrivals r.arrived) psn h.arrived.inv.1 h.arrived.inv.2.1
  change WP.spec (Std.bind (roce_selective.ring_test (arrivals r.arrived) psn) _) _
  rw [ht, bind_ok]
  have hbit : R.bitmap.testBit (p.psn - R.base) =
      sliceBit (arrivals r.arrived) ((psn.val / 64) % (arrivals r.arrived).length) (psn.val % 64) := by
    rw [h.arrived.bits, show R.base + (p.psn - R.base) = psn.val by omega]
    simp only [show p.psn - R.base < c.rxWindow by omega, decide_true, Bool.true_and]
    rfl
  rw [hbit]
  split
  case isTrue hb1 => simp [verdictOf]
  case isFalse hb1 =>
    step with has_room_spec h.pool h.params.rxPackets h.params.rxBytes bytes as ⟨room, hroom⟩
    rw [h2] at hroom
    rw [hroom]
    cases R.pool.hasRoom c p.bytes <;> simp [verdictOf]

theorem countP_insert {f g : Nat → Bool} {a : Nat} (hf : f a = false) (hg : ∀ x, g x = (f x || decide (x = a))) :
    ∀ n, a < n → (List.range n).countP g = (List.range n).countP f + 1 := by
  have hsame : ∀ n, n ≤ a → (List.range n).countP g = (List.range n).countP f := by
    intro n hn
    apply List.countP_congr
    intro x hx
    rw [List.mem_range] at hx
    rw [hg]; simp [show x ≠ a by omega]
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_singleton, List.countP_singleton]
    by_cases hn : a = n
    · subst hn
      rw [hsame _ (Nat.le_refl _), hf, hg, hf]; simp
    · rw [ih (by omega), hg]
      simp [show n ≠ a by omega]
      omega

/-- The packet is in the buffer and marked. -/
theorem accept_spec (hc : RxConfig c) (h : RecvIs T r c R) (psn bytes now : U64) (p : DataPacket) (h1 : psn.val = p.psn)
    (h2 : bytes.val = p.bytes) (hlt : p.psn < c.packets) (hv : R.verdict c p = .accept) (hT : T = now.val)
    (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) (hb : p.bytes ≤ c.swift.mtuBytes) (hold : ∀ x ∈ R.pool.held, now.val ≤ x.finishNs) :
    falcon.add_to_pool r now bytes ⦃ x => ∃ r1, x = (.Ok (), r1) ∧ falcon.mark_arrived r1 psn ⦃ r2 =>
      RecvIs now.val r2 c { R.mark c p.psn with pool := R.pool.add c now.val p.bytes } ∧
      r2.packets = r.packets ∧ ackTimer r2 = ackTimer r ⦄ ⦄ := by
  unfold Receiver.verdict at hv
  split at hv
  · cases hv
  rename_i hge
  split at hv
  · cases hv
  rename_i hlt2
  split at hv
  · cases hv
  rename_i hbit
  split at hv
  · cases hv
  rename_i hroom
  have hbit : R.bitmap.testBit (p.psn - R.base) = false := by simpa using hbit
  have hroom : R.pool.hasRoom c p.bytes = true := by simpa using hroom
  unfold Pool.hasRoom at hroom
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hroom
  have hbv := h.base
  have hp := hc.packets
  have hble := h.baseLe
  -- One more packet has arrived.
  have hcount : arrivedCount c { R.mark c p.psn with pool := R.pool.add c now.val p.bytes } = arrivedCount c R + 1 := by
    unfold arrivedCount
    apply countP_insert (a := p.psn) (by simp [hbit]; omega) _ _ hlt
    intro x
    unfold Receiver.mark
    dsimp only
    have key : ∀ n, (∀ j, j < n → (R.bitmap ||| 1 <<< (p.psn - R.base)).testBit j = true) →
        (decide (x < R.base + n) || ((R.bitmap ||| 1 <<< (p.psn - R.base)) >>> n).testBit (x - (R.base + n))) =
          (decide (x < R.base) || R.bitmap.testBit (x - R.base) || decide (x = p.psn)) := by
      intro n l2
      by_cases h3 : x < R.base
      · simp [h3, show x < R.base + n by omega]
      · have hor := or_bit R.bitmap (p.psn - R.base) (x - R.base)
        have heq : (x - R.base = p.psn - R.base) ↔ x = p.psn := by omega
        simp only [heq] at hor
        by_cases h4 : x < R.base + n
        · have := l2 (x - R.base) (by omega)
          rw [hor] at this
          simp only [h4, h3, decide_true, decide_false, Bool.true_or, Bool.false_or]
          exact this.symm
        · rw [Nat.testBit_shiftRight, show n + (x - (R.base + n)) = x - R.base by omega, hor]
          simp [h3, h4]
    exact key _ (lowOnes_spec c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base))).2.1
  have hless : arrivedCount c R < c.packets := by
    have : arrivedCount c { R.mark c p.psn with pool := R.pool.add c now.val p.bytes } ≤ c.packets := by
      unfold arrivedCount; exact (List.countP_le_length).trans (by simp)
    omega
  have hroom2 : R.pool.held.length < r.pool.ring.length := by
    have h3 := h.pool.entries
    have h4 := h.count
    omega
  apply WP.spec_mono (add_to_pool_spec hc h.pool hroom2 h.params.rxService h.ema now bytes (by omega) hnow (by omega) (by omega) hold)
  rintro x ⟨q, rfl, hq, hql⟩
  refine ⟨_, rfl, ?_⟩
  have hm := mark_arrived_spec hc { r with pool := q } R.bitmap (by show ArrivedIs r.arrived r.base.val _ _; rw [hbv]; exact h.arrived)
    h.params.rxWindow (by show r.base.val < _; omega) psn (by show r.base.val ≤ _; omega) (by show _ < r.base.val + _; omega)
  apply WP.spec_mono hm
  rintro r2 ⟨b, a, rfl, hb1, ha⟩
  dsimp only at hb1 ha
  have hx : psn.val - r.base.val = p.psn - R.base := by omega
  rw [hx] at hb1 ha
  rw [h2] at hq
  have hlow := lowOnes_spec c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base))
  have hinside : ∀ n, (R.bitmap ||| 1 <<< (p.psn - R.base)).testBit n = true → R.base + n < c.packets := by
    intro n hn
    rw [or_bit, Bool.or_eq_true, decide_eq_true_eq] at hn
    rcases hn with hn | hn
    · exact h.inside n hn
    · omega
  have hnb : b.val = R.base + lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base)) := by rw [hb1, hbv]
  refine ⟨?_, rfl, rfl⟩
  constructor
  case params => exact h.params
  case mtu => exact h.mtu
  case total => exact h.total
  case packets => exact h.packets
  case ema => exact h.ema
  case base => exact hnb
  case arrived =>
    show ArrivedIs a (R.base + lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base))) c.rxWindow _
    rw [← hnb]; exact ha
  case baseLe =>
    show R.base + lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base)) ≤ c.packets
    by_cases h0 : lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base)) = 0
    · omega
    · have := hinside _ (hlow.2.1 (lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base)) - 1) (by omega))
      omega
  case inside =>
    intro n hn
    have hn : ((R.bitmap ||| 1 <<< (p.psn - R.base)) >>> lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base))).testBit n = true := hn
    rw [Nat.testBit_shiftRight] at hn
    have := hinside _ hn
    show R.base + lowOnes c.rxWindow (R.bitmap ||| 1 <<< (p.psn - R.base)) + n < c.packets
    omega
  case t1 => exact h.t1
  case t2 => exact h.t2
  case t2Le => exact h.t2Le
  case label => exact h.label
  case own => exact h.own
  case ackDue => exact h.ackDue
  case pool => exact hq
  case heldLe =>
    show (R.pool.held ++ _).length ≤ _
    rw [List.length_append, List.length_singleton]; omega
  case count =>
    show (R.pool.held ++ _).length ≤ _
    rw [hcount, List.length_append, List.length_singleton]
    have := h.count; omega

/-- The packet of the code is the packet of the specification. -/
structure DataIs (h : falcon.FalconDataHeader) (bytes : U64) (label : U32) (p : DataPacket) : Prop where
  psn : h.psn.val = p.psn
  bytes : bytes.val = p.bytes
  t1 : h.t1_ns.val = p.t1Ns
  ack : h.ack_request = p.ackRequest
  eack : h.eack_request = p.eackRequest
  label : label.val = p.label

/-- What the step gives: a refusal without a change, or the result and the new state. -/
def DataStep (now : Nat) (r : falcon.FalconReceiver) (c : Config)
    (x : core.result.Result falcon.FalconArrival falcon.FalconRefusal × falcon.FalconReceiver) : Except Refusal DataResult → Prop
  | .error _ => x = (.Err .Invalid, r)
  | .ok d => ∃ a, x.1 = .Ok a ∧ verdictOf a.verdict = d.verdict ∧ ReplyMaybe a.reply d.reply ∧
      (a.completed = true ↔ d.verdict = .accept ∧ d.receiver.base = c.packets) ∧
      RecvIs now x.2 c d.receiver ∧ ackTimer x.2 = ackTimer r

/-- **A data packet arrives.** -/
theorem on_data_spec (hc : RxConfig c) (h : RecvIs T r c R) (now bytes : U64) (header : falcon.FalconDataHeader) (label : U32)
    (p : DataPacket) (hd : DataIs header bytes label p) (hT : T ≤ now.val) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) :
    falcon.on_data r now bytes header label ⦃ x => DataStep now.val r c x (onData c (Receiver.before c now.val R) now.val p) ⦄ := by
  unfold falcon.on_data
  rw [max_time, bind_ok]
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  apply spec_if <;> intro
  case isTrue hgt =>
    have : (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < now.val := hgt
    rw [max_time_val] at this; omega
  case isFalse _ =>
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  have hpk := h.packets
  have hpsn : (UScalar.cast .U64 header.psn).val = p.psn := by rw [← d1]; simp
  simp only [lift, bind_ok]
  unfold onData
  apply spec_if <;> intro
  case isTrue hge =>
    have hge : r.packets.val ≤ (UScalar.cast .U64 header.psn).val := hge
    rw [ite_eq_left (show p.psn ≥ c.packets ∨ p.bytes ≠ c.bytesOf p.psn ∨ p.t1Ns > now.val from .inl (by omega))]
    simp only [WP.spec_ok]; rfl
  case isFalse hlt =>
  have hlt : ¬ r.packets.val ≤ (UScalar.cast .U64 header.psn).val := hlt
  have hm := hc.mtu
  have hlp : p.psn < c.packets := by omega
  have hle : p.psn * c.swift.mtuBytes ≤ c.swift.totalBytes := by
    unfold Config.packets SwiftSpec.packetsForBytes SwiftSpec.divCeil at hlp
    rw [ite_eq_right (by omega), Nat.lt_div_iff_mul_lt hm] at hlp
    rw [Nat.mul_comm] at hlp ⊢
    omega
  have hmax : r.total_bytes.val ≤ U64.max := by scalar_tac
  obtain ⟨i, hi, iv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 header.psn) (y := r.mtu_bytes) (by
    rw [hpsn, h.mtu]; have := h.total; omega))
  obtain ⟨sz, hsz, szv⟩ := SwiftProof.packet_size_refines r.mtu_bytes r.total_bytes i (by rw [iv, hpsn, h.mtu, h.total]; exact hle)
  rw [show RustSwift.swift.packet_size = swift.packet_size by with_unfolding_all rfl] at hsz
  rw [hi, bind_ok, hsz, bind_ok]
  have szv : sz.val = c.bytesOf p.psn := by rw [szv, iv, hpsn, h.mtu, h.total]; rfl
  apply spec_if <;> intro
  case isTrue hne =>
    have hne : bytes.val ≠ sz.val := fun hx => by
      have : bytes = sz := UScalar.eq_of_val_eq hx
      simp [this] at hne
    rw [ite_eq_left (show p.psn ≥ c.packets ∨ p.bytes ≠ c.bytesOf p.psn ∨ p.t1Ns > now.val from .inr (.inl (by omega)))]
    simp only [WP.spec_ok]; rfl
  case isFalse heq =>
  have heq : bytes.val = sz.val := by
    have : bytes = sz := by
      by_contra hx; exact heq (by simpa using hx)
    rw [this]
  apply spec_if <;> intro
  case isTrue hgt =>
    have hgt : now.val < header.t1_ns.val := hgt
    rw [ite_eq_left (show p.psn ≥ c.packets ∨ p.bytes ≠ c.bytesOf p.psn ∨ p.t1Ns > now.val from .inr (.inr (by omega)))]
    simp only [WP.spec_ok]; rfl
  case isFalse hle2 =>
  have hle2 : ¬ now.val < header.t1_ns.val := hle2
  rw [ite_eq_right (show ¬ (p.psn ≥ c.packets ∨ p.bytes ≠ c.bytesOf p.psn ∨ p.t1Ns > now.val) by omega)]
  apply WP.spec_bind (drain_before_spec hc h now hT)
  rintro r1 ⟨⟨_, hr1⟩, h1, hold⟩
  have ht1 : ackTimer r1 = ackTimer r := by rw [hr1]; rfl
  generalize Receiver.before c now.val R = Q at h1 hold ⊢
  have h2 : RecvIs now.val { r1 with t1_ns := header.t1_ns, t2_ns := now, label := label } c
      { Q with t1Ns := p.t1Ns, t2Ns := now.val, label := p.label } :=
    { h1 with t1 := d3, t2 := rfl, t2Le := hnow, label := d6 }
  dsimp only
  generalize hr2 : ({ r1 with t1_ns := header.t1_ns, t2_ns := now, label := label } : falcon.FalconReceiver) = r2 at h2
  have ht2 : ackTimer r2 = ackTimer r := by rw [← hr2]; exact ht1
  generalize hQ2 : ({ Q with t1Ns := p.t1Ns, t2Ns := now.val, label := p.label } : FalconSpec.Receiver) = Q2 at h2 ⊢
  have hpool : Q2.pool = Q.pool := by rw [← hQ2]
  apply WP.spec_bind (verdict_of_spec hc h2 (UScalar.cast .U64 header.psn) bytes p hpsn d2)
  intro v hv
  rw [← hv]
  have hfin : ∀ {a : falcon.FalconArrival} {v : falcon.FalconVerdict} {x : DataResult}, v ≠ .Accept → a.completed = false →
      x.verdict = verdictOf v → (a.completed = true ↔ x.verdict = .accept ∧ x.receiver.base = c.packets) := by
    intro a v x h1 h2 h3
    rw [h2, h3]
    cases v <;> simp [verdictOf] at h1 ⊢
  cases v with
  | Duplicate =>
    change WP.spec (Std.bind (falcon.answer r2 .Duplicate now
      header.eack_request header.eack_request) _) _
    apply WP.spec_bind (answer_spec hc h2 .Duplicate now header.eack_request header.eack_request)
    rintro ⟨a, r3⟩ ⟨a1, a2, a3, a4, _, a6, _, ht⟩
    change WP.spec (ok _) _
    rw [WP.spec_ok, d5] at *
    exact ⟨a, rfl, by rw [a1]; exact a6.symm, a3, hfin (v := .Duplicate) (by simp) a2 a6, a4, ht.trans ht2⟩
  | Outside =>
    have h3 : RecvIs now.val { r2 with own := true } c { Q2 with own := true } := { h2 with own := rfl }
    rw [← hr2, ← hQ2] at h3
    change WP.spec (Std.bind (falcon.answer { r1 with t1_ns := header.t1_ns, t2_ns := now, label := label, own := true } .Outside now
      header.eack_request header.eack_request) _) _
    apply WP.spec_bind (answer_spec hc h3 .Outside now header.eack_request header.eack_request)
    rintro ⟨a, r3⟩ ⟨a1, a2, a3, a4, _, a6, _, ht⟩
    change WP.spec (ok _) _
    rw [WP.spec_ok, d5] at *
    exact ⟨a, rfl, by rw [a1]; exact a6.symm, a3, hfin (v := .Outside) (by simp) a2 a6, a4, ht.trans ht1⟩
  | NoRoom =>
    change WP.spec (Std.bind (falcon.reply_of r2 .Nack
      (UScalar.cast .U64 header.psn) (Array.repeat 2#usize 0#u64)) _) _
    have hp32 := hc.packets
    apply WP.spec_bind (reply_of_spec hc h2 .Nack (UScalar.cast .U64 header.psn) (by omega) (Array.repeat 2#usize 0#u64) (.nack p.psn) hpsn)
    intro a ha
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    exact ⟨_, rfl, rfl, ha, hfin (v := .NoRoom) (by simp) rfl rfl, h2, ht2⟩
  | Accept =>
    have hsize : p.bytes ≤ c.swift.mtuBytes := by
      rw [show p.bytes = c.bytesOf p.psn by omega]; unfold Config.bytesOf SwiftSpec.packetSize; exact Nat.min_le_left _ _
    change WP.spec (Std.bind (falcon.add_to_pool r2 now bytes) _) _
    apply WP.spec_bind (accept_spec hc h2 (UScalar.cast .U64 header.psn) bytes now p hpsn d2 hlp hv.symm rfl hnow hsize
      (by rw [hpool]; exact hold))
    rintro x ⟨r3, rfl, hmark⟩
    change WP.spec (Std.bind (falcon.mark_arrived r3 (UScalar.cast .U64 header.psn)) _) _
    apply WP.spec_bind hmark
    rintro r4 ⟨h4, _, ht4⟩
    have hans : ∀ now' : Bool, now' = (p.ackRequest || p.eackRequest) →
        (do
          let (arrival, receiver4) ← falcon.answer r4 .Accept now now' header.eack_request
          ok (core.result.Result.Ok { arrival with completed := (receiver4.base = receiver4.packets) }, receiver4) :
            Result (core.result.Result falcon.FalconArrival falcon.FalconRefusal × falcon.FalconReceiver)) ⦃ x =>
          DataStep now.val r c x (.ok ({ Q2.mark c p.psn with pool := Q2.pool.add c now.val p.bytes }.answer c .accept now.val
            (p.ackRequest || p.eackRequest) p.eackRequest)) ⦄ := by
      intro now' hn'
      apply WP.spec_bind (answer_spec hc h4 .Accept now now' header.eack_request)
      rintro ⟨a, r5⟩ ⟨a1, a2, a3, a4, _, a6, _, ht5⟩
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      rw [hn', d5] at a3 a4 a6
      refine ⟨_, rfl, by show verdictOf a.verdict = _; rw [a1]; exact a6.symm, a3, ?_, a4, ht5.trans (ht4.trans ht2)⟩
      show decide (r5.base = r5.packets) = true ↔ _
      rw [decide_eq_true_eq]
      have e1 := a4.base
      have e2 := a4.packets
      constructor
      · intro hx; exact ⟨a6, by rw [← e2, ← hx]; exact e1.symm⟩
      · rintro ⟨_, hx⟩; exact UScalar.eq_of_val_eq (by rw [e1, e2]; exact hx)
    rw [show verdictOf .Accept = .accept from rfl]
    dsimp only
    rw [← hpool]
    apply spec_if <;> intro
    case isTrue ha => exact hans true (by rw [← d4, ha]; rfl)
    case isFalse ha =>
      exact hans header.eack_request (by rw [← d4, ← d5]; simp [ha])

/-! ## The coalescing timer -/

/-- The posted event is consumed. An early or cancelled event changes only the armed bit. -/
theorem on_ack_timer_spec (hc : RxConfig c) (h : RecvIs T r c R) (now : U64) (hT : T ≤ now.val)
    (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) :
    falcon.on_ack_timer r now ⦃ x => ReplyMaybe x.1 (onAckTimer c (Receiver.before c now.val R) now.val).2 ∧
      (R.ackDueNs.any (· ≤ now.val) = true → RecvIs now.val x.2 c (onAckTimer c (Receiver.before c now.val R) now.val).1) ∧
      (R.ackDueNs.any (· ≤ now.val) = false → x.2 = { r with ack_timer_armed := false }) ∧
      ackTimer x.2 = (r.ack_timer_payload, false) ⦄ := by
  unfold falcon.on_ack_timer onAckTimer
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have hdue := h.ackDue
  have hq : (Receiver.before c now.val R).ackDueNs = R.ackDueNs := rfl
  rw [hq]
  rcases hR : R.ackDueNs with _ | d
  · rw [hR] at hdue
    rcases hr : r.ack_due_ns with _ | x
    · simp [ReplyMaybe, ackTimer]
    · rw [hr] at hdue; simp at hdue
  · rw [hR] at hdue
    rcases hr : r.ack_due_ns with _ | x
    · rw [hr] at hdue; simp at hdue
    · rw [hr] at hdue
      simp only [Option.map_some, Option.some.injEq] at hdue
      dsimp only
      simp only [Option.any_some, decide_eq_true_eq, decide_eq_false_iff_not]
      have hiff : x.val ≤ now.val ↔ d ≤ now.val := by unfold never at hdue; omega
      split
      case isTrue hle =>
        have hle : x.val ≤ now.val := hle
        rw [ite_eq_left (hiff.mp hle), ← hr]
        have fired : RecvIs T { r with ack_timer_armed := false } c R := { h with }
        apply WP.spec_bind (drain_before_spec hc fired now hT)
        rintro r1 ⟨⟨_, hr1⟩, h1, _⟩
        apply WP.spec_bind (receiver_ack_spec hc h1 false)
        rintro ⟨a, r2⟩ ⟨h2, h3, ht⟩
        change WP.spec (ok _) _
        rw [WP.spec_ok]
        exact ⟨h2, fun _ => h3, fun hx => absurd (hiff.mp hle) hx, by rw [ht, hr1]; rfl⟩
      case isFalse hgt =>
        have hgt : ¬ x.val ≤ now.val := hgt
        rw [ite_eq_right (fun hx => hgt (hiff.mpr hx))]
        simp only [WP.spec_ok]
        exact ⟨trivial, fun hx => absurd (hiff.mpr hx) hgt, fun _ => by trivial, rfl⟩

/-! ## The card of the receiver -/

/-- **The reply leaves at `T3`.** The function of Swift writes the time. Then the reply is one that `on_reply_spec` takes. -/
theorem departs_spec {a : falcon.FalconReply} {e : Reply} (h : ReplyBuilt a e) (t3 : U64) (h1 : e.t2Ns ≤ t3.val)
    (h2 : t3.val ≤ SwiftSpec.maxSwiftTimeNs) :
    ∃ header, swift.stamp_feedback_departure a.header t3 = ok (.Ok header) ∧ ReplyIs { a with header := header } t3.val e := by
  unfold swift.stamp_feedback_departure
  have hv := SwiftProof.ack_meta_valid_refines a.header.meta
  have hd := SwiftProof.ack_meta_departed_refines a.header.meta
  obtain ⟨tm, htm, tmv⟩ := SwiftProof.ack_meta_time_refines a.header.meta
  obtain ⟨lv, hlv, lvv⟩ := SwiftProof.ack_meta_level_refines a.header.meta
  rw [show RustSwift.swift.ack_meta_valid = swift.ack_meta_valid by with_unfolding_all rfl, h.valid] at hv
  rw [show RustSwift.swift.ack_meta_departed = swift.ack_meta_departed by with_unfolding_all rfl, h.waiting] at hd
  rw [show RustSwift.swift.ack_meta_time = swift.ack_meta_time by with_unfolding_all rfl] at htm
  rw [show RustSwift.swift.ack_meta_level = swift.ack_meta_level by with_unfolding_all rfl] at hlv
  rw [h.t2] at tmv
  have hlev : lv.val ≤ SwiftSpec.maxRxLevel := by
    rw [lvv]; unfold SwiftProof.ackMetaLevelNat
    have : SwiftSpec.maxRxLevel = 31 := rfl
    omega
  rw [hv, bind_ok, ite_eq_left rfl, hd, bind_ok, ite_eq_right (by simp), htm, bind_ok,
    ite_eq_right (show ¬ t3 < tm by show ¬ t3.val < tm.val; omega), max_time, bind_ok,
    ite_eq_right (show ¬ t3 > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide) by
      show ¬ (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < t3.val; rw [max_time_val]
      have : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
      omega)]
  obtain ⟨d, hd1, dv, _⟩ := success (U64.sub_spec (x := t3) (y := tm) (by omega))
  rw [hd1, bind_ok, ite_eq_right (show ¬ d > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide) by
      show ¬ (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < d.val; rw [max_time_val]
      have : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
      omega), hlv, bind_ok]
  obtain ⟨m, hm, m1, m2, m3, m4⟩ := SwiftProof.pack_ack_meta_refines d lv true (by omega) hlev
  rw [show RustSwift.swift.pack_ack_meta = swift.pack_ack_meta by with_unfolding_all rfl] at hm
  rw [hm, bind_ok]
  refine ⟨_, rfl, ?_⟩
  constructor
  case kind =>
    have hk := h.kind
    revert hk
    rcases a.kind <;> rcases e.kind <;> simp
  case base => exact h.base
  case t1 => exact h.t1
  case valid => exact m1
  case departed => exact m4
  case between => show SwiftProof.ackMetaTimeNat m.val = _; rw [m2]; omega
  case level => show SwiftProof.ackMetaLevelNat m.val = _; rw [m3, lvv]; exact h.level

end FalconProof
