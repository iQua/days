import Proof.Falcon.Cc
import Proof.Swift.Receiver

/-!
# The receive buffer of Falcon

In the specification every packet that leaves the buffer is an event of its own. The code lets the packets leave when somebody reads
the buffer. `drained` is what the events before `now` do.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime FalconSpec

/-- What the receiver needs of `Config.valid`, and one more bound: the service time of a full buffer fits in the clock. -/
structure RxConfig (c : Config) : Prop where
  mtu : 0 < c.swift.mtuBytes
  mtuLe : c.swift.mtuBytes < 2 ^ 32
  ema : c.swift.emaQ16 ≤ SwiftSpec.Q16
  packets : 1 ≤ c.packets ∧ c.packets < 2 ^ 32
  rxWindow : 1 ≤ c.rxWindow ∧ c.rxWindow ≤ 512
  rxPackets : 1 ≤ c.rxPackets ∧ c.rxPackets ≤ SwiftSpec.maxRxPacketsBound
  rxBytes : c.rxBytes < 2 ^ 64
  service : 1 ≤ c.rxServiceBps
  rxTime : c.rxPackets * SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps ≤ 2 ^ 62

/-- The longest service time of a packet. -/
def slot (c : Config) : Nat := SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps

theorem service_le {c : Config} (hc : RxConfig c) {b : Nat} (hb : b ≤ c.swift.mtuBytes) : SwiftSpec.rxServiceNs b c.rxServiceBps ≤ slot c := by
  have h1 := hc.service
  unfold slot SwiftSpec.rxServiceNs SwiftSpec.divCeil
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  apply Nat.div_le_div_right
  have h2 : 8 * b * SwiftSpec.nsPerSecond ≤ 8 * c.swift.mtuBytes * SwiftSpec.nsPerSecond :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
  omega

structure PoolIs (T : Nat) (p : falcon.FalconPool) (c : Config) (P : Pool) : Prop where
  held : P.held.length = p.held.val
  entries : p.ring.length = min c.packets c.rxPackets
  head : p.head.val < p.ring.length
  at' : ∀ (i : Nat) (x : SwiftSpec.RxReservation), P.held[i]? = some x →
    ∃ r, p.ring.val[(p.head.val + i) % p.ring.length]? = some r ∧ r.finish_ns.val = x.finishNs ∧ r.bytes.val = x.bytes
  /-- Reading back only the held packets recovers the entire ring. -/
  empty : ∀ j, j < p.ring.length → (∀ i, i < P.held.length → j ≠ (p.head.val + i) % p.ring.length) →
    p.ring.val[j]? = some { finish_ns := 0#u64, bytes := 0#u64 }
  used : p.used_bytes.val = P.usedBytes
  sum : P.usedBytes = (P.held.map (·.bytes)).sum
  usedLe : P.usedBytes ≤ c.rxBytes
  packetsEma : p.packets_ema_q16.val = P.packetsEmaQ16
  bytesEma : p.bytes_ema_q16.val = P.bytesEmaQ16
  bytesEmaLe : P.bytesEmaQ16 ≤ SwiftSpec.maxU64 * SwiftSpec.Q16
  last : p.last_finish_ns.val = P.lastFinishNs
  /-- The times grow by at most one service time per packet. -/
  first : ∀ x, P.held[0]? = some x → x.finishNs ≤ T + slot c
  chain : ∀ (i : Nat) (x y : SwiftSpec.RxReservation), P.held[i]? = some x → P.held[i + 1]? = some y → y.finishNs ≤ x.finishNs + slot c
  mono : ∀ (i : Nat) (x y : SwiftSpec.RxReservation), P.held[i]? = some x → P.held[i + 1]? = some y → x.finishNs ≤ y.finishNs
  lastIs : (P.held = [] ∧ P.lastFinishNs ≤ T) ∨ ∃ x, P.held[P.held.length - 1]? = some x ∧ P.lastFinishNs = x.finishNs

variable {T : Nat} {p : falcon.FalconPool} {c : Config} {P : Pool}

theorem PoolIs.heldLe (h : PoolIs T p c P) (hn : P.held.length ≤ p.ring.length) : P.held.length ≤ c.packets ∧ P.held.length ≤ c.rxPackets := by
  have := h.entries; omega

theorem PoolIs.later (h : PoolIs T p c P) {T' : Nat} (ht : T ≤ T') : PoolIs T' p c P :=
  { h with
    first := fun x hx => by have := h.first x hx; omega
    lastIs := by
      rcases h.lastIs with ⟨h1, h2⟩ | h1
      · exact .inl ⟨h1, by omega⟩
      · exact .inr h1 }

/-- The last time is bounded by the number of packets. -/
theorem PoolIs.lastLe (h : PoolIs T p c P) : P.lastFinishNs ≤ T + P.held.length * slot c := by
  rcases h.lastIs with ⟨h1, h2⟩ | ⟨x, h1, h2⟩
  · omega
  · have key : ∀ (i : Nat) (y : SwiftSpec.RxReservation), P.held[i]? = some y → y.finishNs ≤ T + (i + 1) * slot c := by
      intro i
      induction i with
      | zero => intro y hy; have := h.first y hy; omega
      | succ i ih =>
        intro y hy
        have hi := (List.getElem?_eq_some_iff.mp hy).1
        have hx := List.getElem?_eq_getElem (show i < P.held.length by omega)
        have h3 := h.chain i _ y hx hy
        have h4 := ih _ hx
        rw [Nat.add_mul (i + 1) 1]
        omega
    have h3 := key _ x h1
    have h4 : 0 < P.held.length := by
      have := (List.getElem?_eq_some_iff.mp h1).1; omega
    rw [show P.held.length - 1 + 1 = P.held.length by omega] at h3
    omega

/-! ## Averages -/

theorem update_averages_spec (hc : RxConfig c) (p : falcon.FalconPool) (ema : U32) (he : ema.val = c.swift.emaQ16) (P : Pool)
    (held : List SwiftSpec.RxReservation) (used : Nat) (h1 : p.packets_ema_q16.val = P.packetsEmaQ16)
    (h2 : p.bytes_ema_q16.val = P.bytesEmaQ16) (h3 : P.bytesEmaQ16 ≤ SwiftSpec.maxU64 * SwiftSpec.Q16) (h4 : p.held.val = held.length)
    (h5 : p.used_bytes.val = used) :
    falcon.update_averages p ema ⦃ r => ∃ a b, r = { p with packets_ema_q16 := a, bytes_ema_q16 := b } ∧
      a.val = (P.change c held used).packetsEmaQ16 ∧ b.val = (P.change c held used).bytesEmaQ16 ∧
      (P.change c held used).bytesEmaQ16 ≤ SwiftSpec.maxU64 * SwiftSpec.Q16 ⦄ := by
  unfold falcon.update_averages
  simp only [lift, bind_ok]
  have b1 : (UScalar.cast .U64 p.held).val = held.length := by rw [← h4]; simp
  have b2 : (UScalar.cast .U128 p.used_bytes).val = used := by rw [← h5]; simp
  have b3 : (UScalar.cast .U128 swift.SWIFT_Q16).val = SwiftSpec.Q16 := by rw [← q16]; simp
  have hh : p.held.val < 2 ^ 32 := p.held.hBounds
  have hu : p.used_bytes.val < 2 ^ 64 := p.used_bytes.hBounds
  have hq : SwiftSpec.Q16 = 2 ^ 16 := by decide
  have hm : SwiftSpec.maxU64 = 2 ^ 64 - 1 := rfl
  have hema := hc.ema
  obtain ⟨i1, hi1, iv1⟩ := success (U64.mul_spec (x := UScalar.cast .U64 p.held) (y := swift.SWIFT_Q16) (by
    rw [b1, q16, SwiftProof.u64_max_val, hq, hm]; omega))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, iv2⟩ := SwiftProof.ema_update_u64_refines p.packets_ema_q16 i1 ema (by omega)
  rw [show RustSwift.swift.ema_update_u64 = swift.ema_update_u64 by with_unfolding_all rfl] at hi2
  rw [hi2, bind_ok]
  obtain ⟨i5, hi5, iv5⟩ := success (U128.mul_spec (x := UScalar.cast .U128 p.used_bytes) (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
    rw [b2, b3, SwiftProof.u128_max_val, hq]
    have : used * 2 ^ 16 ≤ 2 ^ 64 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
    exact this.trans (by decide)))
  rw [hi5, bind_ok]
  have hs : i5.val ≤ SwiftSpec.maxU64 * SwiftSpec.Q16 := by
    rw [iv5, b2, b3]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i6, hi6, iv6⟩ := SwiftProof.ema_update_u128_refines p.bytes_ema_q16 i5 ema (by omega) (by rw [h2]; exact h3) hs
  rw [show RustSwift.swift.ema_update_u128 = swift.ema_update_u128 by with_unfolding_all rfl] at hi6
  rw [hi6, bind_ok]
  simp only [WP.spec_ok]
  have ev : i6.val = (P.change c held used).bytesEmaQ16 := by rw [iv6, h2, iv5, b2, b3, he]; rfl
  refine ⟨i2, i6, rfl, by rw [iv2, h1, iv1, b1, q16, he]; rfl, ev, ?_⟩
  show SwiftSpec.emaUpdate _ _ _ ≤ _
  apply emaUpdate_le hema h3
  rw [show used * SwiftSpec.Q16 = i5.val by rw [iv5, b2, b3]]; exact hs

/-! ## Packets leave -/

/-- The packets leave whose time is before `now`: the events of the buffer up to an arrival at `now`. -/
def drained (c : Config) (now : Nat) : Nat → Pool → Pool
  | 0, p => p
  | n + 1, p => if p.held.head?.any (·.finishNs < now) then drained c now n (p.drain c) else p

def Pool.before (c : Config) (now : Nat) (p : Pool) : Pool := drained c now p.held.length p

theorem drain_one_spec (hc : RxConfig c) (h : PoolIs T p c P) (hn : P.held.length ≤ p.ring.length) (ema : U32)
    (he : ema.val = c.swift.emaQ16) {x : SwiftSpec.RxReservation} {rest : List SwiftSpec.RxReservation} (hx : P.held = x :: rest)
    {now : Nat} (hT : T ≤ now) (hlt : x.finishNs < now) :
    falcon.drain_one p ema ⦃ r => PoolIs now r c (P.drain c) ∧ r.ring.length = p.ring.length ⦄ := by
  unfold falcon.drain_one
  have h0 : P.held[0]? = some x := by rw [hx]; rfl
  obtain ⟨r, r1, r2, r3⟩ := h.at' 0 x h0
  have hhead := h.head
  rw [Nat.add_zero, Nat.mod_eq_of_lt hhead] at r1
  have hheld := h.held
  rw [hx, List.length_cons] at hheld
  have hcast : (UScalar.cast .Usize p.head).val = p.head.val := by simp
  have hsum := h.sum
  rw [hx, List.map_cons, List.sum_cons] at hsum
  have hused := h.used
  have hlen : p.ring.length < 2 ^ 32 := by have := h.entries; have := hc.packets; omega
  simp only [lift, bind_ok]
  step as ⟨e, he1⟩
  have hexr : e = r := by
    have r1' := r1
    rw [List.getElem?_eq_getElem (by simpa [Slice.length] using hhead), Option.some.injEq] at r1'
    rw [he1, ← r1']; simp [hcast]
  subst hexr
  step as ⟨u, hu⟩
  step as ⟨h1, hh1⟩
  refine WP.spec_bind (Pₘ := fun z : U32 => z.val = (p.head.val + 1) % p.ring.length) ?_ ?_
  · have hsl : (Slice.len p.ring).val = p.ring.length := Slice.len_val _
    split
    case isTrue heq =>
      have heq : h1.val = (Slice.len p.ring).val := by rw [heq]
      simp only [WP.spec_ok]
      rw [show p.head.val + 1 = p.ring.length by omega, Nat.mod_self]; rfl
    case isFalse hne =>
      have hne : h1.val ≠ (Slice.len p.ring).val := fun hc => hne (UScalar.eq_of_val_eq hc)
      step as ⟨z, hz⟩
      rw [hz, Nat.mod_eq_of_lt (by omega)]
  intro z hz
  step as ⟨d, hd⟩
  step as ⟨ring, hring⟩
  have hrl : ring.length = p.ring.length := by rw [hring]; simp
  have hvs : ring.val = p.ring.val.set p.head.val { finish_ns := 0#u64, bytes := 0#u64 } := by rw [hring]; simp [hcast]
  have hav := update_averages_spec hc { p with used_bytes := u, head := z, held := d, ring := ring } ema he P rest (P.usedBytes - x.bytes)
    h.packetsEma h.bytesEma h.bytesEmaLe (by show d.val = _; omega) (by show u.val = _; omega)
  apply WP.spec_mono hav
  rintro r' ⟨a, b, rfl, ha, hb, hbl⟩
  have hdr : P.drain c = P.change c rest (P.usedBytes - x.bytes) := by unfold Pool.drain; rw [hx]
  rw [hdr]
  refine ⟨?_, hrl⟩
  have hget : ∀ i, rest[i]? = P.held[i + 1]? := fun i => by rw [hx]; simp
  have shifted (i : Nat) : (z.val + i) % ring.length = (p.head.val + (i + 1)) % p.ring.length := by
    rw [hrl, hz, Nat.mod_add_mod, show p.head.val + 1 + i = p.head.val + (i + 1) by omega]
  constructor
  case held => show rest.length = d.val; omega
  case entries => exact hrl.trans h.entries
  case head => show z.val < ring.length; rw [hrl, hz]; exact Nat.mod_lt _ (by omega)
  case at' =>
    intro i y hy
    have hy : P.held[i + 1]? = some y := by rw [← hget]; exact hy
    obtain ⟨r, r1, r2⟩ := h.at' (i + 1) y hy
    refine ⟨r, ?_, r2⟩
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    have hne : p.head.val ≠ (p.head.val + (i + 1)) % p.ring.length := by
      intro heq
      have hm : 0 ≡ i + 1 [MOD p.ring.length] := by
        apply Nat.ModEq.add_left_cancel' p.head.val
        unfold Nat.ModEq
        rw [Nat.add_zero, Nat.mod_eq_of_lt hhead]
        exact heq
      have := hm.eq_of_lt_of_lt (by omega) (by omega)
      omega
    show ring.val[(z.val + i) % ring.length]? = _
    rw [shifted, hvs, List.getElem?_set, ite_eq_right hne]; exact r1
  case empty =>
    intro j hj free
    change j < ring.length at hj
    change ∀ i, i < rest.length → j ≠ (z.val + i) % ring.length at free
    show ring.val[j]? = _
    rw [hvs, List.getElem?_set]
    by_cases heq : p.head.val = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left (by simpa [Slice.length] using hhead)]
    · rw [ite_eq_right heq]
      apply h.empty j (by omega)
      intro i hi
      cases i with
      | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hhead]; exact Ne.symm heq
      | succ i =>
        rw [← shifted]
        apply free i
        rw [hx, List.length_cons] at hi
        omega
  case used => show u.val = P.usedBytes - x.bytes; omega
  case sum => show P.usedBytes - x.bytes = (rest.map (·.bytes)).sum; omega
  case usedLe => show P.usedBytes - x.bytes ≤ _; have := h.usedLe; omega
  case packetsEma => exact ha
  case bytesEma => exact hb
  case bytesEmaLe => exact hbl
  case last => exact h.last
  case first =>
    intro y hy
    have := h.chain 0 x y h0 (by rw [← hget]; exact hy)
    omega
  case chain =>
    intro i y y' hy hy'
    exact h.chain (i + 1) y y' (by rw [← hget]; exact hy) (by rw [← hget]; exact hy')
  case mono =>
    intro i y y' hy hy'
    exact h.mono (i + 1) y y' (by rw [← hget]; exact hy) (by rw [← hget]; exact hy')
  case lastIs =>
    show (rest = [] ∧ P.lastFinishNs ≤ now) ∨ ∃ y, rest[rest.length - 1]? = some y ∧ P.lastFinishNs = y.finishNs
    rcases h.lastIs with ⟨h1, _⟩ | ⟨y, h1, h2⟩
    · rw [hx] at h1; cases h1
    · by_cases hr : rest = []
      · left
        rw [hx, hr] at h1
        simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        exact ⟨hr, by omega⟩
      · right
        have hpos := List.length_pos_iff.mpr hr
        refine ⟨y, ?_, h2⟩
        rw [hget, show rest.length - 1 + 1 = P.held.length - 1 by rw [hx, List.length_cons]; omega]
        exact h1

theorem drain_before_loop_spec (hc : RxConfig c) (now : U64) (ema : U32) (he : ema.val = c.swift.emaQ16) : ∀ (n : Nat) (T : Nat)
    (p : falcon.FalconPool) (P : Pool), PoolIs T p c P → P.held.length ≤ p.ring.length → P.held.length = n → T ≤ now.val →
    falcon.drain_before_loop now ema p ⦃ a b d e f g r =>
      PoolIs now.val { used_bytes := a, packets_ema_q16 := b, bytes_ema_q16 := d, last_finish_ns := e, head := f, held := g, ring := r } c
        (drained c now.val n P) ∧ r.length = p.ring.length ∧ (drained c now.val n P).held.length ≤ n ⦄ := by
  intro n
  induction n with
  | zero =>
    intro T p P h _ hn hT
    unfold falcon.drain_before_loop
    have hheld := h.held
    rw [ite_eq_right (show ¬ p.held > 0#u32 by show ¬ (0#u32).val < p.held.val; simp; omega)]
    simp only [WP.spec_ok]
    exact ⟨h.later hT, rfl, by show P.held.length ≤ 0; omega⟩
  | succ n ih =>
    intro T p P h hle hn hT
    unfold falcon.drain_before_loop
    have hheld := h.held
    rw [ite_eq_left (show p.held > 0#u32 by show (0#u32).val < p.held.val; simp; omega)]
    obtain ⟨x, rest, hx⟩ : ∃ x rest, P.held = x :: rest := by
      rcases hP : P.held with _ | ⟨x, rest⟩
      · rw [hP] at hn; simp at hn
      · exact ⟨x, rest, rfl⟩
    have h0 : P.held[0]? = some x := by rw [hx]; rfl
    obtain ⟨r, r1, r2, r3⟩ := h.at' 0 x h0
    have hhead := h.head
    rw [Nat.add_zero, Nat.mod_eq_of_lt hhead] at r1
    have hcast : (UScalar.cast .Usize p.head).val = p.head.val := by simp
    simp only [lift, bind_ok]
    step as ⟨e, he1⟩
    have hexr : e = r := by
      have r1' := r1
      rw [List.getElem?_eq_getElem (by simpa [Slice.length] using hhead), Option.some.injEq] at r1'
      rw [he1, ← r1']; simp [hcast]
    subst hexr
    have hany : P.held.head?.any (·.finishNs < now.val) = decide (x.finishNs < now.val) := by rw [hx]; rfl
    unfold drained
    rw [hany]
    split
    case isTrue hlt =>
      have hlt : e.finish_ns.val < now.val := hlt
      rw [ite_eq_left (by rw [decide_eq_true_eq]; omega)]
      step with drain_one_spec hc h hle ema he hx hT (by omega) as ⟨p1, h1, hr1⟩
      have hl : (P.drain c).held.length = n := by
        have hdr : (P.drain c).held = rest := by unfold Pool.drain; rw [hx]; rfl
        rw [hdr]; rw [hx] at hn; simpa using hn
      have := ih now.val p1 (P.drain c) h1 (by rw [hl, hr1]; omega) hl (Nat.le_refl _)
      apply WP.spec_mono this
      rintro ⟨a, b, d, e, f, g, r⟩ ⟨k1, k2, k3⟩
      exact ⟨k1, by rw [k2, hr1], by omega⟩
    case isFalse hge =>
      have hge : ¬ e.finish_ns.val < now.val := hge
      rw [ite_eq_right (by rw [decide_eq_true_eq]; omega)]
      simp only [WP.spec_ok]
      exact ⟨h.later hT, rfl, by omega⟩

/-! ## A packet enters -/

theorem has_room_spec {r : falcon.FalconReceiver} (h : PoolIs T r.pool c P) (h1 : r.config.rx_packets.val = c.rxPackets)
    (h2 : r.config.rx_bytes.val = c.rxBytes) (bytes : U64) :
    falcon.has_room r bytes ⦃ x => x = P.hasRoom c bytes.val ⦄ := by
  unfold falcon.has_room Pool.hasRoom
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 r.pool.held).val = r.pool.held.val := by simp
  have hheld := h.held
  have hused := h.used
  have hb : r.config.rx_bytes.val < 2 ^ 64 := r.config.rx_bytes.hBounds
  split
  case isTrue hge =>
    have hge : r.config.rx_packets.val ≤ (UScalar.cast .U64 r.pool.held).val := hge
    simp only [WP.spec_ok]
    rw [show decide (P.held.length + 1 ≤ c.rxPackets) = false by simp; omega]; rfl
  case isFalse hlt =>
    have hlt : ¬ r.config.rx_packets.val ≤ (UScalar.cast .U64 r.pool.held).val := hlt
    rw [show decide (P.held.length + 1 ≤ c.rxPackets) = true by simp; omega, Bool.true_and]
    have hca := U64.checked_add_bv_spec r.pool.used_bytes bytes
    rcases ho : U64.checked_add r.pool.used_bytes bytes with _ | u
    · rw [ho] at hca
      simp only [WP.spec_ok]
      have : ¬ r.pool.used_bytes.val + bytes.val < 2 ^ 64 := by scalar_tac
      symm; rw [decide_eq_false_iff_not]; omega
    · rw [ho] at hca
      simp only [WP.spec_ok, decide_eq_decide]
      show u.val ≤ r.config.rx_bytes.val ↔ _
      have : u.val = r.pool.used_bytes.val + bytes.val := by scalar_tac
      omega

theorem add_to_pool_spec {r : falcon.FalconReceiver} (hc : RxConfig c) (h : PoolIs T r.pool c P)
    (hn : P.held.length < r.pool.ring.length) (h1 : r.config.rx_service_bps.val = c.rxServiceBps) (he : r.ema_q16.val = c.swift.emaQ16)
    (now bytes : U64) (hT : T ≤ now.val) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) (hb : bytes.val ≤ c.swift.mtuBytes)
    (hroom : P.usedBytes + bytes.val ≤ c.rxBytes) (hold : ∀ x ∈ P.held, now.val ≤ x.finishNs) :
    falcon.add_to_pool r now bytes ⦃ x => ∃ q, x = (.Ok (), { r with pool := q }) ∧ PoolIs now.val q c (P.add c now.val bytes.val) ∧
      q.ring.length = r.pool.ring.length ⦄ := by
  unfold falcon.add_to_pool
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have hslot := service_le hc hb
  have hrt := hc.rxTime
  have hmul : P.held.length * slot c + slot c ≤ c.rxPackets * slot c := by
    have : (P.held.length + 1) * slot c ≤ c.rxPackets * slot c := Nat.mul_le_mul_right _ (by have := h.entries; omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hrt : c.rxPackets * slot c ≤ 2 ^ 62 := hrt
  have hlast := h.lastLe
  have hlv := h.last
  obtain ⟨o, ho, ov⟩ := SwiftProof.rx_service_ns_refines bytes r.config.rx_service_bps
  rw [show RustSwift.swift.rx_service_ns = swift.rx_service_ns by with_unfolding_all rfl] at ho
  rw [ho, bind_ok]
  rw [h1] at ov
  cases o with
  | none =>
    dsimp only at ov
    have := hc.service
    have hm : SwiftSpec.maxU64 = 2 ^ 64 - 1 := rfl
    omega
  | some d =>
    dsimp only at ov ⊢
    obtain ⟨_, dv⟩ := ov
    refine WP.spec_bind (Pₘ := fun s : U64 => s.val = max now.val P.lastFinishNs) ?_ ?_
    · split
      case isTrue hge =>
        have hge : r.pool.last_finish_ns.val ≤ now.val := hge
        simp only [WP.spec_ok]; omega
      case isFalse hlt =>
        have hlt : ¬ r.pool.last_finish_ns.val ≤ now.val := hlt
        simp only [WP.spec_ok]; omega
    intro s hs
    simp only [lift, bind_ok]
    have hca := U64.checked_add_bv_spec s d
    have hfit : s.val + d.val < 2 ^ 64 := by omega
    rcases ho : U64.checked_add s d with _ | f
    · rw [ho] at hca
      exfalso; scalar_tac
    · rw [ho] at hca
      dsimp only
      have hf : f.val = s.val + d.val := by scalar_tac
      have hheld := h.held
      have hhead := h.head
      have hlen : r.pool.ring.length < 2 ^ 32 := by have := h.entries; have := hc.packets; omega
      have c1 : (UScalar.cast .Usize r.pool.head).val = r.pool.head.val := by simp
      have c2 : (UScalar.cast .Usize r.pool.held).val = r.pool.held.val := by simp
      have hsl : (Slice.len r.pool.ring).val = r.pool.ring.length := Slice.len_val _
      have hbig : SwiftSpec.maxRxPacketsBound = 4096 := rfl
      have hrx := hc.rxPackets
      have hent := h.entries
      have hus : (UScalar.cast .Usize r.pool.head).val + (UScalar.cast .Usize r.pool.held).val ≤ Usize.max := by
        have : 131072 ≤ Usize.max := by scalar_tac
        omega
      step as ⟨t, ht⟩
      refine WP.spec_bind (Pₘ := fun t1 : Usize => t1.val = (r.pool.head.val + P.held.length) % r.pool.ring.length) ?_ ?_
      · split
        case isTrue hge =>
          have hge : (Slice.len r.pool.ring).val ≤ t.val := hge
          step as ⟨t1, ht1⟩
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        case isFalse hlt =>
          have hlt : ¬ (Slice.len r.pool.ring).val ≤ t.val := hlt
          simp only [WP.spec_ok]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      intro t1 ht1
      have ht1l : t1.val < r.pool.ring.length := by rw [ht1]; exact Nat.mod_lt _ (by omega)
      step as ⟨ring, hring⟩
      step as ⟨n1, hn1⟩
      have hub := hc.rxBytes
      have hu := h.used
      step as ⟨u, hu1⟩
      have hrl : ring.length = r.pool.ring.length := by rw [hring]; simp
      have hav := update_averages_spec hc { r.pool with used_bytes := u, last_finish_ns := f, held := n1, ring := ring } r.ema_q16 he P
        (P.held ++ [{ finishNs := f.val, bytes := bytes.val }]) (P.usedBytes + bytes.val) h.packetsEma h.bytesEma h.bytesEmaLe
        (by show n1.val = _; rw [List.length_append, List.length_singleton]; omega) (by show u.val = _; omega)
      apply WP.spec_bind hav
      rintro q ⟨a, b, rfl, ha, hb1, hbl⟩
      simp only [WP.spec_ok]
      refine ⟨_, rfl, ?_, hrl⟩
      have hfin : max now.val P.lastFinishNs + SwiftSpec.rxServiceNs bytes.val c.rxServiceBps = f.val := by rw [hf, hs, dv]
      have hadd : P.add c now.val bytes.val = { P.change c (P.held ++ [{ finishNs := f.val, bytes := bytes.val }])
          (P.usedBytes + bytes.val) with lastFinishNs := f.val } := by unfold Pool.add; dsimp only; rw [hfin]
      rw [hadd]
      have hvs : ring.val = r.pool.ring.val.set t1.val { finish_ns := f, bytes := bytes } := by rw [hring]; simp
      have hget : ∀ {i : Nat} {y : SwiftSpec.RxReservation},
          (P.held ++ [({ finishNs := f.val, bytes := bytes.val } : SwiftSpec.RxReservation)])[i]? = some y →
          P.held[i]? = some y ∨ (i = P.held.length ∧ y = { finishNs := f.val, bytes := bytes.val }) := by
        intro i y hy
        rcases Nat.lt_trichotomy i P.held.length with hi | hi | hi
        · rw [List.getElem?_append_left hi] at hy; exact .inl hy
        · rw [hi, List.getElem?_append_right (Nat.le_refl _)] at hy
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
          exact .inr ⟨hi, hy.symm⟩
        · rw [List.getElem?_append_right (by omega)] at hy
          rw [List.getElem?_eq_none (by simp; omega)] at hy; cases hy
      constructor
      case held => show (P.held ++ _).length = n1.val; rw [List.length_append, List.length_singleton]; omega
      case entries => show ring.length = _; rw [hrl]; exact h.entries
      case head => show r.pool.head.val < ring.length; rw [hrl]; exact hhead
      case at' =>
        intro i y hy
        show ∃ z, ring.val[(r.pool.head.val + i) % ring.length]? = some z ∧ _
        rw [hrl, hvs, List.getElem?_set]
        rcases hget hy with hy | ⟨rfl, rfl⟩
        · have hi := (List.getElem?_eq_some_iff.mp hy).1
          have hne : ¬ t1.val = (r.pool.head.val + i) % r.pool.ring.length := by
            rw [ht1]
            intro hx
            have := Nat.ModEq.add_left_cancel' r.pool.head.val (n := r.pool.ring.length) hx
            unfold Nat.ModEq at this
            rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at this
            omega
          rw [ite_eq_right hne]
          exact h.at' i y hy
        · rw [ite_eq_left ht1, ite_eq_left (by simpa [Slice.length] using ht1l)]
          exact ⟨_, rfl, rfl, rfl⟩
      case empty =>
        intro j hj free
        change j < ring.length at hj
        have off : ∀ i, i ≤ P.held.length → j ≠ (r.pool.head.val + i) % r.pool.ring.length := by
          intro i hi
          rw [← hrl]
          apply free i
          show i < (P.held ++ _).length
          rw [List.length_append, List.length_singleton]; omega
        have hne : t1.val ≠ j := by rw [ht1]; exact Ne.symm (off _ (Nat.le_refl _))
        show ring.val[j]? = _
        rw [hvs, List.getElem?_set, ite_eq_right hne]
        exact h.empty j (by omega) (fun i hi => off i hi.le)
      case used => show u.val = P.usedBytes + bytes.val; omega
      case sum =>
        show P.usedBytes + bytes.val = ((P.held ++ _).map (·.bytes)).sum
        rw [List.map_append, List.sum_append, ← h.sum]; simp
      case usedLe => exact hroom
      case packetsEma => exact ha
      case bytesEma => exact hb1
      case bytesEmaLe => exact hbl
      case last => rfl
      case first =>
        intro y hy
        rcases hget hy with hy | ⟨h0, rfl⟩
        · have := h.first y hy; omega
        · -- The buffer was empty.
          have h0 : P.held.length = 0 := h0.symm
          show f.val ≤ now.val + slot c
          rcases h.lastIs with ⟨_, h2⟩ | ⟨y, h2, _⟩
          · omega
          · have := (List.getElem?_eq_some_iff.mp h2).1; omega
      case chain =>
        intro i y y' hy hy'
        rcases hget hy' with hy' | ⟨h0, rfl⟩
        · rcases hget hy with hy | ⟨h0, _⟩
          · exact h.chain i y y' hy hy'
          · have := (List.getElem?_eq_some_iff.mp hy').1; omega
        · rcases hget hy with hy | ⟨h3, _⟩
          · show f.val ≤ y.finishNs + slot c
            rcases h.lastIs with ⟨h2, _⟩ | ⟨z, h2, h3⟩
            · rw [h2] at hy; simp at hy
            · rw [show P.held.length - 1 = i by omega, hy, Option.some.injEq] at h2
              subst h2
              have := hold y (List.mem_of_getElem? hy)
              omega
          · omega
      case mono =>
        intro i y y' hy hy'
        rcases hget hy' with hy' | ⟨h0, rfl⟩
        · rcases hget hy with hy | ⟨h0, _⟩
          · exact h.mono i y y' hy hy'
          · have := (List.getElem?_eq_some_iff.mp hy').1; omega
        · rcases hget hy with hy | ⟨h3, _⟩
          · show y.finishNs ≤ f.val
            rcases h.lastIs with ⟨h2, _⟩ | ⟨z, h2, h3⟩
            · rw [h2] at hy; simp at hy
            · rw [show P.held.length - 1 = i by omega, hy, Option.some.injEq] at h2
              subst h2
              omega
          · omega
      case lastIs =>
        right
        refine ⟨{ finishNs := f.val, bytes := bytes.val }, ?_, rfl⟩
        show (P.held ++ _)[(P.held ++ _).length - 1]? = _
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _)]
        simp

/-- After the packets before `now` have left, the others leave at `now` or later. -/
theorem drained_after (now : Nat) : ∀ (n : Nat) (P : Pool), P.held.length = n →
    (∀ (i : Nat) (x y : SwiftSpec.RxReservation), P.held[i]? = some x → P.held[i + 1]? = some y → x.finishNs ≤ y.finishNs) →
    ∀ x ∈ (drained c now n P).held, now ≤ x.finishNs := by
  intro n
  induction n with
  | zero =>
    intro P hn _ x hx
    have hx : x ∈ P.held := hx
    rw [List.length_eq_zero_iff.mp hn] at hx; cases hx
  | succ n ih =>
    intro P hn hm x hx
    rcases hP : P.held with _ | ⟨a, rest⟩
    · rw [hP] at hn; simp at hn
    unfold drained at hx
    have hany : P.held.head?.any (·.finishNs < now) = decide (a.finishNs < now) := by rw [hP]; rfl
    rw [hany] at hx
    split at hx
    case isTrue _ =>
      have hd : (P.drain c).held = rest := by unfold Pool.drain; rw [hP]; rfl
      apply ih (P.drain c) (by rw [hd]; rw [hP] at hn; simpa using hn) _ x hx
      intro i y z hy hz
      rw [hd] at hy hz
      exact hm (i + 1) y z (by rw [hP]; simpa using hy) (by rw [hP]; simpa using hz)
    case isFalse hge =>
      have hge : ¬ a.finishNs < now := by simpa using hge
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have key : ∀ (j : Nat) (y : SwiftSpec.RxReservation), P.held[j]? = some y → a.finishNs ≤ y.finishNs := by
        intro j
        induction j with
        | zero => intro y hy; rw [hP] at hy; simp at hy; rw [hy]
        | succ j ihj =>
          intro y hy
          have hl := (List.getElem?_eq_some_iff.mp hy).1
          have hz := List.getElem?_eq_getElem (show j < P.held.length by omega)
          exact Nat.le_trans (ihj _ hz) (hm j _ y hz hy)
      have := key j x hj
      omega

/-! ## The fill level -/

theorem pool_level_spec {r : falcon.FalconReceiver} (h : PoolIs T r.pool c P) (h1 : r.config.rx_packets.val = c.rxPackets)
    (h2 : r.config.rx_bytes.val = c.rxBytes) :
    falcon.pool_level r ⦃ x => x.val = P.level c ∧ x.val ≤ SwiftSpec.maxRxLevel ⦄ := by
  unfold falcon.pool_level Pool.level
  simp only [lift, bind_ok]
  obtain ⟨a, ha, av, al⟩ := SwiftProof.quantize_pool_u128_refines (UScalar.cast .U128 r.pool.packets_ema_q16) r.config.rx_packets
  obtain ⟨b, hb, bv, bl⟩ := SwiftProof.quantize_pool_u128_refines r.pool.bytes_ema_q16 r.config.rx_bytes
  rw [show RustSwift.swift.quantize_pool_u128 = swift.quantize_pool_u128 by with_unfolding_all rfl] at ha hb
  rw [ha, bind_ok, hb, bind_ok]
  rw [SwiftProof.cast_u64_u128, h.packetsEma, h1] at av
  rw [h.bytesEma, h2] at bv
  split
  case isTrue hge =>
    have : b.val ≤ a.val := hge
    simp only [WP.spec_ok]; omega
  case isFalse hlt =>
    have : ¬ b.val ≤ a.val := hlt
    simp only [WP.spec_ok]; omega

end FalconProof
