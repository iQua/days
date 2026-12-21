import Proof.Roce.Timers
import Proof.Roce.Floor
import Proof.Source.Arith

/-! Factor LeanGuard's armed tick at the two host calls. The identities
are definitional. The credit and packet cost are exact in double words. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def pay (c : SenderConfig) (rate now : Nat) (s : SenderState) :
    SenderState × Option Emission :=
  if s.nextPsn < c.totalBytes then
    let credit := s.creditQuanta + tickCredit c rate
    let psn := s.nextPsn
    let size := packetSize c psn
    let cost := packetCost size
    if cost ≤ credit then
      let replay := psn < s.bytesEmitted
      let outstanding := s.sndUna < s.bytesEmitted
      let next := psn + size
      let fresh := {s with
        creditQuanta := credit - cost, nextPsn := next,
        bytesEmitted := if replay then s.bytesEmitted else next,
        packetsEmitted := if replay then s.packetsEmitted else s.packetsEmitted + 1}
      let deadline := if c.rtoNs != 0 && !outstanding then some (now + c.rtoNs)
        else s.rtoDeadlineNs
      (withDeadline c fresh deadline, some ⟨psn, size, replay⟩)
    else ({s with creditQuanta := credit}, none)
  else (s, none)

def finishTick (c : SenderConfig) (rate now due : Nat) (within : Bool)
    (sent : SenderState) (emission : Option Emission) : SenderResult :=
  let (scheduled, query, parked) :=
    if sent.nextPsn < c.totalBytes then
      let t := now + c.pacingIntervalNs
      if within then
        if emission.isSome && windowBound c rate sent &&
            !(c.variableWindow && due ≤ t) && sent.rtoDeadlineNs != some t then
          ({sent with pacer := Pacer.parked, nextTickNs := none}, some t, Status.blocked)
        else ({sent with pacer := Pacer.armed, nextTickNs := some t}, some t, Status.blocked)
      else ({sent with pacer := Pacer.stopped, nextTickNs := some t}, some t, Status.stopped)
    else ({sent with pacer := Pacer.parked, nextTickNs := none}, none, Status.blocked)
  ⟨settle c rate scheduled parked, emission, query⟩

theorem tick_parts (c : SenderConfig) (rate now due : Nat) (within : Bool) (s : SenderState) :
    onTick c rate rate now due within s =
      (let (sent, e) := pay c rate now s
       finishTick c rate now due within sent e) := by
  rfl

def credited (r : RoceGenerator) : Nat :=
  r.pacer.credit_quanta.val + tickCredit (senderConfig r) r.controller.current_rate_bps.val

def price (r : RoceGenerator) : Nat :=
  packetCost (packetSize (senderConfig r) r.next_psn.val)

def deposit (r : RoceGenerator) (q : U128) : RoceGenerator :=
  {r with pacer := {r.pacer with credit_quanta := q}}

/-- In the reliable transport the rate denominator is one, so no
representable packet can overflow the two checked multiplications. -/
theorem price_refines (r : RoceGenerator) (q s : U128)
    (scale : s.val = 1000000000) (h : r.next_psn.val < r.pacer.total_bytes.val) :
    ∃ n p, packet_size (deposit r q) r.next_psn = ok n ∧
      paced_packet_cost n s = ok (some p) ∧
      n.val = packetSize (senderConfig r) r.next_psn.val ∧ p.val = price r := by
  obtain ⟨n, hn, vn⟩ := PfcControl.Grid.packet_size_refines (deposit r q) r.next_psn h.le
  change n.val = packetSize (senderConfig r) r.next_psn.val at vn
  obtain ⟨_ | cost, hc, vc⟩ := SourceProof.cost_spec n s
  · change U128.max < n.val * 8 * s.val at vc
    rw [scale, U128.max_eq] at vc
    have := U64.le_max n
    omega
  · refine ⟨n, cost, hn, hc, vn, ?_⟩
    change cost.val = n.val * 8 * s.val at vc
    rw [vc, scale, vn, Nat.mul_assoc]
    rfl

theorem credit_sum (r : RoceGenerator) (u : U128)
    (hv : u.val = tickCredit (senderConfig r) r.controller.current_rate_bps.val) :
    if credited r ≤ maxU128 then ∃ q,
      U128.checked_add r.pacer.credit_quanta u = some q ∧ q.val = credited r
    else U128.checked_add r.pacer.credit_quanta u = none := by
  have hs := U128.checked_add_bv_spec r.pacer.credit_quanta u
  rw [show U128.max = maxU128 by rw [U128.max_eq]; rfl, hv] at hs
  cases he : U128.checked_add r.pacer.credit_quanta u <;> rw [he] at hs
  · rw [ite_eq_right (Nat.not_le.mpr (show maxU128 < credited r from hs))]
  · rw [ite_eq_left (show credited r ≤ maxU128 from hs.1)]
    exact ⟨_, rfl, hs.2.1⟩

end RoceProof
