import Proof.RoceTick.Send

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- Scalar lines 5401–5448. The packet-size helper sees the credited pacer.
    The send arm takes the old pair and the earned balance separately. -/
def charge (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) : Step Charge := do
  let overflow := scalar.ExecutionError.CounterOverflow i.node
  if r.next_psn < r.pacer.total_bytes then
    let s ← RustRoceTick.scalar.pacing_credit_scale 1#u64
    match s with
    | none => ok (.Err overflow)
    | some scale =>
      let t ← RustRoceTick.scalar.pacing_tick_credit
        r.controller.current_rate_bps r.pacer.pacing_interval_ns
      match t with
      | none => ok (.Err overflow)
      | some tick =>
        match U128.checked_add r.pacer.credit_quanta tick with
        | none => ok (.Err overflow)
        | some earned =>
          let size ← packet_size (balance r earned) r.next_psn
          let p ← RustRoceTick.scalar.paced_packet_cost size scale
          match p with
          | none => ok (.Err overflow)
          | some cost =>
            if earned ≥ cost then issue i g r earned cost size
            else ok (.Ok (idle i g (balance r earned)))
  else ok (.Ok (idle i g r))

def chargeCheck (i : Input) (flow : event.FlowId) (c : SenderConfig) (rate : Nat) (s : SenderState) :
    Option scalar.ExecutionError :=
  if s.nextPsn < c.totalBytes then
    let total := s.creditQuanta + tickCredit c rate
    if total ≤ maxU128 then
      if packetCost (packetSize c s.nextPsn) ≤ total then issueCheck i flow c s
      else none
    else some (.CounterOverflow i.node)
  else none

/-- Includes the exact checked overflow branch even for unrestricted inputs. -/
theorem charge_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) :
    Agrees (chargeCheck i g.flow (senderConfig r) r.controller.current_rate_bps.val (senderState g r))
      (charge i g r)
      (Paid i g r (debit (senderConfig r) r.controller.current_rate_bps.val i.now.val
        (senderState g r))) := by
  simp only [charge, UScalar.lt_equiv, chargeCheck]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  case neg =>
    have hn : ¬ (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
    simp only [debit, hp, hn, ite_false]
    exact .success _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pending : (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
  obtain ⟨scale, tick, ht, vt⟩ := tick_price r.controller.current_rate_bps r.pacer.pacing_interval_ns
  simp only [pending, hp, ite_true, scale, ht, bind_ok]
  have earn := add128 r.pacer.credit_quanta tick
  have tickEq : tick.val = tickCredit (senderConfig r) r.controller.current_rate_bps.val := vt
  rw [tickEq] at earn
  by_cases fit : (senderState g r).creditQuanta +
    tickCredit (senderConfig r) r.controller.current_rate_bps.val ≤ maxU128
  case neg =>
    rw [ite_eq_right (show ¬ r.pacer.credit_quanta.val +
      tickCredit (senderConfig r) r.controller.current_rate_bps.val ≤ maxU128 from fit)] at earn
    exact .error _ (ite_eq_right fit) (by simp only [earn])
  rw [ite_eq_left (show r.pacer.credit_quanta.val +
    tickCredit (senderConfig r) r.controller.current_rate_bps.val ≤ maxU128 from fit)] at earn
  obtain ⟨earned, he, ve⟩ := earn
  obtain ⟨size, hs, vs⟩ := packet_size_refines (balance r earned) r.next_psn hp.le
  obtain ⟨cost, hc, vc⟩ := cost_price size
  have bytes : packetSize (senderConfig r) (senderState g r).nextPsn = size.val := vs.symm
  have value : (senderState g r).creditQuanta +
    tickCredit (senderConfig r) r.controller.current_rate_bps.val = earned.val := ve.symm
  simp only [fit, ite_true, he, hs, hc, bind_ok, ge_iff_le, UScalar.le_equiv]
  by_cases buy : cost.val ≤ earned.val
  · have yes : packetCost (packetSize (senderConfig r) (senderState g r).nextPsn) ≤
        (senderState g r).creditQuanta + tickCredit (senderConfig r) r.controller.current_rate_bps.val := by
      rw [bytes, value, ← vc]
      exact buy
    simp only [buy, yes, ite_true]
    exact issue_refines i g r earned cost size hp ve vs vc buy
  · simp only [debit, pending, bytes, value, ← vc, buy, ite_true, ite_false]
    exact .success _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sufficient ordering facts for the raw outstanding-byte subtraction and
    the closing-send test. No alignment hypothesis is needed. -/
structure Ordered (s : SenderState) : Prop where
  progress : s.sndUna ≤ s.nextPsn
  outstanding : s.sndUna ≤ s.bytesEmitted

theorem debit_ordered (c : SenderConfig) (rate now : Nat) (s : SenderState)
    (hm : 0 < c.mtuBytes) (ho : Ordered s) :
    let p := debit c rate now s
    Ordered p.1 ∧ (p.2.isSome → p.1.sndUna < p.1.bytesEmitted) := by
  obtain ⟨hp, hb⟩ := ho
  simp only [debit, withDeadline]
  split
  · rename_i pending
    split
    · have hs : 0 < packetSize c s.nextPsn := by unfold packetSize; omega
      split <;> refine ⟨⟨?_, ?_⟩, fun _ => ?_⟩ <;> simp only <;> omega
    · exact ⟨⟨hp, hb⟩, by simp⟩
  · exact ⟨⟨hp, hb⟩, by simp⟩

end RoceTickProof
