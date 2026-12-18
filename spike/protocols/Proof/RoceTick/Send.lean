import Proof.RoceTick.Charge

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

theorem increment (x : U64) :
    if x.val < maxU64 then ∃ y, U64.checked_add x 1#u64 = some y ∧ y.val = x.val + 1
    else U64.checked_add x 1#u64 = none := by
  exact add64 x 1#u64

/-- A newly armed timer or the old deadline is visible just while there are
    outstanding bytes and the timeout is enabled. -/
private theorem visible_deadline (rto una old high now d : Nat) :
    let arm := rto != 0 && !(una < old)
    (if rto ≠ 0 ∧ una < high then some (if arm then now + rto else d) else none) =
      (if rto != 0 && una < high then
        if arm then some (now + rto) else if rto ≠ 0 ∧ una < old then some d else none
       else none) := by
  by_cases hz : rto = 0 <;> by_cases ho : una < old <;> simp [hz, ho]

/-- The PSN increment is the lone unchecked addition on this path. -/
theorem packet_fits (r : RoceGenerator) (size : U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (hs : size.val = packetSize (senderConfig r) r.next_psn.val) :
    ∃ next, r.next_psn + size = ok next ∧ next.val = r.next_psn.val + size.val ∧
      next.val ≤ r.pacer.total_bytes.val := by
  have h : r.next_psn.val + size.val ≤ r.pacer.total_bytes.val := by
    rw [hs, packetSize, senderConfig]
    simp only
    omega
  have bound : r.next_psn.val + size.val ≤ U64.max := h.trans (by
    rw [U64.max_eq]; exact U64.le_max _)
  obtain ⟨next, hn, hv⟩ := success (U64.add_spec bound)
  exact ⟨next, hn, hv, hv ▸ h⟩

private theorem paid_issue (i : Input) (g updated : FlowGeneratorState) (r : RoceGenerator)
    (size next id seq sourced deadline : U64) (left : U128) (timer : Option U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (hs : size.val = packetSize (senderConfig r) r.next_psn.val)
    (ha : packetCost size.val ≤
      r.pacer.credit_quanta.val + tickCredit (senderConfig r) r.controller.current_rate_bps.val)
    (hv : left.val = r.pacer.credit_quanta.val +
      tickCredit (senderConfig r) r.controller.current_rate_bps.val - packetCost size.val)
    (hn : next.val = r.next_psn.val + size.val)
    (hi : id.val = i.node.val + i.count.val * i.seq.val)
    (hq : seq.val = i.seq.val + 1) (hz : sourced.val = i.sourced.val + 1)
    (hf : updated.flow = g.flow) (hd : updated.next_emission = g.next_emission)
    (hb : updated.bytes_emitted.val =
      if r.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else next.val)
    (hk : updated.packets_emitted.val =
      if r.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1)
    (ht : deadline.val = if newTimer (senderConfig r) (senderState g r)
      then i.now.val + r.rto_ns.val else r.rto_deadline_ns.val)
    (hm : timer.map UScalar.val = if newTimer (senderConfig r) (senderState g r)
      then some (i.now.val + r.rto_ns.val) else none) :
    let a := {balance r left with next_psn := next, rto_deadline_ns := deadline}
    let packet : RoceEmission := ⟨r.next_psn, size, decide (r.next_psn < g.bytes_emitted), id⟩
    Paid i g r (debit (senderConfig r) r.controller.current_rate_bps.val i.now.val (senderState g r))
      ⟨updated, a, seq, sourced, some packet, timer⟩ := by
  have pending : (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
  have bytes : packetSize (senderConfig r) (senderState g r).nextPsn = size.val := hs.symm
  have buy : packetCost size.val ≤ (senderState g r).creditQuanta +
    tickCredit (senderConfig r) r.controller.current_rate_bps.val := ha
  simp only [debit, pending, bytes, buy, ite_true]
  refine ⟨rfl, rfl, hf, rfl, rfl, congrArg ScheduledEmission.departure_time_ns hd, ?_,
    ?_, congrArg some hi, hq, hz, hm⟩
  · simp only [senderState, withDeadline, balance, hd, hb, hk, hn, hv, ht,
      newTimer, senderConfig]
    congr 1
    exact visible_deadline _ _ _ _ _ _
  · simp only [Option.map_some, emission, senderState, UScalar.lt_equiv]
    rfl

theorem issue_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (earned cost : U128) (size : U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (he : earned.val = r.pacer.credit_quanta.val +
      tickCredit (senderConfig r) r.controller.current_rate_bps.val)
    (hs : size.val = packetSize (senderConfig r) r.next_psn.val)
    (hc : cost.val = packetCost size.val) (ha : cost.val ≤ earned.val) :
    Agrees (issueCheck i g.flow (senderConfig r) (senderState g r))
      (issue i g r earned cost size)
      (Paid i g r (debit (senderConfig r) r.controller.current_rate_bps.val i.now.val
        (senderState g r))) := by
  obtain ⟨left, hl, vl, _⟩ := success (U128.sub_spec ha)
  obtain ⟨next, hn, vn, _⟩ := packet_fits r size hp hs
  have alloc := allocate i.node i.count i.seq
  dsimp only at alloc
  simp only [issue, hl, hn, bind_ok, issueCheck]
  by_cases hi : i.seq.val < maxU64 ∧ i.node.val + i.count.val * i.seq.val ≤ maxU64
  case neg =>
    rw [ite_eq_right hi] at alloc
    exact .error _ (ite_eq_right hi) (by simp only [alloc, bind_ok])
  rw [ite_eq_left hi] at alloc
  obtain ⟨id, hid, vid⟩ := alloc
  have inc := increment i.seq
  rw [ite_eq_left hi.1] at inc
  obtain ⟨seq, hq, vq⟩ := inc
  simp only [hid, bind_ok, hq, ite_eq_left hi]
  have src := increment i.sourced
  by_cases hz : i.sourced.val < maxU64
  case neg =>
    rw [ite_eq_right hz] at src
    exact .error _ (ite_eq_right fun h => hz h.1) (by simp only [src])
  rw [ite_eq_left hz] at src
  obtain ⟨sourced, hz', vz⟩ := src
  simp only [hz', hz, true_and]
  have growth := grow_exact g (decide (r.next_psn < g.bytes_emitted)) next
  simp only [decide_eq_true_eq, UScalar.lt_equiv] at growth
  by_cases hg : (senderState g r).nextPsn < (senderState g r).bytesEmitted ∨
      (senderState g r).packetsEmitted < maxU64
  case neg =>
    rw [ite_eq_right (show ¬ (r.next_psn.val < g.bytes_emitted.val ∨
      g.packets_emitted.val < maxU64) from hg)] at growth
    exact .error _ (ite_eq_right hg) (by simp only [UScalar.lt_equiv, growth])
  rw [ite_eq_left (show r.next_psn.val < g.bytes_emitted.val ∨
    g.packets_emitted.val < maxU64 from hg)] at growth
  obtain ⟨updated, hu, hf, hd, hb, hk⟩ := growth
  have armSpec := arm_exact g r i.now
  dsimp only at armSpec
  rw [ite_eq_left hg]
  by_cases ht : newTimer (senderConfig r) (senderState g r) ∧
      maxU64 < i.now.val + r.rto_ns.val
  · rw [ite_eq_left ht] at armSpec
    refine .error (.GeneratorTimeOverflow g.flow) (ite_eq_left ht) ?_
    simp only [UScalar.lt_equiv] at armSpec ⊢
    simp only [hu, armSpec]
  · rw [ite_eq_right ht] at armSpec
    obtain ⟨d, timer, hd', vd, vt⟩ := armSpec
    rw [he, hc] at vl
    rw [he, hc] at ha
    refine .success _ (ite_eq_right ht) ?_ (paid_issue i g updated r size next id seq sourced d
      left timer hp hs ha vl vn vid vq vz hf hd hb hk vd vt)
    simp only [UScalar.lt_equiv] at hd' ⊢
    simp only [hu, hd']

end RoceTickProof
