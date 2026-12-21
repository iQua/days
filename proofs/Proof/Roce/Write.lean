import Proof.Roce.Debit

/-! One packet is paid for. Allocation precedes the cursor change. The
counter advances only at the high-water mark. Only the first outstanding
packet can start a retransmission timer here. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

abbrev SentReturn := core.result.Result (Option RoceEmission × Option U64) ExecutionError ×
  FlowGeneratorState × RoceGenerator × U64 × U64

def startRto (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) (flow : FlowId)
    (e : RoceEmission) (g' : FlowGeneratorState) (a : RoceGenerator)
    (k s : U64) : SentReturn :=
  if armOnSend g r then
    match U64.checked_add now r.rto_ns with
    | none => (.Err (.GeneratorTimeOverflow flow), g', a, k, s)
    | some t => (.Ok (some e, some t), g', {a with rto_deadline_ns := t}, k, s)
  else (.Ok (some e, none), g', a, k, s)

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

set_option maxHeartbeats 800000 in
theorem send_paid (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (h : Sequence g r) (hp : r.next_psn.val < r.pacer.total_bytes.val) (fund : Funds r)
    (id : PayloadId) (k v : U64)
    (ha : qp.allocate node count next sourced = ok (.Ok id, k, v)) :
    ∃ n pos packets q, Debit g r n pos packets q ∧
      qp.send g r next sourced node count now flow =
        ok (startRto g r now flow (sentPacket g r n id) (firstSend g r pos packets)
          (advanced r q pos) k v) := by
  obtain ⟨s, hs, vs⟩ := SourceProof.scale_spec 1#u64
  obtain ⟨u, hu, vu⟩ := SourceProof.tick_spec r.controller.current_rate_bps r.pacer.pacing_interval_ns
  have hq := credit_sum r u vu
  rw [ite_eq_left fund.2] at hq
  obtain ⟨q, hq, vq⟩ := hq
  obtain ⟨n, p, hn, hc, vn, vc⟩ := price_refines r q s vs hp
  have okCost : p.val ≤ q.val := by rw [vq, vc]; exact fund.1
  obtain ⟨w, hw, vw, _⟩ := success (U128.sub_spec (x := q) (y := p) okCost)
  obtain ⟨pos, hpos, vpos⟩ := position r n hp vn
  obtain ⟨packets, hi⟩ := bump_packets g r h hp
  refine ⟨n, pos, packets, w, ⟨vn, vpos, fun x => (hi x).2, by rw [vw, vc, vq]⟩, ?_⟩
  unfold deposit at hn
  simp only [qp.send, hs, hu, hq, hn, hc, lift, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, UScalar.lt_equiv, Nat.not_lt.mpr okCost,
    ite_false, hw, ha, hpos]
  by_cases replay : r.next_psn.val < g.bytes_emitted.val
  · have ho := h.una.trans_lt replay
    simp [startRto, armOnSend, sentPacket, firstSend, advanced, deposit, replay, ho]
  · simp [startRto, armOnSend, sentPacket, firstSend, advanced, deposit, replay, (hi replay).1]
    by_cases off : r.rto_ns.val = 0
    · simp [off]
    by_cases ho : r.snd_una.val < g.bytes_emitted.val
    · simp [off, ho]
    cases hd : U64.checked_add now r.rto_ns <;> simp [off, ho]

theorem send_no_payload (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) (fund : Funds r)
    (err : ExecutionError) (k v : U64)
    (ha : qp.allocate node count next sourced = ok (.Err err, k, v)) :
    ∃ q, qp.send g r next sourced node count now flow =
      ok (.Err err, g, deposit r q, k, v) ∧ q.val = credited r - price r := by
  obtain ⟨s, hs, vs⟩ := SourceProof.scale_spec 1#u64
  obtain ⟨u, hu, vu⟩ := SourceProof.tick_spec r.controller.current_rate_bps r.pacer.pacing_interval_ns
  have hq := credit_sum r u vu
  rw [ite_eq_left fund.2] at hq
  obtain ⟨q, hq, vq⟩ := hq
  obtain ⟨n, p, hn, hc, _, vc⟩ := price_refines r q s vs hp
  have okCost : p.val ≤ q.val := by rw [vq, vc]; exact fund.1
  obtain ⟨w, hw, vw, _⟩ := success (U128.sub_spec (x := q) (y := p) okCost)
  unfold deposit at hn
  exact ⟨w, by simp [qp.send, hs, hu, hq, hn, hc, Nat.not_lt.mpr okCost, hw, ha, deposit],
    by rw [vw, vc, vq]⟩

end RoceProof
