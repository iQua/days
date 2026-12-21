import Proof.Roce.Credit
import Proof.Roce.State

/-! The debit point of a pacing opportunity. The checked additions are
tested only on the branches that use them. Allocation failure never
yields a packet. A full first-send count is impossible with work left. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

structure Sequence (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  mtu : 0 < r.pacer.mtu_bytes.val
  una : r.snd_una.val ≤ r.next_psn.val
  high : r.next_psn.val ≤ g.bytes_emitted.val
  total : g.bytes_emitted.val ≤ r.pacer.total_bytes.val
  count : prefixOk g r

theorem StateOk.cursor {g : FlowGeneratorState} {r : RoceGenerator} (h : StateOk g r) :
    Sequence g r := ⟨h.mtu, h.order.1, h.order.2.1, h.order.2.2, h.emitted⟩

theorem Sequence.counter {g : FlowGeneratorState} {r : RoceGenerator}
    (h : Sequence g r) (first : ¬r.next_psn.val < g.bytes_emitted.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    g.packets_emitted.val < maxU64 := by
  have hc := h.count
  unfold prefixOk RoceSpec.prefixBytes at hc
  have one := Nat.le_mul_of_pos_right g.packets_emitted.val h.mtu
  have lim : r.pacer.total_bytes.val ≤ maxU64 := U64.le_max _
  omega

def firstSend (g : FlowGeneratorState) (r : RoceGenerator) (pos packets : U64) :
    FlowGeneratorState :=
  if r.next_psn.val < g.bytes_emitted.val then g
  else {g with bytes_emitted := pos, packets_emitted := packets}

def armOnSend (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  r.rto_ns.val ≠ 0 ∧ ¬r.snd_una.val < g.bytes_emitted.val

instance (g : FlowGeneratorState) (r : RoceGenerator) : Decidable (armOnSend g r) := by
  unfold armOnSend
  infer_instance

def sentPacket (g : FlowGeneratorState) (r : RoceGenerator) (bytes : U64)
    (id : PayloadId) : RoceEmission :=
  ⟨r.next_psn, bytes, decide (r.next_psn.val < g.bytes_emitted.val), id⟩

def advanced (r : RoceGenerator) (q : U128) (pos : U64) : RoceGenerator :=
  {deposit r q with next_psn := pos}

structure Debit (g : FlowGeneratorState) (r : RoceGenerator)
    (n pos packets : U64) (q : U128) : Prop where
  size : n.val = packetSize (senderConfig r) r.next_psn.val
  cursor : pos.val = r.next_psn.val + n.val
  count : ¬r.next_psn.val < g.bytes_emitted.val → packets.val = g.packets_emitted.val + 1
  credit : q.val = credited r - price r

def Funds (r : RoceGenerator) := price r ≤ credited r ∧ credited r ≤ maxU128

def sendTimer (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) : Option Nat :=
  if armOnSend g r then some (now.val + r.rto_ns.val) else none

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem send_overflow (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (h : maxU128 < credited r) :
    qp.send g r next sourced node count now flow =
      ok (.Err (.CounterOverflow node), g, r, next, sourced) := by
  obtain ⟨s, hs, _⟩ := SourceProof.scale_spec 1#u64
  obtain ⟨u, hu, vu⟩ := SourceProof.tick_spec r.controller.current_rate_bps r.pacer.pacing_interval_ns
  have hq := credit_sum r u vu
  rw [ite_eq_right (Nat.not_le.mpr h)] at hq
  simp [qp.send, hs, hu, hq]

theorem send_unfunded (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (fits : credited r ≤ maxU128) (short : credited r < price r) :
    ∃ q, qp.send g r next sourced node count now flow =
      ok (.Ok (none, none), g, deposit r q, next, sourced) ∧ q.val = credited r := by
  obtain ⟨s, hs, vs⟩ := SourceProof.scale_spec 1#u64
  obtain ⟨u, hu, vu⟩ := SourceProof.tick_spec r.controller.current_rate_bps r.pacer.pacing_interval_ns
  have hq := credit_sum r u vu
  rw [ite_eq_left fits] at hq
  obtain ⟨q, hq, vq⟩ := hq
  obtain ⟨n, p, hn, hc, _, vc⟩ := price_refines r q s vs hp
  unfold deposit at hn
  exact ⟨q, by simp [qp.send, hs, hu, hq, hn, hc, vc, vq, short, deposit], vq⟩

theorem bump_packets (g : FlowGeneratorState) (r : RoceGenerator) (h : Sequence g r)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    ∃ p, ¬r.next_psn.val < g.bytes_emitted.val →
      U64.checked_add g.packets_emitted 1#u64 = some p ∧ p.val = g.packets_emitted.val + 1 := by
  by_cases first : ¬r.next_psn.val < g.bytes_emitted.val
  · have hi := increment g.packets_emitted
    rw [ite_eq_left (h.counter first hp)] at hi
    obtain ⟨p, hi⟩ := hi
    exact ⟨_, fun _ => hi⟩
  · exact ⟨g.packets_emitted, fun x => (first x).elim⟩

theorem position (r : RoceGenerator) (n : U64)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (vn : n.val = packetSize (senderConfig r) r.next_psn.val) :
    ∃ pos, r.next_psn + n = ok pos ∧ pos.val = r.next_psn.val + n.val := by
  have lim := U64.le_max r.pacer.total_bytes
  simp only [packetSize, senderConfig] at vn
  exact success (U64.add_spec (x := r.next_psn) (y := n) (by rw [U64.max_eq]; omega))

end RoceProof
