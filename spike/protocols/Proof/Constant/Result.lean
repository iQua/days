import Proof.Constant.Child
import Proof.Constant.Grid

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources
open LeanGuard.Shared.Witness (Stamp)

variable {i : Input} {g : FlowGeneratorState} {c : ConstantGenerator} {out : Output}

/-- Complete projected sender including both terminal states. The next
    payload argument matters only for a scheduled next tick. -/
theorem grid_result (h : Grid i g c) (run : assembled i g c = ok (.ok out)) :
    let k := g.packets_emitted.val + 1
    let s := sender out.generator
    s = Source.step (source i.node c) (sender g) i.stop.val (Sender.payload s) ∧
    dispatch i g c s [i.packet.id.val] = true ∧
    s = Sender.mk k (k * c.packet_size_bytes.val)
      (if k = packetCount c then .finished
       else if tickTime c k ≤ i.stop.val then .scheduled else .stopped)
      (if k = packetCount c then tickTime c (k-1) else tickTime c k)
      (if k < packetCount c ∧ tickTime c k ≤ i.stop.val then payload i
       else g.next_emission.payload.val) 0 := by
  refine ⟨((step_iff i g c out run).mpr ⟨h.descriptor, h.positive⟩).symm,
    (dispatch_iff i g c out run _).mpr ⟨h.descriptor, h.positive, rfl⟩, ?_⟩
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c out).mp run
  obtain ⟨bytes, clock⟩ := grid_arithmetic h
  have inside := h.index
  by_cases last : g.packets_emitted.val + 1 = packetCount c
  · have done : ¬ live i g c := by rw [grid_remaining h, last]; simp
    simp [projected_output i g c fits, projected, done, bytes, h.time, last,
      show packetCount c - 1 = g.packets_emitted.val by omega]
  · have before : g.packets_emitted.val + 1 < packetCount c := by omega
    have remaining := (grid_remaining h).mpr before
    simp only [projected_output i g c fits, projected, remaining, bytes, clock,
      last, before, ite_false, ite_true, true_and]
    split <;> rfl

/-- Packet and event context of an ordinary constant flow. The generator
    lookup and the association between the packet and trigger are inputs. -/
structure Ordinary (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    extends Grid i g c where
  kind : g.kind = .Constant c
  arrival : i.trigger.kind = .PacketArrival
  phase : i.trigger.key.phase.val = 0
  target : i.trigger.target = i.node
  origin : i.trigger.key.origin_node = i.node
  id : i.packet.id = i.trigger.payload
  flow : i.packet.flow = g.flow
  data : i.packet.kind = .Data
  clear : i.packet.ecn_marked = false

/-- Re-entry context for a new local source packet. The origin sequence
    belongs to the caller. No global event dispatch is assumed here. -/
def nextInput (i : Input) (out : Output) (c : ConstantGenerator) (seq : U64) : Input :=
  let e := out.generator.next_emission
  {i with
    sequence := out.sequence
    sourced := out.sourced
    trigger := timer i.node e seq
    packet := successor i c e.payload}

theorem ordinary_tick (h : Ordinary i g c) (stamp : Stamp) :
    event_phase i.trigger.kind = ok i.trigger.key.phase ∧
    tick (sender g) i.node c (arrival i.trigger) (data stamp i.packet) = true ∧
    (∃ h₁ h₂,
      certificate_capture.witnesses.event_kind i.trigger.kind = ok (toStr (arrival i.trigger).kind h₁) ∧
      certificate_capture.packet_kind_name i.packet.kind = ok (toStr (data stamp i.packet).kind h₂)) := by
  have phase : i.trigger.key.phase = 0#u16 := (UScalar.eq_equiv _ _).mpr h.phase
  have unblocked : g.next_emission.status ≠ .Blocked := by rw [h.trigger.1]; simp
  exact ⟨by rw [h.arrival, phase]; rfl,
    (tick_iff i g c stamp unblocked).mpr ⟨h.trigger, h.phase, h.target, h.origin, h.clear, h.descriptor⟩,
    labels _ _ stamp h.arrival h.data⟩

/-- The emitted descriptor and timer re-establish the same local source
    preconditions. Every inactive successor has no packet or cursor change. -/
theorem continuation (h : Ordinary i g c) (run : assembled i g c = ok (.ok out)) (seq : U64) :
    if Sender.active (sender out.generator) then
      let j := nextInput i out c seq
      out.packet = some j.packet ∧ Ordinary j out.generator c ∧
      j.trigger.key.time_ns.val ≤ j.stop.val ∧
      (0 < i.nodeCount.val → payload i < payload j)
    else out.packet = none ∧ out.sequence = i.sequence := by
  obtain ⟨count, bytes, _, kind, flow, _, _⟩ := counters i g c out run
  rw [(active_iff i g c out run).1]
  split
  · rename_i active
    obtain ⟨tag, time, early, _, _, increment, produced⟩ := scheduled i g c out run active
    obtain ⟨totalBytes, clock⟩ := grid_arithmetic h.toGrid
    have next : Grid (nextInput i out c seq) out.generator c := by
      refine ⟨h.positive, h.interval, ?_, ?_, ?_, ⟨tag, rfl, rfl⟩, rfl⟩
      · rw [count]
        exact ((grid_due h.toGrid).mp active).1
      · rw [count, bytes]
        exact totalBytes
      · rw [count, time]
        exact clock
    refine ⟨produced, ⟨next, kind.trans h.kind, rfl, rfl, rfl, rfl, rfl,
      h.flow.trans flow.symm, rfl, rfl⟩, early, ?_⟩
    intro pos
    simp only [payload, nextInput, increment, Nat.mul_succ]
    omega
  · rename_i idle
    have nothing : out.packet = none := by
      have p := (active_iff i g c out run).2.1
      simpa [idle] using p
    have same := (active_iff i g c out run).2.2
    exact ⟨nothing, (UScalar.eq_equiv _ _).mpr (by simpa [idle] using same)⟩

end ConstantProof
