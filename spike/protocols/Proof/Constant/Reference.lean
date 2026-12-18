import Proof.Constant.Machine
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.Sources

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources

def status : GeneratorStatus → Rate.Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Stopped => .stopped
  | .Finished => .finished

def byDuration (c : ConstantGenerator) : Bool :=
  match c.termination with | .DurationNs _ => true | .Bytes _ => false

def limit (c : ConstantGenerator) : Nat :=
  match c.termination with | .DurationNs n | .Bytes n => n.val

/-- Projection of an ordinary constant declaration. -/
def source (node : NodeId) (c : ConstantGenerator) : Source :=
  Source.mk node.val c.first_departure_ns.val c.interval_ns.val c.packet_size_bytes.val
    (byDuration c) (limit c) none

def sender (g : FlowGeneratorState) : Sender :=
  Sender.mk g.packets_emitted.val g.bytes_emitted.val (status g.next_emission.status)
    g.next_emission.departure_time_ns.val g.next_emission.payload.val 0

def projected (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (next : Nat) : Sender :=
  let count := g.packets_emitted.val + 1
  let bytes := total i g
  if live i g c then
    if deadline i c ≤ i.stop.val then Sender.mk count bytes .scheduled (deadline i c) next 0
    else Sender.mk count bytes .stopped (deadline i c) g.next_emission.payload.val 0
  else Sender.mk count bytes .finished g.next_emission.departure_time_ns.val g.next_emission.payload.val 0

theorem projected_output (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    (fits : Fits i g c) :
    sender (expected i g c).generator = projected i g c (payload i) := by
  simp only [sender, expected, update, planned, projected, word_eq fits.packets, word_eq fits.bytes]
  by_cases l : live i g c
  · have time : deadline i c ≤ U64.max := next_fits c _ _ fits.clock l
    by_cases h : deadline i c ≤ i.stop.val
    · have room := fits.allocation (by simp [due, l, h])
      have id : payload i ≤ U64.max := (of_decide_eq_true room).2
      simp only [l, h, ite_true, status, word_eq time, word_eq id]
    · simp only [l, h, ite_true, ite_false, status, word_eq time]
  · simp [l, status]

theorem projected_source (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (next : Nat)
    (timestamp : g.next_emission.departure_time_ns = i.trigger.key.time_ns)
    (size : i.packet.size_bytes = c.packet_size_bytes) (positive : 0 < c.packet_size_bytes.val) :
    Source.step (source i.node c) (sender g) i.stop.val next = projected i g c next := by
  have emitted : g.bytes_emitted.val + c.packet_size_bytes.val > g.bytes_emitted.val := by omega
  cases term : c.termination
  case' Bytes n => by_cases fin : g.bytes_emitted.val + c.packet_size_bytes.val < n.val
  case' DurationNs n => by_cases fin : deadline i c < c.first_departure_ns.val + n.val
  all_goals
    by_cases later : i.stop.val < deadline i c <;>
      simp only [Source.step, source, sender, projected, timestamp, byDuration, limit, term,
        total, size, live, more, emitted, ge_iff_le, gt_iff_lt, decide_eq_true_eq, ← not_lt,
        show i.trigger.key.time_ns.val + c.interval_ns.val = deadline i c from rfl,
        fin, later, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem projected_eq (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (x y : Nat) :
    projected i g c x = projected i g c y ↔ (due i c (live i g c) → x = y) := by
  by_cases l : live i g c <;> by_cases before : deadline i c ≤ i.stop.val <;>
    simp [projected, due, l, before]

theorem source_counters (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (next : Nat) :
    let after := Source.step (source i.node c) (sender g) i.stop.val next
    Sender.count after = g.packets_emitted.val + (if 0 < c.packet_size_bytes.val then 1 else 0) ∧
    Sender.bytes after = g.bytes_emitted.val + c.packet_size_bytes.val := by
  simp [Source.step, source, sender]

theorem output_counters (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    (fits : Fits i g c) :
    let out := expected i g c
    out.generator.packets_emitted.val = g.packets_emitted.val + 1 ∧
    out.generator.bytes_emitted.val = total i g ∧ out.sourced.val = i.sourced.val + 1 := by
  exact ⟨word_eq fits.packets, word_eq fits.bytes, word_eq fits.sourced⟩

end ConstantProof
