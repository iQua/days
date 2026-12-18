import Proof.Constant.Step

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources

/-- Same natural count as the separately extracted compiler's
    RoceInitProof.packet_count_constant, after the parameter projection
    at compile.rs:5074–5087. This file imports only the executor graph. -/
def packetCount (c : ConstantGenerator) : Nat :=
  match c.termination with
  | .Bytes length => length.val ⌈/⌉ c.packet_size_bytes.val
  | .DurationNs length => length.val ⌈/⌉ c.interval_ns.val

def tickTime (c : ConstantGenerator) (k : Nat) : Nat :=
  c.first_departure_ns.val + k * c.interval_ns.val

/-- Local recurrence assumptions for a scheduled ordinary packet.
    No assumption about the trigger being within the simulation cut. -/
structure Grid (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) : Prop where
  positive : 0 < c.packet_size_bytes.val
  interval : 0 < c.interval_ns.val
  index : g.packets_emitted.val < packetCount c
  bytes : g.bytes_emitted.val = g.packets_emitted.val * c.packet_size_bytes.val
  time : g.next_emission.departure_time_ns.val = tickTime c g.packets_emitted.val
  trigger : matched g.next_emission i.trigger
  descriptor : i.packet.size_bytes = c.packet_size_bytes

variable {i : Input} {g : FlowGeneratorState} {c : ConstantGenerator}

theorem count_fits (c : ConstantGenerator)
    (size : 0 < c.packet_size_bytes.val) (interval : 0 < c.interval_ns.val) :
    packetCount c ≤ U64.max := by
  have bound (length step : U64) (pos : 0 < step.val) :
      length.val ⌈/⌉ step.val ≤ U64.max := by
    rw [ceilDiv_le_iff_le_mul pos]
    have le : length.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max length
    calc
      length.val ≤ U64.max := le
      _ = 1 * U64.max := (Nat.one_mul _).symm
      _ ≤ step.val * U64.max := Nat.mul_le_mul_right _ pos
  cases term : c.termination <;> simp only [packetCount, term]
  · exact bound _ _ size
  · exact bound _ _ interval

theorem grid_arithmetic (h : Grid i g c) :
    total i g = (g.packets_emitted.val + 1) * c.packet_size_bytes.val ∧
    deadline i c = tickTime c (g.packets_emitted.val + 1) := by
  constructor
  · simp only [total, h.bytes, h.descriptor, Nat.succ_mul]
  · simp only [deadline, ← h.trigger.2.1, h.time, tickTime, Nat.succ_mul, Nat.add_assoc]

theorem grid_remaining (h : Grid i g c) :
    live i g c = true ↔ g.packets_emitted.val + 1 < packetCount c := by
  have div (a b k : Nat) (pos : 0 < b) : k < a ⌈/⌉ b ↔ k * b < a := by
    rw [← not_le, ceilDiv_le_iff_le_mul pos, Nat.mul_comm b k, not_le]
  obtain ⟨bytes, time⟩ := grid_arithmetic h
  cases term : c.termination with
  | Bytes n =>
    simp only [live, more, term, decide_eq_true_eq, bytes, packetCount, div _ _ _ h.positive]
  | DurationNs n =>
    simp only [live, more, term, decide_eq_true_eq, packetCount, div _ _ _ h.interval,
      show i.trigger.key.time_ns.val + c.interval_ns.val = deadline i c from rfl,
      time, tickTime, Nat.add_lt_add_iff_left]

theorem grid_due (h : Grid i g c) :
    due i c (live i g c) = true ↔
      g.packets_emitted.val + 1 < packetCount c ∧
      tickTime c (g.packets_emitted.val + 1) ≤ i.stop.val := by
  simp only [due, Bool.and_eq_true, decide_eq_true_eq, grid_remaining h, (grid_arithmetic h).2]

def gridTimeFits (c : ConstantGenerator) (k : Nat) : Prop :=
  match c.termination with
  | .Bytes _ => k < packetCount c → tickTime c k ≤ U64.max
  | .DurationNs duration => c.first_departure_ns.val + duration.val ≤ U64.max

theorem grid_time (h : Grid i g c) :
    clockFits i g c = true ↔ gridTimeFits c (g.packets_emitted.val + 1) := by
  cases term : c.termination with
  | Bytes n =>
    have lt : total i g < n.val ↔ g.packets_emitted.val + 1 < packetCount c := by
      rw [← grid_remaining h]
      simp only [live, more, term, decide_eq_true_eq]
    simp only [clockFits, timeFits, gridTimeFits, term, decide_eq_true_eq, lt,
      show i.trigger.key.time_ns.val + c.interval_ns.val = deadline i c from rfl,
      (grid_arithmetic h).2]
  | DurationNs n => simp [clockFits, timeFits, gridTimeFits, term]

/-- Exact domain at any prior dispatch index. The packet counter always
    fits. The sequence tests apply only before the count and inside stop. -/
theorem grid_success_iff (h : Grid i g c) :
    let k := g.packets_emitted.val + 1
    (∃ out, assembled i g c = ok (.ok out)) ↔
      k * c.packet_size_bytes.val ≤ U64.max ∧ gridTimeFits c k ∧
      (k < packetCount c → tickTime c k ≤ i.stop.val →
        i.sequence.val < U64.max ∧ payload i ≤ U64.max) ∧
      i.sourced.val < U64.max := by
  dsimp only
  constructor
  · rintro ⟨out, run⟩
    obtain ⟨_, fits, _⟩ := (assembled_iff i g c out).mp run
    exact ⟨(grid_arithmetic h).1 ▸ fits.bytes, (grid_time h).mp fits.clock,
      fun left before => of_decide_eq_true
        (fits.allocation ((grid_due h).mpr ⟨left, before⟩)), fits.sourced⟩
  · rintro ⟨bytes, clock, alloc, sourcing⟩
    refine ⟨_, (assembled_iff i g c _).mpr ⟨h.trigger, ?_, rfl⟩⟩
    refine ⟨Nat.lt_of_lt_of_le h.index (count_fits c h.positive h.interval),
      ?_, (grid_time h).mpr clock, ?_, sourcing⟩
    · rwa [(grid_arithmetic h).1]
    · intro dueNow
      obtain ⟨lt, before⟩ := (grid_due h).mp dueNow
      exact decide_eq_true (alloc lt before)

end ConstantProof
