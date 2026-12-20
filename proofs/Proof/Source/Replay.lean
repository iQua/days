import Proof.Source.Transport
import LeanGuard.Days.Sources

/-! LeanGuard replays the constant senders that `certificate_capture/transport.rs` captures with
`LeanGuard.Days.Sources.Source.step` (`Sources.lean`). Its constant step is the specification's
emission (`replay_emit`), and the shipped constant step agrees with it on the captured fields
(`constant_replayed`), as `rate_guarded` does for the rate tick. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-- LeanGuard's name of a specification status. -/
def guardOf : SourceSpec.Status → LeanGuard.Days.Semantics.Rate.Status
  | .scheduled => .scheduled
  | .blocked => .blocked
  | .finished => .finished
  | .stopped => .stopped

/-- The capture's `termination` column: whether the limit is a duration. -/
def isDuration : SourceSpec.Limit → Bool
  | .bytes _ => false
  | .duration _ => true

/-- The capture's `limit` column. -/
def limitOf : SourceSpec.Limit → ℕ
  | .bytes b => b
  | .duration d => d

/-- The constant source LeanGuard reads from the capture's source row. -/
def replaySource (node : ℕ) (c : SourceSpec.Constant) : LeanGuard.Days.Sources.Source :=
  ⟨node, c.first, c.interval, c.size, isDuration c.limit, limitOf c.limit, none⟩

/-- LeanGuard's constant step from a sender after `k` emissions, due at packet `k`'s departure,
is the specification's emission of packet `k`; a scheduled successor takes the next payload and
any other keeps its own. -/
theorem replay_emit (c : SourceSpec.Constant) (node stop k payload credit np : ℕ)
    (status : LeanGuard.Days.Semantics.Rate.Status) (positive : 0 < c.size) :
    LeanGuard.Days.Sources.Source.step (replaySource node c)
      ⟨k, k * c.size, status, c.departure k, payload, credit⟩ stop np =
    ⟨(c.emit stop k).packets, (c.emit stop k).bytes, guardOf (c.emit stop k).next.status,
      (c.emit stop k).next.time,
      if (c.emit stop k).next.status = .scheduled then np else payload, 0⟩ := by
  obtain ⟨first, interval, size, limit⟩ := c
  simp only at positive
  have hb : k * size + size = (k + 1) * size := by ring
  have ht : first + k * interval + interval = first + (k + 1) * interval := by ring
  have he : k * size < (k + 1) * size := by omega
  by_cases h2 : first + (k + 1) * interval ≤ stop
  all_goals
    have h2' : (stop < first + (k + 1) * interval) ↔ ¬ (first + (k + 1) * interval ≤ stop) :=
      by omega
    cases limit with
    | bytes B =>
      simp only [LeanGuard.Days.Sources.Source.step, replaySource, isDuration, limitOf,
        SourceSpec.Constant.emit, SourceSpec.Constant.after, SourceSpec.Constant.sends,
        SourceSpec.Constant.departure, hb, ht]
      by_cases h1 : (k + 1) * size < B
      · have h1' : ¬ B ≤ (k + 1) * size := by omega
        simp [h1, h1', h2, h2', he, guardOf]
      · have h1' : B ≤ (k + 1) * size := by omega
        simp [h1, h1', he, guardOf]
    | duration D =>
      simp only [LeanGuard.Days.Sources.Source.step, replaySource, isDuration, limitOf,
        SourceSpec.Constant.emit, SourceSpec.Constant.after, SourceSpec.Constant.sends,
        SourceSpec.Constant.departure, hb, ht]
      by_cases h1 : first + (k + 1) * interval < first + D
      · have h1' : ¬ first + D ≤ first + (k + 1) * interval := by omega
        simp [h1, h1', h2, h2', he, guardOf]
      · have h1' : first + D ≤ first + (k + 1) * interval := by omega
        simp [h1, h1', he, guardOf]

/-- The sender LeanGuard reads from the capture's sender row of a constant generator; the row's
credit column is empty, which LeanGuard reads as 0. -/
def replaySender (g : FlowGeneratorState) : LeanGuard.Days.Sources.Sender :=
  ⟨g.packets_emitted.val, g.bytes_emitted.val, guardStatus g.next_emission.status,
    g.next_emission.departure_time_ns.val, g.next_emission.payload.val, 0⟩

theorem guardStatus_eq (s : GeneratorStatus) : guardStatus s = guardOf (status s) := by
  cases s <;> rfl

/-- **The constant replay.** Under the premises of `constant_refines` and the positive packet size
admission guarantees, every `Ok` result of the shipped constant step is LeanGuard's replayed step
from the captured source and sender rows, with the successor's payload as the next payload. -/
theorem constant_replayed (node : NodeId) (nc stop : U64) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (c : ConstantGenerator) (seq : U64)
    (kind : g.kind = .Constant c)
    (due : g.next_emission.status = .Scheduled ∧
      g.next_emission.departure_time_ns = parent.key.time_ns ∧
      g.next_emission.payload = parent.payload)
    (size : packet.size_bytes = c.packet_size_bytes) (positive : 0 < c.packet_size_bytes.val)
    (consistent : (spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val
      (next g.next_emission)) :
    ∃ r g' seq', source.constant node nc stop parent packet g seq = ok (r, g', seq') ∧
      match r with
      | .Ok _ => LeanGuard.Days.Sources.Source.step (replaySource node.val (spec c))
          (replaySender g) stop.val g'.next_emission.payload.val = replaySender g'
      | .Err e => e = .CounterOverflow node ∨ e = .GeneratorTimeOverflow packet.flow ∨
          e = .PayloadSequenceOverflow node := by
  obtain ⟨r, g', seq', hrun, hres⟩ :=
    constant_refines node nc stop parent packet g c seq kind due size consistent
  refine ⟨r, g', seq', hrun, ?_⟩
  rcases r with out | e
  · obtain ⟨hp, hb, hn, -, -, -, -, hpay⟩ := hres
    obtain ⟨hbytes, hc⟩ := consistent
    simp only [next, due.1, status] at hc
    obtain ⟨-, htime⟩ := hc
    have hS : 0 < (spec c).size := positive
    simp only [replaySender]
    rw [hbytes, htime, replay_emit (spec c) node.val stop.val _ _ 0 _ _ hS, guardStatus_eq]
    have hst : status g'.next_emission.status =
        ((spec c).emit stop.val g.packets_emitted.val).next.status := by
      rw [← hn]; rfl
    have htm : g'.next_emission.departure_time_ns.val =
        ((spec c).emit stop.val g.packets_emitted.val).next.time := by
      rw [← hn]; rfl
    rw [hp, hb, hst, htm]
    split_ifs at hpay ⊢ with hs
    · rfl
    · rw [hpay.2.2]
  · exact hres

end SourceProof
