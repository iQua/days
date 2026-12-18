import Proof.RoceInit.Funs
import Proof.Words

namespace RoceInitProof

open Aeneas Aeneas.Std Result Protocols RustRoceInit.scenario.compile

/-- Packet-count branch used by every byte-terminated RoCE queue pair.
    No condition on total bytes, initial delay, or pacing interval is needed. -/
theorem packet_count_roce (t : TrafficKey) (id bytes : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .Bytes bytes) (hm : t.packet_size_bytes.val ≠ 0) :
    ∃ n, packet_count t = ok n ∧ n.val = bytes.val ⌈/⌉ t.packet_size_bytes.val := by
  simpa [packet_count, hk, ht] using success
    (core.num.U64.div_ceil.spec bytes t.packet_size_bytes hm)

theorem packet_count_roce_zero_size (t : TrafficKey) (id bytes : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .Bytes bytes) (hm : t.packet_size_bytes.val = 0) :
    packet_count t = fail .divisionByZero := by
  simp [packet_count, hk, ht]
  exact UScalar.div_ceil_zero _ _ hm

theorem packet_count_roce_duration (t : TrafficKey) (id ns : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .DurationNs ns) : packet_count t = fail .panic := by
  simp [packet_count, hk, ht]

/-- Which quantity bounds a constant source and how much one tick advances it. -/
def extentStep (t : TrafficKey) : U64 × U64 :=
  match t.termination with
  | .Bytes bytes => (bytes, t.packet_size_bytes)
  | .DurationNs ns => (ns, t.interval_ns)

theorem packet_count_constant (t : TrafficKey) (hk : t.kind = .Constant) :
    let (extent, step) := extentStep t
    if extent.val ≠ 0 ∧ step.val = 0 then packet_count t = fail .divisionByZero
    else ∃ n, packet_count t = ok n ∧ n.val = extent.val ⌈/⌉ step.val := by
  have eq : packet_count t = (do
      let (e, s) := extentStep t
      if e = 0#u64 then ok 0#u64
      else
        let i ← e - 1#u64
        let q ← i / s
        1#u64 + q) := by
    cases ht : t.termination <;> simp [packet_count, hk, ht, extentStep]
  rw [eq]
  generalize extentStep t = pair
  obtain ⟨e, s⟩ := pair
  simp only [UScalar.eq_equiv, show (0#u64).val = 0 by rfl]
  by_cases he : e.val = 0
  · simp [he]
  obtain ⟨i, hi, vi, _⟩ := success (U64.sub_spec (x := e) (y := 1#u64)
    (show 1 ≤ e.val by omega))
  change i.val = e.val - 1 at vi
  by_cases hs : s.val = 0
  · have hz : s = 0#u64 := (UScalar.eq_equiv _ _).mpr hs
    have hd : i / 0#u64 = fail .divisionByZero := rfl
    simp [he, hi, hz, hd]
  obtain ⟨q, hq, vq⟩ := success (U64.div_spec i hs)
  obtain ⟨n, hn, vn⟩ := success (U64.add_spec (x := 1#u64) (y := q) (by
    change 1 + q.val ≤ _
    have := U64.le_max e
    have := Nat.div_le_self i.val s.val
    rw [U64.max_eq]
    omega))
  simp [he, hs, hi, hq, hn]
  rw [vn, vq, vi, Nat.ceilDiv_eq_add_pred_div, show e.val + s.val - 1 =
    e.val - 1 + s.val by omega, Nat.add_div_right _ (by omega), Nat.add_comm]
  rfl

end RoceInitProof
