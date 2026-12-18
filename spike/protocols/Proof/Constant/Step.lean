import Proof.Constant.Reference

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources

/-- A constant emission compares successfully precisely for the positive,
    full-size descriptor and, on a reschedule, the new allocator payload.
    The clock/counter/ID limits follow from the run. -/
theorem sender_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (next : Nat) :
    Source.step (source i.node c) (sender g) i.stop.val next = sender out.generator ↔
      i.packet.size_bytes = c.packet_size_bytes ∧ 0 < c.packet_size_bytes.val ∧
      (due i c (live i g c) → next = payload i) := by
  obtain ⟨h, fits, rfl⟩ := (assembled_iff i g c _).mp run
  have compare (size : i.packet.size_bytes = c.packet_size_bytes)
      (positive : 0 < c.packet_size_bytes.val) :
      Source.step (source i.node c) (sender g) i.stop.val next = sender (expected i g c).generator ↔
      (due i c (live i g c) → next = payload i) := by
    rw [projected_output i g c fits, projected_source i g c next h.2.1 size positive, projected_eq]
  constructor
  · intro eq
    obtain ⟨count, bytes⟩ := source_counters i g c next
    rw [eq] at count bytes
    obtain ⟨packets, actual, _⟩ := output_counters i g c fits
    simp only [sender, packets, actual, total] at count bytes
    have size : i.packet.size_bytes = c.packet_size_bytes :=
      (UScalar.eq_equiv _ _).mpr (Nat.add_left_cancel bytes)
    have positive : 0 < c.packet_size_bytes.val := by split at count <;> omega
    exact ⟨size, positive, (compare size positive).mp eq⟩
  · rintro ⟨size, positive, id⟩
    exact (compare size positive).mpr id

theorem new_payload (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (active : due i c (live i g c)) :
    out.generator.next_emission.payload.val = payload i := by
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c _).mp run
  have room := fits.allocation active
  have id : payload i ≤ U64.max := (of_decide_eq_true room).2
  obtain ⟨l, stop⟩ := Bool.and_eq_true_iff.mp active
  simp only [expected, update, planned, l, of_decide_eq_true stop, ite_true, word_eq id]

/-- The witness takes the successor payload directly from the post-state
    row. The payload bound is needed only on the scheduled path. -/
theorem step_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) :
    Source.step (source i.node c) (sender g) i.stop.val (Sender.payload (sender out.generator)) =
      sender out.generator ↔
      i.packet.size_bytes = c.packet_size_bytes ∧ 0 < c.packet_size_bytes.val := by
  rw [sender_iff i g c out run]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, new_payload i g c out run⟩⟩

theorem active_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) :
    Sender.active (sender out.generator) = due i c (live i g c) ∧
      out.packet.isSome = due i c (live i g c) ∧
      out.sequence.val = i.sequence.val + (if due i c (live i g c) then 1 else 0) := by
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c _).mp run
  by_cases active : due i c (live i g c)
  · have seq : i.sequence.val + 1 ≤ U64.max := (of_decide_eq_true (fits.allocation active)).1
    obtain ⟨l, stop⟩ := Bool.and_eq_true_iff.mp active
    simp only [expected, update, planned, sender, Sender.active, status, l, of_decide_eq_true stop,
      ite_true, word_eq seq, due, decide_true]
    exact ⟨rfl, rfl, rfl⟩
  · by_cases l : live i g c
    · have beyond : ¬ deadline i c ≤ i.stop.val := by simpa [due, l] using active
      simp [expected, update, planned, sender, Sender.active, status, l, beyond, due]
    · simp [expected, update, planned, sender, Sender.active, status, l, due]

theorem counters (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) :
    out.generator.packets_emitted.val = g.packets_emitted.val + 1 ∧
    out.generator.bytes_emitted.val = g.bytes_emitted.val + i.packet.size_bytes.val ∧
    out.sourced.val = i.sourced.val + 1 ∧
    out.generator.kind = g.kind ∧ out.generator.flow = g.flow ∧
    out.generator.rng_state = g.rng_state ∧ out.generator.feedback = g.feedback := by
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c _).mp run
  obtain ⟨packets, bytes, sourced⟩ := output_counters i g c fits
  exact ⟨packets, bytes, sourced, rfl, rfl, rfl, rfl⟩

end ConstantProof
