import Proof.Source.Tick
import LeanGuard.Days.Semantics

/-! The shipped rate tick agrees with `LeanGuard.Days.Semantics.Rate.tick`,
the quanta-level tick that LeanGuard replays over the rate transition records
(`MechanismEventLog.checkRow`) and the captured transport senders
(`certificate_capture/transport.rs`, `Sources.lean`). -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-- LeanGuard's pacing state of a rate generator. -/
def guardState (g : FlowGeneratorState) (r : RateGenerator) : LeanGuard.Days.Semantics.Rate.State :=
  ⟨r.rate_numerator_bits_per_second.val, r.rate_denominator.val, r.pacing_interval_ns.val,
    r.packet_size_bytes.val, r.total_bytes.val, g.bytes_emitted.val, r.credit_quanta.val⟩

/-- LeanGuard's name of a generator status. -/
def guardStatus : GeneratorStatus → LeanGuard.Days.Semantics.Rate.Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

theorem cost_eq (s : LeanGuard.Days.Semantics.Rate.State) (h : ℕ) :
    LeanGuard.Days.Semantics.Rate.packetCost s h = h * 8 * (s.rateDenominator * 1000000000) := by
  simp only [LeanGuard.Days.Semantics.Rate.packetCost]; ring

theorem credit_eq (s : LeanGuard.Days.Semantics.Rate.State) :
    LeanGuard.Days.Semantics.Rate.tickCredit s = s.rateNumeratorBitsPerSecond * s.pacingIntervalNs :=
  rfl

/-- A shipped tick and LeanGuard's tick from the same state agree on the
bytes sent, the bytes and credit after it, the next status and the next
deadline (the tick's own when the source finished), and the shipped
packet counter grows by one exactly when bytes leave. -/
def Guarded (stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (t : source.Tick) (g' : FlowGeneratorState) :
    Prop :=
  let e := LeanGuard.Days.Semantics.Rate.tick (guardState g r) packet.size_bytes.val
    parent.key.time_ns.val stop.val
  ∃ r' : RateGenerator, g'.kind = .Rate r' ∧ r' = {r with credit_quanta := r'.credit_quanta} ∧
    (if t.emitted then packet.size_bytes.val else 0) = e.emittedBytes ∧
    g'.bytes_emitted.val = e.state.emittedBytes ∧ r'.credit_quanta.val = e.state.creditQuanta ∧
    guardStatus g'.next_emission.status = e.nextStatus ∧
    g'.next_emission.departure_time_ns.val = e.nextTimeNs.getD parent.key.time_ns.val ∧
    g'.packets_emitted.val = g.packets_emitted.val + (if t.emitted then 1 else 0)

theorem rate_guarded (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (due : Due g r parent)
    (token : packet.size_bytes.val =
      min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val))
    (room : r.credit_quanta.val +
      2 * (r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val) ≤ U128.max) :
    ∃ res g' seq' sourced',
      source.rate node nc stop parent packet g seq sourced = ok (res, g', seq', sourced') ∧
      match res with
      | .Ok (some t) => Guarded stop parent packet g r t g'
      | .Ok none => False
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node := by
  obtain ⟨res, g', seq', sourced', hrun, hres⟩ :=
    rate_composes node nc stop parent packet g r seq sourced due token
  refine ⟨res, g', seq', sourced', hrun, ?_⟩
  rcases res with (_ | t) | e
  · exact hres
  · obtain ⟨scale, tick, hsv, htv, c', hroom, hem, hc', g1, g2, hcount, hsucc, hg', -⟩ := hres
    obtain ⟨-, -, -, ht⟩ := due
    subst hg'
    refine ⟨{r with credit_quanta := c'}, rfl, rfl, ?_⟩
    obtain ⟨hp2, hb2, -, -, -, -, hsucc⟩ := hsucc
    have hnow : g.next_emission.departure_time_ns.val = parent.key.time_ns.val := by rw [ht]
    rw [← htv] at room
    simp only [LeanGuard.Days.Semantics.Rate.tick, cost_eq, credit_eq, guardState, ← hsv, ← htv]
    cases hE : t.emitted
    · rw [hE] at hem hc' hcount
      obtain ⟨hg1, -⟩ := hcount
      rw [hg1] at hp2 hb2 hsucc
      have hno : ¬ packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val := by
        simpa using hem
      have hc : c'.val = r.credit_quanta.val + tick.val := by simpa using hc'
      simp only [hno, ↓reduceIte, add_zero, Bool.false_eq_true]
      by_cases hf : r.total_bytes.val ≤ g.bytes_emitted.val
      · simp only [hf, ↓reduceIte] at hsucc
        obtain ⟨-, hne, -⟩ := hsucc
        simp [hf, hb2, hc, hne, guardStatus, hp2, hnow]
      · simp only [hf, ↓reduceIte] at hsucc
        by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨-, hstat, hdep, -, -⟩ := hsucc
          simp [hf, hs2, hb2, hc, hstat, hdep, guardStatus, hp2]
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨hdep, hstat, -⟩ := hsucc
          have hfits : c'.val + tick.val ≤ U128.max := by rw [hc]; omega
          rw [hc] at hstat hfits
          simp only [hf, hs2, ↓reduceIte, hfits, true_and] at hstat ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            first | simp [hb2, hc, hdep, hp2] | (rw [hstat]; split_ifs <;> rfl)
    · rw [hE] at hem hc' hcount
      obtain ⟨-, hn1, -, -, -, hpk1, hby1, -⟩ := hcount
      have hyes : packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val := by
        simpa using hem.symm
      have hc : c'.val = r.credit_quanta.val + tick.val - packet.size_bytes.val * 8 * scale.val := by
        simpa using hc'
      have hcredit : (if packet.size_bytes.val = 0 then r.credit_quanta.val + tick.val
          else r.credit_quanta.val + tick.val - packet.size_bytes.val * 8 * scale.val) = c'.val := by
        rw [hc]; split_ifs with h0 <;> simp [h0]
      simp only [hyes, ↓reduceIte, hcredit]
      have hhd1 : g1.next_emission.departure_time_ns.val = parent.key.time_ns.val := by
        rw [hn1, ht]
      by_cases hf : r.total_bytes.val ≤ g1.bytes_emitted.val
      · simp only [hf, ↓reduceIte] at hsucc
        obtain ⟨-, hne, -⟩ := hsucc
        have hf' : r.total_bytes.val ≤ g.bytes_emitted.val + packet.size_bytes.val := by omega
        simp [hf', hb2, hby1, hne, guardStatus, hp2, hpk1, hhd1]
      · simp only [hf, ↓reduceIte] at hsucc
        have hf' : ¬ r.total_bytes.val ≤ g.bytes_emitted.val + packet.size_bytes.val := by omega
        by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨-, hstat, hdep, -, -⟩ := hsucc
          simp [hf', hs2, hb2, hby1, hstat, hdep, guardStatus, hp2, hpk1]
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨hdep, hstat, -⟩ := hsucc
          have hfits : c'.val + tick.val ≤ U128.max := by rw [hc]; omega
          rw [hby1] at hstat
          simp only [hf', hs2, ↓reduceIte, hfits, true_and] at hstat ⊢
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            first | simp [hb2, hby1, hdep, hp2, hpk1] | (rw [hstat]; split_ifs <;> rfl)
  · exact hres

end SourceProof
