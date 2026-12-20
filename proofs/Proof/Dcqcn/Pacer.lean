import Proof.Dcqcn.Tick

/-! The pacer part of a DCQCN tick is the specification's rate-source tick at the controller's
rate. The proof follows `SourceProof.rate_refines` (Source group, H1a) line for line, from the
same three step results, on a generator of another kind. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open SourceProof

/-- The pacer's facts after a tick: the specification's emission, bucket and next emission. -/
def PacerRefines (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (em : Bool)
    (nxt : Option (PayloadId × U64)) (fresh : Option PacketDescriptor) (terminal : Bool)
    (c' : U128) (g2 : FlowGeneratorState) (seq' sourced' : U64) : Prop :=
  let R := rspec r
  let s := R.tick (sender g r)
  let after := R.after stop.val parent.key.time_ns.val s.1
  em = s.2 ∧ sender g2 {r with credit_quanta := c'} = s.1 ∧ SourceProof.next g2.next_emission = after ∧
    sourced'.val = sourced.val + (if s.2 then 1 else 0) ∧
    g2.flow = g.flow ∧ g2.rng_state = g.rng_state ∧ g2.feedback = g.feedback ∧ g2.kind = g.kind ∧
    if Pending after then
      nxt = some (g2.next_emission.payload, g2.next_emission.departure_time_ns) ∧
        terminal = false ∧
        if s.2 then
          g2.next_emission.payload.val = node.val + nc.val * seq.val ∧ seq'.val = seq.val + 1 ∧
            ∃ size : U64, size.val = R.head s.1.sent ∧
              fresh = some ⟨g2.next_emission.payload, packet.flow, size, false, .Data⟩
        else g2.next_emission.payload = packet.id ∧ seq' = seq ∧ fresh = none
    else nxt = none ∧ fresh = none ∧ terminal = !s.2 ∧ seq' = seq ∧
      g2.next_emission.payload = g.next_emission.payload

theorem pacer_refines (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64)
    (den : 0 < r.rate_denominator.val)
    (ht : g.next_emission.departure_time_ns = parent.key.time_ns)
    (token : packet.size_bytes.val = (rspec r).head g.bytes_emitted.val)
    (scale tick : U128) (hsv : scale.val = r.rate_denominator.val * 1000000000)
    (htv : tick.val = r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val)
    (room2 : ¬ stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val →
      r.credit_quanta.val + 2 * tick.val ≤ U128.max)
    (c' : U128) (hroom : r.credit_quanta.val + tick.val ≤ U128.max) (em : Bool)
    (hem : em = decide (packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val))
    (hc' : c'.val = (if em then r.credit_quanta.val + tick.val - packet.size_bytes.val * 8 * scale.val
      else r.credit_quanta.val + tick.val))
    (g1 g2 : FlowGeneratorState) (seq' sourced' : U64)
    (hcount : if em then
      g1.flow = g.flow ∧ g1.next_emission = g.next_emission ∧ g1.rng_state = g.rng_state ∧
        g1.feedback = g.feedback ∧ g1.kind = g.kind ∧
        g1.packets_emitted.val = g.packets_emitted.val + 1 ∧
        g1.bytes_emitted.val = g.bytes_emitted.val + packet.size_bytes.val ∧
        sourced'.val = sourced.val + 1
      else g1 = g ∧ sourced' = sourced)
    (nxt : Option (PayloadId × U64)) (fresh : Option PacketDescriptor) (terminal : Bool)
    (hsucc : Succeeds node nc stop parent packet g1 {r with credit_quanta := c'} scale tick em seq
      ⟨nxt, fresh, terminal⟩ g2 seq') :
    PacerRefines node nc stop parent packet g r seq sourced em nxt fresh terminal c' g2 seq'
      sourced' := by
  unfold PacerRefines
  have hfit := fits_iff r den packet.size_bytes.val r.credit_quanta.val
  rw [← hsv, ← htv] at hfit
  have hsize : packet.size_bytes.val = min r.packet_size_bytes.val
      (r.total_bytes.val - g.bytes_emitted.val) := token
  have hfit := fits_iff r den packet.size_bytes.val r.credit_quanta.val
  rw [← hsv, ← htv] at hfit
  have hsize : packet.size_bytes.val = min r.packet_size_bytes.val
      (r.total_bytes.val - g.bytes_emitted.val) := token
  have hq : quanta {r with credit_quanta := c'} = quanta r := rfl
  have hq0 : (0 : ℚ) < quanta r := by
    simp only [quanta]; have : (0 : ℚ) < r.rate_denominator.val := by exact_mod_cast den
    positivity
  have hgain := gain_eq r den
  rw [← htv] at hgain
  obtain ⟨hp2, hb2, hf2, hr2, hfb2, hk2, hsucc⟩ := hsucc
  have hhead : (rspec r).head g.bytes_emitted.val = packet.size_bytes.val := token.symm
  cases hE : em
  · rw [hE] at hem hc' hcount
    have hno : ¬ (8 * ((rspec r).head g.bytes_emitted.val : ℚ) ≤
        (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain) := by
      rw [hhead, hfit]; simpa using hem
    obtain ⟨hg1, hso⟩ := hcount
    rw [hg1] at hp2 hb2 hf2 hr2 hfb2 hk2 hsucc
    have hs : (rspec r).tick (sender g r) = (⟨g.bytes_emitted.val, g.packets_emitted.val,
        (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain⟩, false) := by
      simp only [SourceSpec.Rate.tick, sender, hno, ↓reduceIte]
    have hbucket : (c'.val : ℚ) / quanta r =
        (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by
      rw [hc', hgain]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    simp only [hs, hE]
    have hnow : g.next_emission.departure_time_ns = parent.key.time_ns := ht
    by_cases hf : r.total_bytes.val ≤ g.bytes_emitted.val
    · simp only [hf, ↓reduceIte] at hsucc
      obtain ⟨hnx, hne, hseq⟩ := hsucc
      simp only [SourceSpec.Rate.after, rspec_total, hf, ↓reduceIte, Pending]
      simp only [source.Successor.mk.injEq] at hnx
      obtain ⟨hn1, hn2, hn3⟩ := hnx
      refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, hk2, ?_⟩
      · simp only [sender, hp2, hb2, hq, hbucket]
      · simp [next, hne, status, ht]
      · simp [hn1, hn2, hn3, hseq, hne, hE]
    · simp only [hf, ↓reduceIte] at hsucc
      rw [hE] at hsucc
      by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
      · simp only [hs2, ↓reduceIte] at hsucc
        obtain ⟨hnx, hstat, hdep, hpay, hseq⟩ := hsucc
        simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
          Pending]
        simp only [source.Successor.mk.injEq] at hnx
        obtain ⟨hn1, hn2, hn3⟩ := hnx
        refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, hk2, ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket]
        · simp [next, hstat, status, hdep]
        · simp [hn1, hn2, hn3, hseq, hpay, hE]
      · simp only [hs2, ↓reduceIte, Bool.false_eq_true] at hsucc
        obtain ⟨hdep, hstat, hnx, hterm, hpay, hseq, hfr⟩ := hsucc
        have room := room2 hs2
        have hfits : c'.val + tick.val ≤ U128.max := by
          rw [hc']; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have hagree := status_agrees r den c' scale tick hsv htv
          (min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)) hfits
        have hhd : (rspec r).head g.bytes_emitted.val =
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) := rfl
        rw [← hbucket, hhd]
        have hst2 : status g2.next_emission.status =
            if 8 * ((min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) : ℕ) : ℚ)
              ≤ (c'.val : ℚ) / quanta r + (rspec r).gain then .scheduled else .blocked := by
          rw [hstat]; exact hagree
        simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
          Pending, SourceSpec.Rate.ready]
        refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, hk2, ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket]
        · simp only [next, hst2, hdep, decide_eq_true_eq, hhd]
        · rw [if_pos (by split_ifs <;> simp <;> exact le_or_gt _ _)]
          exact ⟨hnx, hterm, by simpa using ⟨hpay, hseq, hfr⟩⟩
  · rw [hE] at hem hc' hcount
    have hyes : 8 * ((rspec r).head g.bytes_emitted.val : ℚ) ≤
        (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by
      rw [hhead, hfit]; simpa using hem.symm
    have hle : packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val := by
      simpa using hem.symm
    obtain ⟨hf1, hn1, hr1, hfb1, hk1, hpk1, hby1, hso⟩ := hcount
    have hs : (rspec r).tick (sender g r) = (⟨g.bytes_emitted.val + packet.size_bytes.val,
        g.packets_emitted.val + 1, (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain -
          8 * packet.size_bytes.val⟩, true) := by
      have hyes' : 8 * (packet.size_bytes.val : ℚ) ≤
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by rwa [hhead] at hyes
      simp only [SourceSpec.Rate.tick, sender, hhead, hyes', ↓reduceIte]
    have hbucket : (c'.val : ℚ) / quanta r =
        (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain - 8 * packet.size_bytes.val := by
      rw [hc', hgain]; simp only [↓reduceIte]
      rw [Nat.cast_sub hle]; push_cast; field_simp; simp only [quanta, hsv]; push_cast; ring
    simp only [hs]
    by_cases hf : r.total_bytes.val ≤ g.bytes_emitted.val + packet.size_bytes.val
    · simp only [hby1, hf, ↓reduceIte] at hsucc
      obtain ⟨hnx, hne, hseq⟩ := hsucc
      simp only [SourceSpec.Rate.after, rspec_total, hf, ↓reduceIte, Pending]
      simp only [source.Successor.mk.injEq] at hnx
      obtain ⟨hn1', hn2', hn3'⟩ := hnx
      refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
        by rw [hfb2, hfb1], by rw [hk2, hk1], ?_⟩
      · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
      · simp [next, hne, hn1, status, ht]
      · simp [hn1', hn2', hn3', hseq, hne, hE, hn1]
    · simp only [hby1, hf, ↓reduceIte] at hsucc
      rw [hE] at hsucc
      by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
      · simp only [hs2, ↓reduceIte] at hsucc
        obtain ⟨hnx, hstat, hdep, hpay, hseq⟩ := hsucc
        simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
          Pending]
        simp only [source.Successor.mk.injEq] at hnx
        obtain ⟨hn1', hn2', hn3'⟩ := hnx
        refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
          by rw [hfb2, hfb1], by rw [hk2, hk1], ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
        · simp [next, hstat, status, hdep]
        · simp [hn1', hn2', hn3', hseq, hpay, hn1, hE]
      · simp only [hs2, ↓reduceIte] at hsucc
        obtain ⟨hdep, hstat, hnx, hterm, hpv, hseq, size, hsz, hfr⟩ := hsucc
        have room := room2 hs2
        have hfits : c'.val + tick.val ≤ U128.max := by
          rw [hc']; simp only [↓reduceIte]; omega
        have hagree := status_agrees r den c' scale tick hsv htv
          (min r.packet_size_bytes.val (r.total_bytes.val - g1.bytes_emitted.val)) hfits
        rw [hby1] at hagree
        have hhd : (rspec r).head (g.bytes_emitted.val + packet.size_bytes.val) =
            min r.packet_size_bytes.val
              (r.total_bytes.val - (g.bytes_emitted.val + packet.size_bytes.val)) := rfl
        rw [← hbucket, hhd]
        have hst2 : status g2.next_emission.status =
            if 8 * ((min r.packet_size_bytes.val
                (r.total_bytes.val - (g.bytes_emitted.val + packet.size_bytes.val)) : ℕ) : ℚ)
              ≤ (c'.val : ℚ) / quanta r + (rspec r).gain then .scheduled else .blocked := by
          rw [hstat]; exact hagree
        simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
          Pending, SourceSpec.Rate.ready]
        refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
          by rw [hfb2, hfb1], by rw [hk2, hk1], ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
        · simp only [next, hst2, hdep, decide_eq_true_eq, hhd]
        · rw [if_pos (by split_ifs <;> simp <;> exact le_or_gt _ _)]
          refine ⟨hnx, hterm, ?_⟩
          exact ⟨hpv, hseq, size, by rw [hsz], hfr⟩

end DcqcnProof
