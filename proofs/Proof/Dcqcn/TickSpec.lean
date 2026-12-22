import Proof.Dcqcn.Pacer

/-! An unreliable DCQCN flow's pacing tick (`scalar::dcqcn::tick`) is the specification's tick
(`DcqcnHostSpec.tick`): the controller advance at the tick's bound, the rate-source tick at the
advanced controller's rate, the next emission, the freeze when no tick follows, and the record. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Dcqcn

/-- The pacer at the advanced controller's rate. -/
def paced (r : RateGenerator) (rate : U64) : RateGenerator :=
  { r with rate_numerator_bits_per_second := rate }

theorem rspec_paced (r : RateGenerator) (den : r.rate_denominator.val = 1) (rate : U64) :
    SourceProof.rspec (paced r rate) = (pace r).at rate.val := by
  simp [SourceProof.rspec, DcqcnHostSpec.Pacing.at, pace, paced, den]

theorem pending_iff (n : SourceSpec.Next) :
    DcqcnHostSpec.pending n = decide (SourceProof.Pending n) := by
  simp [DcqcnHostSpec.pending, SourceProof.Pending]

theorem head_paced (r : RateGenerator) (rate : U64) (n : ℕ) :
    (SourceProof.rspec (paced r rate)).head n = min r.packet_size_bytes.val (r.total_bytes.val - n) := by
  simp [SourceSpec.Rate.head, SourceProof.rspec, paced]

theorem tickBound_eq (now : ℕ) : DcqcnHostSpec.tickBound now = later now 1 := rfl

/-- The specification's tick once the controller advance is known. -/
theorem spec_tick (c : Config) (p : DcqcnHostSpec.Pacing) (ctrl : State) (pacer : SourceSpec.Rate.Sender)
    (nx0 : SourceSpec.Next) (arr : ℕ) (now stop : ℕ) (ct : State) (k : Counts)
    (h : materialize c ctrl (DcqcnHostSpec.tickBound now) = (ct, k)) :
    DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop =
      ⟨⟨(if !DcqcnHostSpec.pending ((p.at ct.currentRateBps).after stop now
              ((p.at ct.currentRateBps).tick pacer).1)
            then settle c ctrl (DcqcnHostSpec.tickBound now) else (ct, k)).1,
          ((p.at ct.currentRateBps).tick pacer).1,
          (p.at ct.currentRateBps).after stop now ((p.at ct.currentRateBps).tick pacer).1, arr⟩,
        ((p.at ct.currentRateBps).tick pacer).2,
        ⟨.tick, DcqcnHostSpec.tickBound now,
          (if !DcqcnHostSpec.pending ((p.at ct.currentRateBps).after stop now
              ((p.at ct.currentRateBps).tick pacer).1)
            then settle c ctrl (DcqcnHostSpec.tickBound now) else (ct, k)).2,
          !DcqcnHostSpec.pending ((p.at ct.currentRateBps).after stop now
            ((p.at ct.currentRateBps).tick pacer).1), ctrl,
          (if !DcqcnHostSpec.pending ((p.at ct.currentRateBps).after stop now
              ((p.at ct.currentRateBps).tick pacer).1)
            then settle c ctrl (DcqcnHostSpec.tickBound now) else (ct, k)).1⟩⟩ := by
  simp only [DcqcnHostSpec.tick, h]

/-- The specification's tick in named pieces: the rate source `R` at the advanced rate, its tick
`pr`, the next emission `nx` and the final controller and counts. -/
theorem tick_value (c : Config) (p : DcqcnHostSpec.Pacing) (ctrl : State)
    (pacer : SourceSpec.Rate.Sender) (nx0 : SourceSpec.Next) (arr now stop : ℕ) (ct : State) (k : Counts)
    (h : materialize c ctrl (DcqcnHostSpec.tickBound now) = (ct, k)) (R : SourceSpec.Rate)
    (hR : p.at ct.currentRateBps = R) (pr : SourceSpec.Rate.Sender × Bool) (hpr : R.tick pacer = pr)
    (nx : SourceSpec.Next) (hnx : R.after stop now pr.1 = nx) (cF : State) (kF : Counts)
    (hF : (cF, kF) = if !DcqcnHostSpec.pending nx then settle c ctrl (DcqcnHostSpec.tickBound now)
      else (ct, k)) :
    DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop =
      ⟨⟨cF, pr.1, nx, arr⟩, pr.2, ⟨.tick, DcqcnHostSpec.tickBound now, kF, !DcqcnHostSpec.pending nx,
        ctrl, cF⟩⟩ := by
  rw [spec_tick c p ctrl pacer nx0 arr now stop ct k h, hR, hpr, hnx, ← hF]

theorem tick_value_parts (c : Config) (p : DcqcnHostSpec.Pacing) (ctrl : State)
    (pacer : SourceSpec.Rate.Sender) (nx0 : SourceSpec.Next) (arr now stop : ℕ) (ct : State) (k : Counts)
    (h : materialize c ctrl (DcqcnHostSpec.tickBound now) = (ct, k)) (R : SourceSpec.Rate)
    (hR : p.at ct.currentRateBps = R) (pr : SourceSpec.Rate.Sender × Bool) (hpr : R.tick pacer = pr)
    (nx : SourceSpec.Next) (hnx : R.after stop now pr.1 = nx) (cF : State) (kF : Counts)
    (hF : (cF, kF) = if !DcqcnHostSpec.pending nx then settle c ctrl (DcqcnHostSpec.tickBound now)
      else (ct, k)) :
    (DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop).source = ⟨cF, pr.1, nx, arr⟩ ∧
    (DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop).source.pacer = pr.1 ∧
    (DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop).source.next = nx ∧
    (DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop).emitted = pr.2 ∧
    (DcqcnHostSpec.tick c p ⟨ctrl, pacer, nx0, arr⟩ now stop).record =
      ⟨.tick, DcqcnHostSpec.tickBound now, kF, !DcqcnHostSpec.pending nx, ctrl, cF⟩ := by
  rw [tick_value c p ctrl pacer nx0 arr now stop ct k h R hR pr hpr nx hnx cF kF hF]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tick's results against the specification's tick: the sender the generator represents,
the emission, the record, the rate mirror, the host count and the next tick's token. -/
def Refined (node : NodeId) (nc stop : U64) (full : Bool) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (d : DcqcnGenerator) (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (t : scalar.dcqcn.Tick) (g' : FlowGeneratorState)
    (seq' sourced' : U64) (rec' : Option dcqcn.DcqcnTransitionRecord) : Prop :=
  let spec := DcqcnHostSpec.tick (cfg d.controller.config) (pace d.rate)
    (source g d.controller d.rate) parent.key.time_ns.val stop.val
  ∃ d' : DcqcnGenerator, g'.kind = .Dcqcn d' ∧
    source g' d'.controller d'.rate = spec.source ∧ t.emitted = spec.emitted ∧
    (if full then ∃ x, rec' = some x ∧ record x = spec.record ∧ x.key = parent.key ∧
        x.node = node ∧ x.flow = packet.flow
      else rec' = rec) ∧
    d'.controller.config = d.controller.config ∧ d'.controller.alpha_q63.val ≤ alphaOne ∧
    d'.cnp_size_bytes = d.cnp_size_bytes ∧
    d'.rate = { d.rate with rate_numerator_bits_per_second := d'.controller.current_rate_bps, credit_quanta := d'.rate.credit_quanta } ∧
    g'.flow = g.flow ∧ g'.rng_state = g.rng_state ∧ g'.feedback = g.feedback ∧
    sourced'.val = sourced.val + (if t.emitted then 1 else 0) ∧
    if DcqcnHostSpec.pending spec.source.next then
      t.next = some (g'.next_emission.payload, g'.next_emission.departure_time_ns) ∧
        t.terminal = false ∧
        if t.emitted then
          g'.next_emission.payload.val = node.val + nc.val * seq.val ∧ seq'.val = seq.val + 1 ∧
            ∃ size : U64, size.val = min d.rate.packet_size_bytes.val
                (d.rate.total_bytes.val - spec.source.pacer.sent) ∧
              t.fresh = some ⟨g'.next_emission.payload, packet.flow, size, false, .Data⟩
        else g'.next_emission.payload = packet.id ∧ seq' = seq ∧ t.fresh = none
    else t.next = none ∧ t.fresh = none ∧ t.terminal = !t.emitted ∧ seq' = seq ∧
      g'.next_emission.payload = g.next_emission.payload

/-- The current deposit and, whenever a further tick is in range, its
prediction are both covered by the validator's full grid reservation. -/
theorem Admitted.tick_room {g : FlowGeneratorState} {d : DcqcnGenerator}
    {stop : U64} {parent : Event} (h : Admitted g d stop) (due : TickDue g d parent) :
    d.rate.credit_quanta.val +
      (if parent.key.time_ns.val + d.rate.pacing_interval_ns.val ≤ stop.val then 2 else 1) *
        (d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val) ≤ U128.max := by
  have hp := (pending_status g).mpr due.2.1
  have hr := h.room
  simp only [DcqcnHostSpec.Room, DcqcnHostSpec.future, hp, h.window hp, and_self,
    ↓reduceIte] at hr
  simp only [SourceProof.next, due.2.2.2] at hr
  rw [U128.max_eq]
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _) hr
  split
  · have one := (Nat.le_div_iff_mul_le h.interval).mpr
      (show 1 * d.rate.pacing_interval_ns.val ≤ stop.val - parent.key.time_ns.val by omega)
    omega
  · exact Nat.le_add_left 1 _

theorem tick_refines (node : NodeId) (nc stop : U64) (full : Bool) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (d : DcqcnGenerator) (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (due : TickDue g d parent) (h : Admitted g d stop) :
    ∃ res g' seq' sourced' rec',
      scalar.dcqcn.tick node nc stop full parent packet g seq sourced rec =
        ok (res, g', seq', sourced', rec') ∧
      match res with
      | .Ok (some t) => Refined node nc stop full parent packet g d seq sourced rec t g' seq' sourced' rec'
      | .Ok none => False
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node ∨
          ¬ SourceProof.Next packet d.rate g ∧ e = .InconsistentSourcePacket packet.flow packet.id := by
  have room := h.tick_room due
  obtain ⟨-, hv, hs, den, mirror, bytes, -, -, -, -⟩ := h
  obtain ⟨res, g', seq', sourced', rec', hrun, hres⟩ :=
    tick_composes node nc stop full parent packet g d seq sourced rec due hv hs
  refine ⟨res, g', seq', sourced', rec', hrun, ?_⟩
  rcases res with (_ | t) | e
  · exact hres
  · obtain ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', g1, g2, hcount, hsucc,
      cF, aF, hF, hcF, hαF, hg', hrec'⟩ := hres
    obtain ⟨-, -, -, ht⟩ := due
    -- The advanced rate is within the controller's range, so the room covers the ticks.
    have hv1 := (successors_valid (later parent.key.time_ns.val 1) hv hs).1
    rw [← he1] at hv1
    have hmax : c1.current_rate_bps.val ≤ d.controller.config.maximum_rate_bps.val := by
      have := valid_rate hv1; simpa [cfg, state] using this
    have htick : tick.val ≤ d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val := by
      rw [htv]; exact Nat.mul_le_mul_right _ hmax
    have room2 : ¬ stop.val < parent.key.time_ns.val + (paced d.rate c1.current_rate_bps).pacing_interval_ns.val →
        (paced d.rate c1.current_rate_bps).credit_quanta.val + 2 * tick.val ≤ U128.max := by
      intro hs2
      have hle : parent.key.time_ns.val + d.rate.pacing_interval_ns.val ≤ stop.val := by
        simp only [paced] at hs2; omega
      simp only [hle, ↓reduceIte] at room
      simp only [paced]; omega
    have hP := pacer_refines node nc stop parent packet g (paced d.rate c1.current_rate_bps) seq
      sourced (by simp [paced, den]) ht (by simpa [SourceProof.rspec, paced, SourceSpec.Rate.head, SourceProof.Next] using token)
      scale tick (by simpa [paced] using hsv) (by simpa [paced] using htv) room2 c' hroom t.emitted hem
      hc' g1 g2 seq' sourced' hcount t.next t.fresh t.terminal hsucc
    have hRat : (pace d.rate).at (state c1).currentRateBps =
        SourceProof.rspec (paced d.rate c1.current_rate_bps) := (rspec_paced d.rate den _).symm
    have hsrc0 : source g d.controller d.rate = ⟨state d.controller,
        SourceProof.sender g (paced d.rate c1.current_rate_bps), SourceProof.next g.next_emission,
        g.feedback.arrivals.val⟩ := by
      simp only [source]
      rw [sender_eq (g := g) (g' := g) (r := d.rate) (r' := paced d.rate c1.current_rate_bps)
        rfl rfl rfl rfl]
    unfold PacerRefines at hP
    obtain ⟨hemit, hsend, hnext, hsrc, hfl, hrng, hfb, hkind, hpend⟩ := hP
    have hpn := pending_iff ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).after stop.val parent.key.time_ns.val ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))).1)
    have hnone : t.next.isNone = !DcqcnHostSpec.pending ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).after stop.val parent.key.time_ns.val ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))).1) := by
      rw [hpn]
      split at hpend
      · rename_i hq; simp [hpend.1, hq]
      · rename_i hq; simp [hpend.1, hq]
    rw [← tickBound_eq] at hF he1
    have hck : (state cF, counts aF) = (if !DcqcnHostSpec.pending ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).after stop.val parent.key.time_ns.val ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))).1) then
        settle (cfg d.controller.config) (state d.controller) (DcqcnHostSpec.tickBound parent.key.time_ns.val)
        else (state c1, counts a1)) := by
      rw [hF, hnone, ← he1]
    obtain ⟨hvs, hvp, hvn, hve, hvr⟩ := tick_value_parts (cfg d.controller.config) (pace d.rate) (state d.controller)
      (SourceProof.sender g (paced d.rate c1.current_rate_bps)) (SourceProof.next g.next_emission)
      g.feedback.arrivals.val parent.key.time_ns.val stop.val (state c1) (counts a1) he1.symm _ hRat
      ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))) rfl ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).after stop.val parent.key.time_ns.val ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))).1) rfl (state cF) (counts aF) hck
    show Refined node nc stop full parent packet g d seq sourced rec t g' seq' sourced' rec'
    simp only [Refined]
    rw [hsrc0, hvp, hvn, hvs, hve, hvr]
    let rF : RateGenerator :=
      { d.rate with rate_numerator_bits_per_second := cF.current_rate_bps, credit_quanta := c' }
    let dF : DcqcnGenerator := { d with rate := rF, controller := cF }
    have hgF : g' = { g2 with kind := .Dcqcn dF } := hg'
    subst hgF
    refine ⟨dF, rfl, ?_, hemit, ?_, hcF, hαF, rfl, rfl, hfl, hrng, hfb, ?_, ?_⟩
    · have hsrcF : source { g2 with kind := .Dcqcn dF } cF rF = ⟨state cF,
          SourceProof.sender g2 { paced d.rate c1.current_rate_bps with credit_quanta := c' },
          SourceProof.next g2.next_emission, g.feedback.arrivals.val⟩ := by
        simp only [source]
        rw [sender_eq (g := g2) (g' := { g2 with kind := .Dcqcn dF })
          (r := { paced d.rate c1.current_rate_bps with credit_quanta := c' }) (r' := rF)
          rfl rfl rfl rfl, hfb]
      rw [hsrcF, hsend, hnext]
    · cases full
      · simpa using hrec'
      · refine ⟨_, by simpa using hrec', ?_, rfl, rfl, rfl⟩
        simp only [record, kindOf, sat_val, hnone, tickBound_eq]
        rfl
    · simpa [hemit] using hsrc
    · simp only [hpn, decide_eq_true_eq]
      by_cases hq : SourceProof.Pending ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).after stop.val parent.key.time_ns.val ((SourceProof.rspec (paced d.rate c1.current_rate_bps)).tick (SourceProof.sender g (paced d.rate c1.current_rate_bps))).1)
      · simp only [hq, ↓reduceIte] at hpend ⊢
        obtain ⟨hn, hterm, hrest⟩ := hpend
        refine ⟨hn, hterm, ?_⟩
        rw [← hemit] at hrest
        cases hE : t.emitted
        · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hrest ⊢; exact hrest
        · simp only [hE, ↓reduceIte] at hrest ⊢
          obtain ⟨hpay, hseq, size, hsize, hfr⟩ := hrest
          rw [head_paced] at hsize
          exact ⟨hpay, hseq, size, hsize, hfr⟩
      · simp only [hq, ↓reduceIte] at hpend ⊢
        obtain ⟨hn, hfr, hterm, hseq, hpay⟩ := hpend
        exact ⟨hn, hfr, by rw [hterm, hemit], hseq, hpay⟩
  · exact hres

end DcqcnProof
