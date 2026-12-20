import Proof.Dcqcn.Defs

/-! A CNP at an unreliable DCQCN flow's source (`scalar::dcqcn::feedback`):
the step of `DcqcnHostSpec.feedback`, with the pending tick's prediction and the feedback record. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Dcqcn

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- The shipped status of a pending tick at a rate within the room. -/
theorem status_predict (g : FlowGeneratorState) (r : RateGenerator) (den : r.rate_denominator.val = 1)
    (rate : U64) (fits : r.credit_quanta.val + rate.val * r.pacing_interval_ns.val ≤ U128.max)
    (size : U64) (hsize : size.val = min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)) :
    scalar.dcqcn_tick_status { r with rate_numerator_bits_per_second := rate } size =
      ok (if DcqcnHostSpec.predict (pace r) rate.val (SourceProof.sender g r) = .scheduled
        then .Scheduled else .Blocked) := by
  rw [tick_status_eq, predict_eq r den]
  simp only [fits, true_and, hsize]
  split <;> simp_all

theorem status_of (x : GeneratorStatus) (h : SourceProof.status x = .scheduled ∨ SourceProof.status x = .blocked) :
    (if SourceProof.status x = .scheduled then GeneratorStatus.Scheduled else .Blocked) = x := by
  cases x <;> simp_all [SourceProof.status]

theorem spec_pending (c : Config) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source) (now : ℕ)
    (hp : DcqcnHostSpec.pending s.next = true) (ct : State) (k : Counts)
    (h : onFeedback c s.controller now = (ct, k)) :
    DcqcnHostSpec.feedback c p s now =
      ({ s with arrivals := s.arrivals + 1, controller := ct, next := { s.next with status := DcqcnHostSpec.predict p ct.currentRateBps s.pacer } },
        some ⟨.feedback, now, k, false, s.controller, ct⟩) := by
  simp [DcqcnHostSpec.feedback, hp, h]

theorem spec_frozen (c : Config) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source) (now : ℕ)
    (hp : DcqcnHostSpec.pending s.next = false) :
    DcqcnHostSpec.feedback c p s now = ({ s with arrivals := s.arrivals + 1 }, none) := by
  simp [DcqcnHostSpec.feedback, hp]

theorem status_predict_of (p : DcqcnHostSpec.Pacing) (rate : ℕ) (s : SourceSpec.Rate.Sender) :
    SourceProof.status (if DcqcnHostSpec.predict p rate s = .scheduled then GeneratorStatus.Scheduled
      else .Blocked) = DcqcnHostSpec.predict p rate s := by
  unfold DcqcnHostSpec.predict; split <;> simp [SourceProof.status]

/-- The generator after a live CNP. -/
def fbGen (g : FlowGeneratorState) (d : DcqcnGenerator) (t : dcqcn.DcqcnController) (v : U64)
    (st : GeneratorStatus) (r : RateGenerator) : FlowGeneratorState :=
  { g with next_emission := { g.next_emission with status := st }, feedback := { g.feedback with arrivals := v }, kind := .Dcqcn { d with controller := t, rate := r } }

theorem fbGen_frame (g : FlowGeneratorState) (d : DcqcnGenerator) (t : dcqcn.DcqcnController)
    (v : U64) (st : GeneratorStatus) (r : RateGenerator) :
    (fbGen g d t v st r).flow = g.flow ∧ (fbGen g d t v st r).packets_emitted = g.packets_emitted ∧
    (fbGen g d t v st r).bytes_emitted = g.bytes_emitted ∧
    (fbGen g d t v st r).rng_state = g.rng_state ∧
    (fbGen g d t v st r).next_emission.payload = g.next_emission.payload ∧
    (fbGen g d t v st r).next_emission.departure_time_ns = g.next_emission.departure_time_ns ∧
    (fbGen g d t v st r).kind = .Dcqcn { d with controller := t, rate := r } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The specification's source after a live CNP, in explicit fields. -/
theorem spec_src_eq (p : DcqcnHostSpec.Pacing) (g : FlowGeneratorState) (c : dcqcn.DcqcnController)
    (r : RateGenerator) (ct : State) :
    ({ source g c r with arrivals := (source g c r).arrivals + 1, controller := ct, next := { (source g c r).next with status := DcqcnHostSpec.predict p ct.currentRateBps (source g c r).pacer } } : DcqcnHostSpec.Source) =
      ⟨ct, SourceProof.sender g r, ⟨DcqcnHostSpec.predict p ct.currentRateBps (SourceProof.sender g r),
        g.next_emission.departure_time_ns.val⟩, g.feedback.arrivals.val + 1⟩ := rfl

/-- The source a generator represents after a live CNP that changed the rate. -/
theorem src_changed (g : FlowGeneratorState) (d : DcqcnGenerator) (t : dcqcn.DcqcnController) (v : U64)
    (P : SourceSpec.Status) (r : RateGenerator) (hPv : P = .scheduled ∨ P = .blocked)
    (hv1 : v.val = g.feedback.arrivals.val + 1) (hr1 : r.credit_quanta = d.rate.credit_quanta)
    (hr2 : r.rate_denominator = d.rate.rate_denominator) :
    source (fbGen g d t v (if P = .scheduled then .Scheduled else .Blocked) r)
      ({ d with controller := t, rate := r } : DcqcnGenerator).controller
      ({ d with controller := t, rate := r } : DcqcnGenerator).rate =
      ⟨state t, SourceProof.sender g d.rate, ⟨P, g.next_emission.departure_time_ns.val⟩,
        g.feedback.arrivals.val + 1⟩ := by
  unfold source
  rw [sender_eq (g := g) (g' := fbGen g d t v (if P = .scheduled then .Scheduled else .Blocked) r)
    (r := d.rate) (r' := r) rfl rfl hr1 hr2]
  simp only [fbGen, SourceProof.next, hv1]
  rcases hPv with rfl | rfl <;> rfl

theorem predict_cases (p : DcqcnHostSpec.Pacing) (rate : ℕ) (s : SourceSpec.Rate.Sender) :
    DcqcnHostSpec.predict p rate s = .scheduled ∨ DcqcnHostSpec.predict p rate s = .blocked := by
  unfold DcqcnHostSpec.predict; split <;> simp

/-- The feedback step's results against `DcqcnHostSpec.feedback`. -/
def FeedbackRefines (parent : Event) (node : NodeId) (flow : FlowId) (g : FlowGeneratorState)
    (d : DcqcnGenerator) (res : core.result.Result (Option dcqcn.DcqcnTransitionRecord) ExecutionError)
    (g' : FlowGeneratorState) : Prop :=
  match res with
  | .Ok out =>
    let spec := DcqcnHostSpec.feedback (cfg d.controller.config) (pace d.rate)
      (source g d.controller d.rate) parent.key.time_ns.val
    ∃ d' : DcqcnGenerator, g'.kind = .Dcqcn d' ∧
      source g' d'.controller d'.rate = spec.1 ∧ out.map record = spec.2 ∧
      (∀ x, out = some x → x.key = parent.key ∧ x.node = node ∧ x.flow = flow) ∧
      d'.controller.config = d.controller.config ∧ d'.cnp_size_bytes = d.cnp_size_bytes ∧
      d'.rate = { d.rate with rate_numerator_bits_per_second := d'.controller.current_rate_bps } ∧
      g'.flow = g.flow ∧ g'.packets_emitted = g.packets_emitted ∧
      g'.bytes_emitted = g.bytes_emitted ∧ g'.rng_state = g.rng_state ∧
      g'.next_emission.payload = g.next_emission.payload ∧
      g'.next_emission.departure_time_ns = g.next_emission.departure_time_ns
  | .Err e => e = .CounterOverflow node

theorem feedback_scheduled (parent : Event) (node : NodeId) (flow : FlowId)
    (g : FlowGeneratorState) (d : DcqcnGenerator) (h : Admitted g d)
    (hstatus : g.next_emission.status = .Scheduled) :
    ∃ res g', scalar.dcqcn.feedback parent node flow g = ok (res, g') ∧
      FeedbackRefines parent node flow g d res g' := by
  unfold FeedbackRefines
  obtain ⟨kind, hv, hs, den, mirror, bytes, predicted, room⟩ := h
  have ha := valid_alpha hs
  have h1 := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
  rw [show (1#u64).val = 1 from rfl] at h1
  cases e1 : U64.checked_add g.feedback.arrivals 1#u64 <;> rw [e1] at h1
  · refine ⟨.Err (.CounterOverflow node), g, ?_, rfl⟩
    unfold scalar.dcqcn.feedback
    simp [e1]
  rename_i v
  obtain ⟨_, hv1, _⟩ := h1
  obtain ⟨a, t, hof, htc, htα, hspec⟩ := on_feedback_refines d.controller parent.key.time_ns hv ha
  have htv : validState (cfg d.controller.config) (state t) = true := by
    have := (successors_valid parent.key.time_ns.val hv hs).2.1
    rwa [← hspec] at this
  have hmax := valid_rate htv
  simp only [cfg] at hmax
  have fits : d.rate.credit_quanta.val + t.current_rate_bps.val * d.rate.pacing_interval_ns.val ≤
      U128.max :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmax) _).trans room
  obtain ⟨rem, hrem, hremv, -⟩ := Protocols.success
    (U64.sub_spec (x := d.rate.total_bytes) (y := g.bytes_emitted) bytes)
  have hmin := core.cmp.impls.OrdU64.min_val d.rate.packet_size_bytes rem
  have hst := status_predict g d.rate den t.current_rate_bps fits
    (core.cmp.impls.OrdU64.min d.rate.packet_size_bytes rem) (by rw [hmin, hremv])
  have hpend : ∀ x : GeneratorStatus, (x = .Scheduled ∨ x = .Blocked) ↔
      DcqcnHostSpec.pending (SourceProof.next ⟨x, g.next_emission.departure_time_ns,
        g.next_emission.payload⟩) = true := by
    intro x; cases x <;> simp [DcqcnHostSpec.pending, SourceProof.next, SourceProof.status]
  all_goals
    have hp : DcqcnHostSpec.pending (source g d.controller d.rate).next = true := by
      simp [source, DcqcnHostSpec.pending, SourceProof.next, hstatus, SourceProof.status]
    have hpred := predicted (by simpa [source] using hp)
    rw [hstatus] at hpred
    have hsp := spec_pending (cfg d.controller.config) (pace d.rate) (source g d.controller d.rate)
      parent.key.time_ns.val hp (state t) (counts a) hspec.symm
    have hrec : scalar.dcqcn_record parent.key node flow .Feedback parent.key.time_ns a false
        d.controller t = ok ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
          d.controller, t⟩ := rfl
    have hsender : ∀ (g' : FlowGeneratorState) (r' : RateGenerator),
        g'.bytes_emitted = g.bytes_emitted → g'.packets_emitted = g.packets_emitted →
        r'.credit_quanta = d.rate.credit_quanta → r'.rate_denominator = d.rate.rate_denominator →
        SourceProof.sender g' r' = SourceProof.sender g d.rate := by
      intro g' r' h1 h2 h3 h4; simp [SourceProof.sender, SourceProof.quanta, h1, h2, h3, h4]
    by_cases hrate : t.current_rate_bps = d.controller.current_rate_bps
    · let g' : FlowGeneratorState :=
        { g with feedback := { g.feedback with arrivals := v }, kind := .Dcqcn { d with controller := t } }
      refine ⟨.Ok (some ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
        d.controller, t⟩), g', ?_, ?_⟩
      · unfold scalar.dcqcn.feedback
        simp only [lift, e1, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, kind, hstatus, SourceProof.ne_status,
          SourceProof.status, ne_eq, not_true_eq_false, decide_false, decide_true, reduceCtorEq,
          not_false_eq_true, Bool.false_eq_true, ↓reduceIte, hof, uncurry, hrate, bne_self_eq_false,
          hrec]
        rw [← hstatus]
      refine ⟨{ d with controller := t }, rfl, ?_, ?_, ?_, htc, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hsp]
        simp only [source, hsender g' d.rate rfl rfl rfl rfl, SourceProof.next, hv1, g']
        have : (state t).currentRateBps = d.controller.current_rate_bps.val := by
          simp [state, hrate]
        rw [this, ← hpred, hstatus]
      · rw [hsp]; rfl
      · intro x hx; cases hx; exact ⟨rfl, rfl, rfl⟩
      · rw [hrate, ← mirror]
    · have hPv := predict_cases (pace d.rate) t.current_rate_bps.val (SourceProof.sender g d.rate)
      generalize hP : DcqcnHostSpec.predict (pace d.rate) t.current_rate_bps.val
        (SourceProof.sender g d.rate) = P at hst hPv
      have hpst : SourceProof.status (if P = .scheduled then GeneratorStatus.Scheduled else .Blocked) = P := by
        rcases hPv with h | h <;> rw [h] <;> rfl
      refine ⟨.Ok (some ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
        d.controller, t⟩), fbGen g d t v (if P = .scheduled then .Scheduled else .Blocked)
          { d.rate with rate_numerator_bits_per_second := t.current_rate_bps }, ?_, ?_⟩
      · unfold scalar.dcqcn.feedback
        simp only [lift, e1, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, kind, hstatus, SourceProof.ne_status,
          SourceProof.status, ne_eq, not_true_eq_false, decide_false, decide_true, reduceCtorEq,
          not_false_eq_true, Bool.false_eq_true, ↓reduceIte, hof, uncurry, hrec, hrem, hst,
          bne_iff_ne, hrate, not_false_eq_true]
        rfl
      have hrt : (state t).currentRateBps = t.current_rate_bps.val := rfl
      rw [hsp]
      have hfr := fbGen_frame g d t v (if P = .scheduled then .Scheduled else .Blocked)
        { d.rate with rate_numerator_bits_per_second := t.current_rate_bps }
      refine ⟨{ d with controller := t, rate := { d.rate with rate_numerator_bits_per_second := t.current_rate_bps } },
        hfr.2.2.2.2.2.2, ?_, ?_, ?_, htc, rfl, rfl, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1⟩
      · rw [src_changed g d t v P { d.rate with rate_numerator_bits_per_second := t.current_rate_bps } hPv hv1 rfl rfl, spec_src_eq, hrt, hP]
      · simp only [source]; rfl
      · intro x hx; cases hx; exact ⟨rfl, rfl, rfl⟩


theorem feedback_blocked (parent : Event) (node : NodeId) (flow : FlowId)
    (g : FlowGeneratorState) (d : DcqcnGenerator) (h : Admitted g d)
    (hstatus : g.next_emission.status = .Blocked) :
    ∃ res g', scalar.dcqcn.feedback parent node flow g = ok (res, g') ∧
      FeedbackRefines parent node flow g d res g' := by
  unfold FeedbackRefines
  obtain ⟨kind, hv, hs, den, mirror, bytes, predicted, room⟩ := h
  have ha := valid_alpha hs
  have h1 := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
  rw [show (1#u64).val = 1 from rfl] at h1
  cases e1 : U64.checked_add g.feedback.arrivals 1#u64 <;> rw [e1] at h1
  · refine ⟨.Err (.CounterOverflow node), g, ?_, rfl⟩
    unfold scalar.dcqcn.feedback
    simp [e1]
  rename_i v
  obtain ⟨_, hv1, _⟩ := h1
  obtain ⟨a, t, hof, htc, htα, hspec⟩ := on_feedback_refines d.controller parent.key.time_ns hv ha
  have htv : validState (cfg d.controller.config) (state t) = true := by
    have := (successors_valid parent.key.time_ns.val hv hs).2.1
    rwa [← hspec] at this
  have hmax := valid_rate htv
  simp only [cfg] at hmax
  have fits : d.rate.credit_quanta.val + t.current_rate_bps.val * d.rate.pacing_interval_ns.val ≤
      U128.max :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmax) _).trans room
  obtain ⟨rem, hrem, hremv, -⟩ := Protocols.success
    (U64.sub_spec (x := d.rate.total_bytes) (y := g.bytes_emitted) bytes)
  have hmin := core.cmp.impls.OrdU64.min_val d.rate.packet_size_bytes rem
  have hst := status_predict g d.rate den t.current_rate_bps fits
    (core.cmp.impls.OrdU64.min d.rate.packet_size_bytes rem) (by rw [hmin, hremv])
  have hpend : ∀ x : GeneratorStatus, (x = .Scheduled ∨ x = .Blocked) ↔
      DcqcnHostSpec.pending (SourceProof.next ⟨x, g.next_emission.departure_time_ns,
        g.next_emission.payload⟩) = true := by
    intro x; cases x <;> simp [DcqcnHostSpec.pending, SourceProof.next, SourceProof.status]
  all_goals
    have hp : DcqcnHostSpec.pending (source g d.controller d.rate).next = true := by
      simp [source, DcqcnHostSpec.pending, SourceProof.next, hstatus, SourceProof.status]
    have hpred := predicted (by simpa [source] using hp)
    rw [hstatus] at hpred
    have hsp := spec_pending (cfg d.controller.config) (pace d.rate) (source g d.controller d.rate)
      parent.key.time_ns.val hp (state t) (counts a) hspec.symm
    have hrec : scalar.dcqcn_record parent.key node flow .Feedback parent.key.time_ns a false
        d.controller t = ok ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
          d.controller, t⟩ := rfl
    have hsender : ∀ (g' : FlowGeneratorState) (r' : RateGenerator),
        g'.bytes_emitted = g.bytes_emitted → g'.packets_emitted = g.packets_emitted →
        r'.credit_quanta = d.rate.credit_quanta → r'.rate_denominator = d.rate.rate_denominator →
        SourceProof.sender g' r' = SourceProof.sender g d.rate := by
      intro g' r' h1 h2 h3 h4; simp [SourceProof.sender, SourceProof.quanta, h1, h2, h3, h4]
    by_cases hrate : t.current_rate_bps = d.controller.current_rate_bps
    · let g' : FlowGeneratorState :=
        { g with feedback := { g.feedback with arrivals := v }, kind := .Dcqcn { d with controller := t } }
      refine ⟨.Ok (some ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
        d.controller, t⟩), g', ?_, ?_⟩
      · unfold scalar.dcqcn.feedback
        simp only [lift, e1, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, kind, hstatus, SourceProof.ne_status,
          SourceProof.status, ne_eq, not_true_eq_false, decide_false, decide_true, reduceCtorEq,
          not_false_eq_true, Bool.false_eq_true, ↓reduceIte, hof, uncurry, hrate, bne_self_eq_false,
          hrec]
        rw [← hstatus]
      refine ⟨{ d with controller := t }, rfl, ?_, ?_, ?_, htc, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hsp]
        simp only [source, hsender g' d.rate rfl rfl rfl rfl, SourceProof.next, hv1, g']
        have : (state t).currentRateBps = d.controller.current_rate_bps.val := by
          simp [state, hrate]
        rw [this, ← hpred, hstatus]
      · rw [hsp]; rfl
      · intro x hx; cases hx; exact ⟨rfl, rfl, rfl⟩
      · rw [hrate, ← mirror]
    · have hPv := predict_cases (pace d.rate) t.current_rate_bps.val (SourceProof.sender g d.rate)
      generalize hP : DcqcnHostSpec.predict (pace d.rate) t.current_rate_bps.val
        (SourceProof.sender g d.rate) = P at hst hPv
      have hpst : SourceProof.status (if P = .scheduled then GeneratorStatus.Scheduled else .Blocked) = P := by
        rcases hPv with h | h <;> rw [h] <;> rfl
      refine ⟨.Ok (some ⟨parent.key, node, flow, .Feedback, parent.key.time_ns, a, false,
        d.controller, t⟩), fbGen g d t v (if P = .scheduled then .Scheduled else .Blocked)
          { d.rate with rate_numerator_bits_per_second := t.current_rate_bps }, ?_, ?_⟩
      · unfold scalar.dcqcn.feedback
        simp only [lift, e1, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, kind, hstatus, SourceProof.ne_status,
          SourceProof.status, ne_eq, not_true_eq_false, decide_false, decide_true, reduceCtorEq,
          not_false_eq_true, Bool.false_eq_true, ↓reduceIte, hof, uncurry, hrec, hrem, hst,
          bne_iff_ne, hrate, not_false_eq_true]
        rfl
      have hrt : (state t).currentRateBps = t.current_rate_bps.val := rfl
      rw [hsp]
      have hfr := fbGen_frame g d t v (if P = .scheduled then .Scheduled else .Blocked)
        { d.rate with rate_numerator_bits_per_second := t.current_rate_bps }
      refine ⟨{ d with controller := t, rate := { d.rate with rate_numerator_bits_per_second := t.current_rate_bps } },
        hfr.2.2.2.2.2.2, ?_, ?_, ?_, htc, rfl, rfl, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1⟩
      · rw [src_changed g d t v P { d.rate with rate_numerator_bits_per_second := t.current_rate_bps } hPv hv1 rfl rfl, spec_src_eq, hrt, hP]
      · simp only [source]; rfl
      · intro x hx; cases hx; exact ⟨rfl, rfl, rfl⟩


theorem feedback_frozen (parent : Event) (node : NodeId) (flow : FlowId)
    (g : FlowGeneratorState) (d : DcqcnGenerator) (h : Admitted g d)
    (hstatus : g.next_emission.status = .Finished ∨ g.next_emission.status = .Stopped) :
    ∃ res g', scalar.dcqcn.feedback parent node flow g = ok (res, g') ∧
      FeedbackRefines parent node flow g d res g' := by
  unfold FeedbackRefines
  obtain ⟨kind, hv, hs, den, mirror, bytes, predicted, room⟩ := h
  have ha := valid_alpha hs
  have h1 := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
  rw [show (1#u64).val = 1 from rfl] at h1
  cases e1 : U64.checked_add g.feedback.arrivals 1#u64 <;> rw [e1] at h1
  · refine ⟨.Err (.CounterOverflow node), g, ?_, rfl⟩
    unfold scalar.dcqcn.feedback
    simp [e1]
  rename_i v
  obtain ⟨_, hv1, _⟩ := h1
  obtain ⟨a, t, hof, htc, htα, hspec⟩ := on_feedback_refines d.controller parent.key.time_ns hv ha
  have htv : validState (cfg d.controller.config) (state t) = true := by
    have := (successors_valid parent.key.time_ns.val hv hs).2.1
    rwa [← hspec] at this
  have hmax := valid_rate htv
  simp only [cfg] at hmax
  have fits : d.rate.credit_quanta.val + t.current_rate_bps.val * d.rate.pacing_interval_ns.val ≤
      U128.max :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmax) _).trans room
  obtain ⟨rem, hrem, hremv, -⟩ := Protocols.success
    (U64.sub_spec (x := d.rate.total_bytes) (y := g.bytes_emitted) bytes)
  have hmin := core.cmp.impls.OrdU64.min_val d.rate.packet_size_bytes rem
  have hst := status_predict g d.rate den t.current_rate_bps fits
    (core.cmp.impls.OrdU64.min d.rate.packet_size_bytes rem) (by rw [hmin, hremv])
  have hpend : ∀ x : GeneratorStatus, (x = .Scheduled ∨ x = .Blocked) ↔
      DcqcnHostSpec.pending (SourceProof.next ⟨x, g.next_emission.departure_time_ns,
        g.next_emission.payload⟩) = true := by
    intro x; cases x <;> simp [DcqcnHostSpec.pending, SourceProof.next, SourceProof.status]
  rcases hstatus with hstatus | hstatus
  all_goals
      refine ⟨.Ok none, { g with feedback := { g.feedback with arrivals := v } }, ?_, ?_⟩
      · unfold scalar.dcqcn.feedback
        simp only [lift, e1, bind_ok, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, kind, hstatus, SourceProof.ne_status,
          SourceProof.status, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
      refine ⟨d, kind, ?_, ?_, by simp, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [source, DcqcnHostSpec.feedback, DcqcnHostSpec.pending, SourceProof.next, hstatus,
          SourceProof.status, SourceProof.sender, hv1]
      · simp [DcqcnHostSpec.feedback, DcqcnHostSpec.pending, source, SourceProof.next, hstatus,
          SourceProof.status]
      · rw [← mirror]

theorem feedback_refines (parent : Event) (node : NodeId) (flow : FlowId)
    (g : FlowGeneratorState) (d : DcqcnGenerator) (h : Admitted g d) :
    ∃ res g', scalar.dcqcn.feedback parent node flow g = ok (res, g') ∧
      FeedbackRefines parent node flow g d res g' := by
  cases hs0 : g.next_emission.status
  · exact feedback_scheduled parent node flow g d h hs0
  · exact feedback_blocked parent node flow g d h hs0
  · exact feedback_frozen parent node flow g d h (Or.inl hs0)
  · exact feedback_frozen parent node flow g d h (Or.inr hs0)

end DcqcnProof
