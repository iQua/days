import Proof.Dcqcn.Guard

/-! Preservation through the actual sender steps. Count the credit already
held and the largest possible remaining deposits in the same units as
the independent bucket (bits). A CNP changes neither summand. A tick
uses at most one deposit and removes at least one from the grid. -/

namespace DcqcnProof

open LeanGuard.Days.Dcqcn DcqcnHostSpec SourceSpec

private def reserve (c : Config) (p : Pacing) (stop : ℕ) (n : Next) : ℚ :=
  ((future n p.interval stop * (c.maximumRateBps * p.interval) : ℕ) : ℚ) / 1000000000

private structure Stable (c : Config) (p : Pacing) (stop : ℕ) (s : Source) : Prop where
  valid : validState c s.controller
  bytes : s.pacer.sent ≤ p.total
  predicted : pending s.next → s.next.status = predict p s.controller.currentRateBps s.pacer
  window : InWindow s.next stop
  room : s.pacer.bucket + reserve c p stop s.next ≤ ((2 ^ 128 - 1 : ℕ) : ℚ) / 1000000000

private theorem stable_feedback {c : Config} {p : Pacing} {stop : ℕ} {s : Source}
    (hc : validConfig c) (h : Stable c p stop s) (now : ℕ) :
    Stable c p stop (feedback c p s now).1 := by
  cases hp : pending s.next with
  | false =>
    rw [spec_frozen c p s now hp]
    exact ⟨h.valid, h.bytes, h.predicted, h.window, h.room⟩
  | true =>
    have valid := (successors_valid now hc h.valid).2.1
    rcases eq : onFeedback c s.controller now with ⟨ct, k⟩
    rw [eq] at valid
    rw [spec_pending c p s now hp ct k eq]
    refine ⟨valid, h.bytes, fun _ => rfl, fun _ => h.window hp, ?_⟩
    have active : pending { s.next with status := predict p ct.currentRateBps s.pacer } = true := by
      simpa [pending] using predict_cases p ct.currentRateBps s.pacer
    simpa only [reserve, future, active, hp] using h.room

/-- The successor can remain pending only at the following grid point.
Finishing and stopping remove every further deposit. -/
theorem future_decreases {n n' : Next} {now stop i : ℕ} (hi : 0 < i)
    (hp : pending n) (hw : InWindow n stop) (due : n.time = now)
    (next : pending n' → n'.time = now + i) :
    future n' i stop + 1 ≤ future n i stop := by
  unfold future
  rw [ite_eq_left (show pending n ∧ n.time ≤ stop from ⟨hp, hw hp⟩), due]
  split
  · rename_i h
    have hn := next h.1
    have e : stop - now = stop - n'.time + i := by omega
    rw [e, Nat.add_div_right _ hi]
  · exact Nat.succ_le_succ (Nat.zero_le _)

private theorem after_pending (p : Pacing) (rate stop now : ℕ) (s : Rate.Sender) :
    let n := (p.at rate).after stop now s
    pending n → n.status = predict p rate s ∧ n.time = now + p.interval ∧ n.time ≤ stop := by
  simp only [Rate.after]
  split
  · simp [pending]
  split
  · simp [pending]
  · rename_i le
    exact fun _ => ⟨rfl, rfl, Nat.le_of_not_gt le⟩

private theorem pacer_bounds (r : Rate) (s : Rate.Sender) (bytes : s.sent ≤ r.total) :
    (r.tick s).1.sent ≤ r.total ∧ (r.tick s).1.bucket ≤ s.bucket + r.gain := by
  simp only [Rate.tick]
  split
  · refine ⟨?_, sub_le_self _ (by positivity)⟩
    simp only [Rate.head]
    omega
  · exact ⟨bytes, le_rfl⟩

private theorem reserve_spend {c : Config} {p : Pacing} {stop rate : ℕ} {n n' : Next}
    (upper : rate ≤ c.maximumRateBps)
    (grid : future n' p.interval stop + 1 ≤ future n p.interval stop) :
    (p.at rate).gain + reserve c p stop n' ≤ reserve c p stop n := by
  have steps := Nat.mul_le_mul_right (c.maximumRateBps * p.interval) grid
  rw [Nat.succ_mul, Nat.add_comm] at steps
  have spent := (Nat.add_le_add_right (Nat.mul_le_mul_right p.interval upper) _).trans steps
  simp only [Rate.gain, Pacing.at, reserve, ← Nat.cast_mul, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr spent) (by norm_num)

private theorem stable_tick {c : Config} {p : Pacing} {stop : ℕ} {s : Source}
    (hc : validConfig c) (hi : 0 < p.interval) (h : Stable c p stop s)
    (now : ℕ) (hp : pending s.next) (due : s.next.time = now) :
    Stable c p stop (tick c p s now stop).source := by
  obtain ⟨ctrl, pacer, nx, arr⟩ := s
  have valid := successors_valid (tickBound now) hc h.valid
  rcases eq : materialize c ctrl (tickBound now) with ⟨ct, k⟩
  rw [eq] at valid
  rw [spec_tick c p ctrl pacer nx arr now stop ct k eq]
  let r := p.at ct.currentRateBps
  let n := r.after stop now (r.tick pacer).1
  have active := after_pending p ct.currentRateBps stop now (r.tick pacer).1
  have grid : future n p.interval stop + 1 ≤ future nx p.interval stop :=
    future_decreases hi hp h.window due (fun x => (active x).2.1)
  have balance := reserve_spend (valid_rate valid.1) grid
  obtain ⟨bytes, cost⟩ := pacer_bounds r pacer h.bytes
  refine ⟨?_, bytes, ?_, fun x => (active x).2.2, ?_⟩
  · cases hnext : pending n
    · exact valid.2.2
    · exact valid.1
  · intro x
    simp only [x, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (active x).1
  · change (r.tick pacer).1.bucket + reserve c p stop n ≤ _
    exact (add_le_add_left cost _).trans
      (by rw [add_assoc]; exact (add_le_add_right balance _).trans h.room)

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image

private theorem room_iff (g : FlowGeneratorState) (d : DcqcnGenerator) (stop : U64)
    (den : d.rate.rate_denominator.val = 1) :
    Room (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val stop.val
        d.rate.credit_quanta.val d.controller.config.maximum_rate_bps.val ↔
      (SourceProof.sender g d.rate).bucket +
        reserve (cfg d.controller.config) (pace d.rate) stop.val (SourceProof.next g.next_emission) ≤
        ((2 ^ 128 - 1 : ℕ) : ℚ) / 1000000000 := by
  simp only [SourceProof.sender, SourceProof.quanta, den, Nat.cast_one, one_mul, reserve, ← add_div,
    div_le_div_iff_of_pos_right (show (0 : ℚ) < 1000000000 by norm_num), ← Nat.cast_add, Nat.cast_le]
  rfl

private theorem project {g : FlowGeneratorState} {d : DcqcnGenerator} {stop : U64}
    (h : Admitted g d stop) :
    Stable (cfg d.controller.config) (pace d.rate) stop.val (source g d.controller d.rate) :=
  ⟨h.valid, h.bytes, h.predicted, h.window, (room_iff g d stop h.den).mp h.room⟩

private theorem lift_stable {g g' : FlowGeneratorState} {d d' : DcqcnGenerator} {stop : U64}
    (h : Admitted g d stop) (kind : g'.kind = .Dcqcn d') (conf : d'.controller.config = d.controller.config)
    (q : U128) (frame : d'.rate = { d.rate with
        rate_numerator_bits_per_second := d'.controller.current_rate_bps, credit_quanta := q })
    (stable : Stable (cfg d.controller.config) (pace d.rate) stop.val (source g' d'.controller d'.rate)) :
    Admitted g' d' stop := by
  have den : d'.rate.rate_denominator.val = 1 := by rw [frame]; exact h.den
  have same : pace d'.rate = pace d.rate := by rw [frame]; rfl
  rw [← conf, ← same] at stable
  exact ⟨kind, conf.symm ▸ h.config, stable.valid, den, by rw [frame], stable.bytes,
    stable.predicted, by rw [frame]; exact h.interval, stable.window,
    (room_iff _ _ _ den).mpr stable.room⟩

theorem feedback_preserves (parent : Event) (node : NodeId) (flow : FlowId)
    {g g' : FlowGeneratorState} {d : DcqcnGenerator} {stop : U64}
    (h : Admitted g d stop) (out : Option dcqcn.DcqcnTransitionRecord)
    (run : scalar.dcqcn.feedback parent node flow g = ok (.Ok out, g')) :
    ∃ d', Admitted g' d' stop := by
  obtain ⟨res, post, e, result⟩ := feedback_refines parent node flow g d h
  rw [run] at e
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨d', hk, hs, -, -, hc, -, hr, -⟩ := result
  refine ⟨d', lift_stable h hk hc d.rate.credit_quanta hr ?_⟩
  rw [hs]
  exact stable_feedback h.config (project h) _

theorem tick_preserves (node : NodeId) (nc stop : U64) (full : Bool) (parent : Event)
    (packet : PacketDescriptor) {g g' : FlowGeneratorState} {d : DcqcnGenerator} (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (due : TickDue g d parent) (h : Admitted g d stop)
    (token : packet.size_bytes.val =
      min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g.bytes_emitted.val))
    (t : scalar.dcqcn.Tick) (seq' sourced' : U64) (rec' : Option dcqcn.DcqcnTransitionRecord)
    (run : scalar.dcqcn.tick node nc stop full parent packet g seq sourced rec =
        ok (.Ok (some t), g', seq', sourced', rec')) :
    ∃ d', Admitted g' d' stop := by
  obtain ⟨res, post, s, n, r, e, result⟩ :=
    tick_refines node nc stop full parent packet g d seq sourced rec due h token
  rw [run] at e
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨d', hk, hs, -, -, hc, -, -, hr, -⟩ := result
  refine ⟨d', lift_stable h hk hc d'.rate.credit_quanta hr ?_⟩
  rw [hs]
  apply stable_tick h.config h.interval (project h) _ ((pending_status g).mpr due.2.1)
  exact congrArg UScalar.val due.2.2.2

end DcqcnProof
