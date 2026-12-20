import Proof.Dcqcn.Transport

/-! Compose the two independent witness checks at the same dispatch.
The controller log does not say which tick should freeze. The transport
checker uses the logged rate even for that tick. Settling may change
the alpha estimate but cannot change the rate just materialized. -/

namespace DcqcnProof.Wire

open LeanGuard.Days LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog
open LeanGuard.Days.Transport LeanGuard.Shared.Witness

private theorem settle_rate (c : Config) (s : State) (b : Nat)
    (valid : validState c s) (bound : b ≤ maxU64) :
    (settle c s b).1.currentRateBps = (materialize c s b).1.currentRateBps := by
  cases armed : s.armed with
  | false =>
    have fresh : s = pristine c := by
      simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, armed,
        Bool.false_eq_true, false_or] at valid
      exact valid.2
    have skip : materialize c s b = (s, {}) := by
      apply materialize_skip
      rw [fresh]; simp [increaseDue, decreaseDue, pristine, maxU64] at bound ⊢; omega
    simp [settle, armed, skip]
  | true =>
    simp only [settle, armed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize materialize c s b = m
    cases m
    split
    · rfl
    · unfold alphaThrough
      split <;> rfl

private theorem tick_rate (w : Row) (ok : checkRow w = .ok ()) (tick : w.kind = .tick)
    (below : w.key.timeNs < maxU64) :
    w.after.currentRateBps =
      (materialize w.config w.before (DcqcnHostSpec.tickBound w.key.timeNs)).1.currentRateBps := by
  obtain ⟨-, valid, -, result⟩ := Trace.row_iff w |>.mp ⟨ok, by simp [tick]⟩
  rw [tick] at result
  obtain ⟨-, -, step⟩ := result
  have b : DcqcnHostSpec.tickBound w.key.timeNs = w.key.timeNs + 1 := by
    unfold DcqcnHostSpec.tickBound later; omega
  rw [b]
  have rate := congrArg (fun x : State × Counts => x.1.currentRateBps) step
  cases frozen : w.frozen
  · simpa only [frozen, Bool.false_eq_true, ↓reduceIte] using rate
  · simp only [frozen, ↓reduceIte] at rate
    exact rate.trans (settle_rate _ _ _ valid below)

/-- All transport fields represented by a DCQCN host state. -/
structure Agrees (s : Sender) (host : DcqcnHostSpec.Source) : Prop where
  credit : host.pacer = bucket s
  time : host.next.time = s.nextTime
  status : statusName host.next.status = s.status
  rate : host.controller.currentRateBps = s.rate
  arrivals : host.arrivals = s.arrivals

theorem Agrees.armed {s : Sender} {host : DcqcnHostSpec.Source} (a : Agrees s host) :
    DcqcnWitness.armed s = DcqcnHostSpec.pending host.next := by
  unfold DcqcnWitness.armed DcqcnHostSpec.pending
  rw [← a.status]
  cases host.next.status <;> rfl

/-- On the actual tick branch of replay the two checks recover the
whole host record. No external premise about the freeze bit is needed.
The enqueued payload, pacing bucket and successor match the same step. -/
theorem checked_tick (t : Trace) (src : Source) (s next : Sender) (step : Step)
    (w : Row) (host : DcqcnHostSpec.Source)
    (den : src.denominator = 1) (positive : 0 < min src.size (src.total - s.bytes))
    (before : host.controller = w.before) (credit : host.pacer = bucket s)
    (dispatch : step.row.event.key.time = w.key.timeNs) (below : w.key.timeNs < maxU64)
    (ok : checkRow w = .ok ())
    (accepted : DcqcnWitness.tick t src {s with rate := w.after.currentRateBps} step w = .ok next) :
    let x := DcqcnHostSpec.tick w.config (pacing src) host w.key.timeNs t.run.stop
    guardRow w.key w.nodeId w.flowId w.config x.record w.srcLine = w ∧
      bucket next = x.source.pacer ∧ step.row.enqueued = (if x.emitted then [s.nextPayload] else []) ∧
      next.nextTime = x.source.next.time ∧ next.status = statusName x.source.next.status := by
  have tick := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    ((reference_tick _ _ _ _ _ _).mp accepted).2.1).1
  have rate := tick_rate w ok tick below
  have facts := tick_witness t src {s with rate := w.after.currentRateBps} step w next den positive accepted
  have output :
      let x := DcqcnHostSpec.tick w.config (pacing src) host w.key.timeNs t.run.stop
      bucket next = x.source.pacer ∧ step.row.enqueued = (if x.emitted then [s.nextPayload] else []) ∧
        next.nextTime = x.source.next.time ∧ next.status = statusName x.source.next.status ∧
        w.frozen = !DcqcnHostSpec.pending x.source.next := by
    obtain ⟨ctrl, pacer, nx, arr⟩ := host
    dsimp only at before credit
    subst ctrl pacer
    rcases materialized : materialize w.config w.before (DcqcnHostSpec.tickBound w.key.timeNs)
      with ⟨ct, k⟩
    rw [materialized] at rate
    dsimp only at facts ⊢
    rw [spec_tick _ _ _ _ _ _ _ _ _ _ materialized]
    rw [rate, dispatch] at facts
    exact facts
  obtain ⟨balance, sent, time, status, freeze⟩ := output
  exact ⟨Trace.tick_converse w _ host _ ok tick before below freeze, balance, sent, time, status⟩

private theorem set_status (s : Sender) (host : DcqcnHostSpec.Source)
    (ct : State) (label : String) (status : SourceSpec.Status)
    (bucketEq : host.pacer = bucket s) (time : host.next.time = s.nextTime)
    (rate : ct.currentRateBps = s.rate) (arrivals : host.arrivals + 1 = s.arrivals)
    (st : label = statusName status) :
    Agrees { s with status := label }
      { host with arrivals := host.arrivals + 1, controller := ct, next :=
          { host.next with status } } := by
  exact ⟨bucketEq, time, st.symm, rate, arrivals⟩

private theorem predict_after (src : Source) (s : Sender) (host : DcqcnHostSpec.Source)
    (ct : State) (den : src.denominator = 1)
    (balance : host.pacer = bucket s) (time : host.next.time = s.nextTime)
    (rate : ct.currentRateBps = s.rate) (arrivals : host.arrivals + 1 = s.arrivals) :
    Agrees {s with status := DcqcnWitness.prediction (DcqcnWitness.pacer src s)}
      { host with arrivals := host.arrivals + 1, controller := ct, next :=
          { host.next with status := DcqcnHostSpec.predict (pacing src) ct.currentRateBps host.pacer } } := by
  apply set_status _ _ _ _ _ balance time rate arrivals
  simp only [balance, rate, prediction_eq _ _ den]

/-- The live feedback branch increments arrivals, applies the checked
controller row and predicts the pending timer at its resulting rate. -/
theorem checked_feedback (src : Source) (s : Sender) (w : Row) (host : DcqcnHostSpec.Source)
    (den : src.denominator = 1) (a : Agrees s host) (before : host.controller = w.before)
    (live : DcqcnWitness.armed s) (ok : checkRow w = .ok ()) (kind : w.kind = .feedback) :
    let counted := { s with arrivals := s.arrivals + 1, rate := w.after.currentRateBps }
    let next := { counted with status := DcqcnWitness.prediction (DcqcnWitness.pacer src counted) }
    let result := DcqcnHostSpec.feedback w.config (pacing src) host w.key.timeNs
    Agrees next result.1 ∧ ∃ r, result.2 = some r ∧
      guardRow w.key w.nodeId w.flowId w.config r w.srcLine = w := by
  rw [a.armed] at live
  refine ⟨?_, Trace.feedback_converse w (pacing src) host ok kind before live⟩
  obtain ⟨-, -, -, result⟩ := (Trace.row_iff w).mp ⟨ok, by simp [kind]⟩
  rw [kind] at result
  have on : onFeedback w.config host.controller w.key.timeNs = (w.after, w.counts) := by
    rw [before]; exact result.2.2.2.symm
  rw [spec_pending w.config (pacing src) host w.key.timeNs live w.after w.counts on]
  let counted := {s with arrivals := s.arrivals + 1, rate := w.after.currentRateBps}
  exact predict_after src counted host w.after den a.credit a.time rfl (congrArg Nat.succ a.arrivals)

/-- After freeze the receiver of a CNP advances only its arrival count.
In particular, it consumes no transition from the controller log. -/
theorem late_feedback (c : Config) (src : Source) (s : Sender) (host : DcqcnHostSpec.Source)
    (now : ℕ) (a : Agrees s host) (frozen : DcqcnWitness.armed s = false) :
    let result := DcqcnHostSpec.feedback c (pacing src) host now
    Agrees {s with arrivals := s.arrivals + 1} result.1 ∧ result.2 = none := by
  rw [a.armed] at frozen
  rw [spec_frozen _ _ _ _ frozen]
  exact ⟨⟨a.credit, a.time, a.status, a.rate, congrArg (· + 1) a.arrivals⟩, rfl⟩

/-- The replayed timer identifies its descriptor, dispatch and flow. -/
theorem timer_iff (t : Trace) (src : Source) (s : Sender) (e : Event) (stamp : Option Stamp) :
    DcqcnWitness.checkTimer t src s e stamp = .ok () ↔
      e.kind = "pacing_timer" ∧ e.key.time = s.nextTime ∧ e.key.phase = 1 ∧
      e.target = src.node ∧ e.key.origin = src.node ∧ e.payload = s.nextPayload ∧
      ∃ p, t.packets.get? e.payload = some p ∧ p.flow = src.flow ∧ p.kind = "data" ∧
        p.ce = false ∧ stamp.all (· == p.stamp) ∧ p.bytes = min src.size (src.total - s.bytes) := by
  unfold DcqcnWitness.checkTimer
  cases h : t.packets.get? e.payload <;>
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, Bool.and_eq_true, and_assoc] <;>
    split_ifs <;> simp_all

/-- The same agreement used on both feedback branches holds after a
pacing dispatch, so the output can serve as the next row's input. -/
theorem tick_agrees (t : Trace) (src : Source) (s next : Sender) (step : Step)
    (w : Row) (host : DcqcnHostSpec.Source) (a : Agrees s host)
    (den : src.denominator = 1) (positive : 0 < min src.size (src.total - s.bytes))
    (before : host.controller = w.before) (dispatch : step.row.event.key.time = w.key.timeNs)
    (below : w.key.timeNs < maxU64) (ok : checkRow w = .ok ())
    (accepted : DcqcnWitness.tick t src {s with rate := w.after.currentRateBps} step w = .ok next) :
    Agrees next (DcqcnHostSpec.tick w.config (pacing src) host w.key.timeNs t.run.stop).source := by
  obtain ⟨row, balance, -, time, status⟩ :=
    checked_tick t src s next step w host den positive before a.credit dispatch below ok accepted
  have frame : next.rate = w.after.currentRateBps ∧ next.arrivals = s.arrivals := by
    have gate := ((reference_tick _ _ _ _ _ _).mp accepted).2.2
    split at gate
    · rw [gate.2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, rfl, _⟩ := gate
      split <;> exact ⟨rfl, rfl⟩
  refine ⟨balance.symm, time.symm, status.symm, ?_, ?_⟩
  · exact (congrArg (fun r : Row => r.after.currentRateBps) row).trans frame.1.symm
  · exact a.arrivals.trans frame.2.symm

end DcqcnProof.Wire
