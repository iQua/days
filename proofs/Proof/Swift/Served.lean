import Proof.Card.Turn
import Proof.Swift.Spec

/-!
# No Swift sender is left behind

A sender that has data left and has no packet on its way gets no ACK, and no timeout runs. So it needs a tick or a place at the card, or it
would send nothing again. `settle_served` says that it has one of them after each step. `Alive` is the same as an invariant: it holds of a
sender that starts, and each of its four steps keeps it. With it, a sender with data left has always something that calls it again.
-/

namespace SwiftSpec

open LeanGuard.Days

variable {c : SenderConfig} {s : SenderState}

/-- The window lets at least one packet through. So a sender with data left and nothing on its way can send. -/
theorem need_send (left : s.sndUna < c.totalBytes) (idle : s.nextPsn = s.sndUna) : need c s = .send := by
  have empty : inFlightPackets c s = 0 := by
    simp only [inFlightPackets, packetsForBytes, divCeil, idle, Nat.sub_self, Nat.zero_add]
    split
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  have one : 1 ≤ allowedPackets (effectiveCwndQ16 s) := Nat.le_max_left ..
  have open_ : windowOpen c s = true := by simp only [windowOpen, empty, decide_eq_true_eq]; omega
  simp only [need, Nat.not_le.mpr left, idle, open_, ite_false, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true]

/-- **A sender with data left and nothing on its way waits at the card or it has a tick**, after each step, unless its turn comes
after the end of the run. `past` is about a sender that had stopped before the step, and it holds again after it. -/
theorem settle_served {byNs stopNs : Nat} (left : s.sndUna < c.totalBytes) (idle : s.nextPsn = s.sndUna)
    (past : ∀ t, s.pacer = .stopped t → stopNs < t) :
    let after := settle c byNs stopNs s
    after.pacer = .waiting ∨ (∃ t, after.pacer = .armed t) ∨ ∃ t, after.pacer = .stopped t ∧ stopNs < t := by
  dsimp only [settle]
  rw [need_send left idle]
  rcases s.pacer.next_send (turnNs s) (turnNs s) byNs stopNs with wait | tick | ⟨t, stop⟩
  · exact .inl wait
  · exact .inr (.inl tick)
  · refine .inr (.inr ⟨t, stop, ?_⟩)
    by_cases before : s.pacer = .stopped t
    · exact past t before
    · exact (Turn.Pacer.next_stopped stop before).2.2.2.2

/-- The end of the run stays before the turn of a sender that has stopped. -/
theorem settle_past {byNs stopNs : Nat} (past : ∀ t, s.pacer = .stopped t → stopNs < t) :
    ∀ t, (settle c byNs stopNs s).pacer = .stopped t → stopNs < t := by
  intro t stop
  by_cases before : s.pacer = .stopped t
  · exact past t before
  · exact (Turn.Pacer.next_stopped stop before).2.2.2.2

/-! ## The invariant of a whole run -/

/-- **What keeps a sender going.** It holds of a sender that starts, and each step keeps it.

`served` is the law of the card: a sender with data left and nothing on its way waits at the card or has a tick, unless its turn comes after
the end of the run. `timer` says that otherwise the timeout runs. So a sender with data left has always something that calls it again
(`Alive.wakes`). -/
structure Alive (c : SenderConfig) (stopNs : Nat) (s : SenderState) : Prop where
  order : s.sndUna ≤ s.nextPsn
  on : 0 < c.minRtoNs → 0 < s.rtoNs
  /-- The timeout runs exactly while a packet is on its way. -/
  timer : s.rtoDeadlineNs ≠ 0 ↔ s.rtoNs > 0 ∧ onItsWay s
  past : ∀ t, s.pacer = .stopped t → stopNs < t
  served : s.sndUna < c.totalBytes → ¬onItsWay s →
    s.pacer = .waiting ∨ (∃ t, s.pacer = .armed t) ∨ ∃ t, s.pacer = .stopped t ∧ stopNs < t

variable {stopNs nowNs endNs startNs : Nat}

/-- With timeouts, a sender with data left waits at the card, or it has a tick or a running timeout, or its turn comes after the end of the
run. -/
theorem Alive.wakes (h : Alive c stopNs s) (timeouts : 0 < c.minRtoNs) (left : s.sndUna < c.totalBytes) :
    s.pacer = .waiting ∨ (∃ t, s.pacer = .armed t) ∨ s.rtoDeadlineNs ≠ 0 ∨ ∃ t, s.pacer = .stopped t ∧ stopNs < t := by
  by_cases way : onItsWay s
  · exact .inr (.inr (.inl (h.timer.mpr ⟨h.on timeouts, way⟩)))
  · rcases h.served left way with wait | tick | stop
    · exact .inl wait
    · exact .inr (.inl tick)
    · exact .inr (.inr (.inr stop))

private theorem bind_ok_iff {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

/-- The end of each step: `settle` changes the pacer alone. -/
private theorem settled {byNs : Nat} (order : s.sndUna ≤ s.nextPsn) (on : 0 < c.minRtoNs → 0 < s.rtoNs)
    (timer : s.rtoDeadlineNs ≠ 0 ↔ s.rtoNs > 0 ∧ onItsWay s) (past : ∀ t, s.pacer = .stopped t → stopNs < t) :
    Alive c stopNs (settle c byNs stopNs s) :=
  ⟨order, on, timer, settle_past past, fun left way => settle_served left (Nat.le_antisymm (Nat.le_of_not_lt way) order) past⟩

theorem Alive.start : Alive c stopNs (initialSender c startNs stopNs false) := by
  refine ⟨Nat.le_refl _, id, by simp [initialSender], ?_, fun _ _ => ?_⟩
  · intro t stop
    simp only [initialSender, Bool.false_eq_true, ite_false] at stop
    split at stop
    · cases stop
    · cases stop
      omega
  · simp only [initialSender, Bool.false_eq_true, ite_false]
    split
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl, by omega⟩)

theorem Alive.tick (h : Alive c stopNs s) : Alive c stopNs (onTick c s stopNs nowNs) :=
  settled h.order h.on h.timer (fun _ stop => by cases stop)

theorem Alive.frame {t : SenderState} {e : Emission} {timer : Option Nat} (h : Alive c stopNs s) (mtu : 0 < c.mtuBytes)
    (left : s.nextPsn < c.totalBytes) (run : onFrame c s stopNs nowNs endNs = .ok (t, e, timer)) : Alive c stopNs t := by
  have size : 0 < packetSize c.mtuBytes c.totalBytes s.nextPsn := by unfold packetSize; omega
  have order := h.order
  have old := h.timer
  unfold onFrame at run
  cases step : send c s nowNs with
  | error e => rw [step] at run; cases run
  | ok u =>
  rw [step] at run
  cases run
  unfold send at step
  split at step
  · cases step
  dsimp only at step
  generalize (if s.nextPsn < s.bytesEmitted then s.packetsEmitted else s.packetsEmitted + 1) = packets at step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  refine settled (by dsimp only; omega) h.on ?_ (fun _ stop => by cases stop)
  dsimp only [onItsWay, timerStarts] at old ⊢
  by_cases off : s.rtoNs > 0 <;> by_cases way : s.sndUna < s.nextPsn <;>
    simp only [off, way, true_and, false_and, not_true, not_false_eq_true, ite_true, ite_false, iff_false, iff_true] at old ⊢ <;>
    omega

/-- An acknowledged byte stays acknowledged. -/
theorem feedback_una {h : FeedbackHeader} {r : FeedbackStepResult} (run : applyFeedback c s nowNs h = .ok r) :
    s.sndUna ≤ r.state.sndUna := by
  unfold applyFeedback at run
  iterate 5
    split at run
    · cases run
  split at run
  · cases run
    exact Nat.le_refl _
  dsimp only at run
  generalize (if (!decide (h.acknowledgment > s.sndUna ∨ (h.kind != .ack) = true ∧ h.acknowledgment = s.sndUna)) = true
    then s.nextPsn else if (h.kind != .ack) = true then max s.sndUna h.acknowledgment
    else max s.nextPsn (max s.sndUna h.acknowledgment)) = next at run
  have last : ∀ {x : Except Refusal (Option Nat × Option Nat × Nat)} {f : _ → Except Refusal FeedbackStepResult},
      (∀ v r', f v = .ok r' → s.sndUna ≤ r'.state.sndUna) → (x >>= f) = .ok r → s.sndUna ≤ r.state.sndUna := by
    intro x f each run
    obtain ⟨v, _, run⟩ := bind_ok_iff.mp run
    exact each v r run
  have each : ∀ {done : Prop} [Decidable done] {t : FeedbackStepResult} {m : Except Refusal Nat} {f : Nat → FeedbackStepResult} {r'},
      s.sndUna ≤ t.state.sndUna → (∀ v, s.sndUna ≤ (f v).state.sndUna) →
      (if done then .ok t else m >>= fun v => .ok (f v)) = .ok r' → s.sndUna ≤ r'.state.sndUna := by
    intro done _ t m f r' one two run
    split at run
    · cases run; exact one
    · obtain ⟨v, _, run⟩ := bind_ok_iff.mp run
      cases run; exact two v
  split at run
  · split at run
    · split at run
      · obtain ⟨_, no, _⟩ := bind_ok_iff.mp run
        cases no
      · exact last (fun v r' => each (Nat.le_max_left _ _) fun _ => Nat.le_max_left _ _) run
    · exact last (fun v r' => each (Nat.le_max_left _ _) fun _ => Nat.le_max_left _ _) run
  · exact last (fun v r' => each (Nat.le_max_left _ _) fun _ => Nat.le_max_left _ _) run

/-- What a reply changes of the timer. -/
private theorem feedback_timer {h' : FeedbackHeader} {r : FeedbackStepResult} (h : Alive c stopNs s)
    (run : applyFeedback c s nowNs h' = .ok r) :
    r.state.sndUna ≤ r.state.nextPsn ∧ r.state.rtoNs = s.rtoNs ∧ r.state.pacer = s.pacer ∧
      (r.state.rtoDeadlineNs ≠ 0 ↔ s.rtoNs > 0 ∧ onItsWay r.state) := by
  have order := h.order
  have old := h.timer
  unfold applyFeedback at run
  iterate 5
    split at run
    · cases run
  split at run
  · cases run
    exact ⟨order, rfl, rfl, old⟩
  rename_i live
  simp only [ge_iff_le, not_or, Nat.not_le, Nat.not_lt] at live
  dsimp only at run
  generalize next_ : (if (!decide (h'.acknowledgment > s.sndUna ∨ (h'.kind != .ack) = true ∧ h'.acknowledgment = s.sndUna)) = true
    then s.nextPsn else if (h'.kind != .ack) = true then max s.sndUna h'.acknowledgment
    else max s.nextPsn (max s.sndUna h'.acknowledgment)) = next at run
  dsimp only [onItsWay] at old
  -- the rule of the timer, in each of its cases
  have facts : max s.sndUna h'.acknowledgment ≤ next ∧
      ((h'.acknowledgment > s.sndUna ∨ (h'.kind != .ack) = true ∧ h'.acknowledgment = s.sndUna) ∨
        h'.acknowledgment = s.sndUna ∧ next = s.nextPsn) := by
    subst next_
    by_cases fresh : h'.acknowledgment > s.sndUna ∨ (h'.kind != .ack) = true ∧ h'.acknowledgment = s.sndUna
    · refine ⟨?_, .inl fresh⟩
      simp only [fresh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      split <;> omega
    · have same : h'.acknowledgment = s.sndUna := by have := (not_or.mp fresh).1; omega
      rw [ite_eq_left (by simp only [fresh, decide_false, Bool.not_false])]
      exact ⟨by omega, .inr ⟨same, rfl⟩⟩
  obtain ⟨least, which⟩ := facts
  have last : ∀ {deadline : Nat}, (deadline ≠ 0 ↔ s.rtoNs > 0 ∧ max s.sndUna h'.acknowledgment < next) →
      r.state.sndUna = max s.sndUna h'.acknowledgment ∧ r.state.nextPsn = next ∧ r.state.rtoDeadlineNs = deadline ∧
        r.state.rtoNs = s.rtoNs ∧ r.state.pacer = s.pacer →
      r.state.sndUna ≤ r.state.nextPsn ∧ r.state.rtoNs = s.rtoNs ∧ r.state.pacer = s.pacer ∧
        (r.state.rtoDeadlineNs ≠ 0 ↔ s.rtoNs > 0 ∧ onItsWay r.state) := by
    rintro deadline rule ⟨una, next', deadline', rto, pacer⟩
    dsimp only [onItsWay]
    rw [una, next', deadline']
    exact ⟨least, rto, pacer, rule⟩
  split at run
  · rename_i new
    split at run
    · split at run
      · obtain ⟨_, no, _⟩ := bind_ok_iff.mp run
        cases no
      obtain ⟨_, eq, run⟩ := bind_ok_iff.mp run
      cases eq
      refine last (deadline := nowNs + s.rtoNs) (by omega) ?_
      split at run
      · cases run
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨gap, _, run⟩ := bind_ok_iff.mp run
        cases run
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, eq, run⟩ := bind_ok_iff.mp run
      cases eq
      refine last (deadline := 0) (by omega) ?_
      split at run
      · cases run
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨gap, _, run⟩ := bind_ok_iff.mp run
        cases run
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i none_
    obtain ⟨_, eq, run⟩ := bind_ok_iff.mp run
    cases eq
    refine last (deadline := s.rtoDeadlineNs) ?_ ?_
    · by_cases on : s.rtoNs > 0
      · obtain ⟨same, rfl⟩ := which.resolve_left fun fresh => none_ ⟨fresh, on⟩
        rw [same, Nat.max_self]
        exact old
      · simp only [on, false_and] at old ⊢
        exact old
    split at run
    · cases run
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨gap, _, run⟩ := bind_ok_iff.mp run
      cases run
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Alive.feedback {h' : FeedbackHeader} {r : FeedbackStepResult} (h : Alive c stopNs s)
    (run : onFeedback c s stopNs nowNs h' = .ok r) : Alive c stopNs r.state := by
  unfold onFeedback at run
  cases step : applyFeedback c s nowNs h' with
  | error e => rw [step] at run; cases run
  | ok r₀ =>
  rw [step] at run
  cases run
  obtain ⟨order, rto, pacer, timer⟩ := feedback_timer h step
  exact settled order (by rw [rto]; exact h.on) (by rw [rto]; exact timer) (by rw [pacer]; exact h.past)

theorem Alive.timeout {t : SenderState} (h : Alive c stopNs s) (run : onTimeout c s stopNs nowNs = .ok t) : Alive c stopNs t := by
  unfold onTimeout at run
  cases step : applyTimeout c s nowNs with
  | error e => rw [step] at run; cases run
  | ok s₁ =>
  rw [step] at run
  cases run
  unfold applyTimeout at step
  split at step
  · cases step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  obtain ⟨gap, _, step⟩ := bind_ok_iff.mp step
  cases step
  refine settled (Nat.le_refl _) (fun some_ => ?_) (by simp [onItsWay]) h.past
  dsimp only
  omega

end SwiftSpec
