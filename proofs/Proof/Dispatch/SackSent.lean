import Proof.Dispatch.OnSpec.SackStep
import Proof.Sack.Keep

/-! # What an acknowledgment lets a SACK sender send

`Sends s t out` relates a sender before and after the segments `out`: SND.NXT moves by the new octets of `out`, each segment has an octet
and lies within the flow, and RecoveryPoint stays within the octets that were sent. `onAck_sends` says this for a whole acknowledgment,
whatever it contains, and `onAck_quiet` says that a sender with nothing outstanding sends nothing. -/

namespace SackSpec

open DispatchProof.OnSpec.Sack (freshBytes)

attribute [local irreducible] TcpSpec.maxWindow TcpSpec.seg TcpSpec.word

/-- The controller marks its window by ECN. -/
def Control.marks : Control → Bool
  | .dctcp _ => true
  | _ => false

namespace Sender

theorem fresh_append (a b : List Segment) : freshBytes (a ++ b) = freshBytes a + freshBytes b := by
  induction a with
  | nil => simp [freshBytes]
  | cons x a ih => simp only [List.cons_append, freshBytes, ih]; omega

/-- The segments `out` left. The controller stays except for the start of a recovery, which keeps its kind and its segment size. -/
structure Sends (s t : Sender) (out : List Segment) : Prop where
  una : t.una = s.una
  total : t.total = s.total
  rto : t.rto = s.rto
  sent : t.nxt = s.nxt + freshBytes out
  each : ∀ g ∈ out, 1 ≤ g.size ∧ g.start + g.size ≤ s.total
  point : s.control.recover ≤ s.nxt → t.control.recover ≤ t.nxt
  smss : t.control.smss = s.control.smss
  marks : t.control.marks = s.control.marks

theorem Sends.refl (s : Sender) : Sends s s [] := ⟨rfl, rfl, rfl, rfl, by simp, id, rfl, rfl⟩

theorem Sends.trans {s t u : Sender} {a b : List Segment} (one : Sends s t a) (two : Sends t u b) : Sends s u (a ++ b) where
  una := two.una.trans one.una
  total := two.total.trans one.total
  rto := two.rto.trans one.rto
  sent := by rw [two.sent, one.sent, fresh_append, Nat.add_assoc]
  each g mem := by
    rcases List.mem_append.mp mem with old | new
    · exact one.each g old
    · exact one.total ▸ two.each g new
  point := two.point ∘ one.point
  smss := two.smss.trans one.smss
  marks := two.marks.trans one.marks

/-- One segment that keeps the controller. -/
private theorem one {s t : Sender} {g : Segment} (st : Step s t g) (rto : t.rto = s.rto) (sent : t.nxt = s.nxt + if g.again then 0 else g.size)
    (inside : g.start + g.size ≤ t.nxt) : Sends s t [g] where
  una := st.una
  total := st.total
  rto := rto
  sent := by simpa [freshBytes] using sent
  each g' mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨st.size, inside.trans (st.total ▸ st.sound.nxt)⟩
  point le := by rw [st.control, sent]; exact le.trans (Nat.le_add_right _ _)
  smss := by rw [st.control]
  marks := by rw [st.control]

private theorem new_sends {s t : Sender} {g : Segment} (h : s.Sound) (e : s.sendNew = some (t, g)) : Sends s t [g] := by
  have st := (sendNew_step h e).1
  have pos := st.size
  unfold sendNew at e
  split_ifs at e with lt
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := h.nxt
  refine one st rfl ?_ ?_ <;> simp only [Bool.false_eq_true, ite_false] at * <;> omega

private theorem again_sends {s : Sender} {r : Range} (st : Step s (s.resend (s.upTo r)).1 (s.resend (s.upTo r)).2) (high : r.2 ≤ s.nxt) :
    Sends s (s.resend (s.upTo r)).1 [(s.resend (s.upTo r)).2] := by
  have pos : 1 ≤ min (r.1 + s.smss) r.2 - r.1 := st.size
  refine one st rfl rfl ?_
  show r.1 + (min (r.1 + s.smss) r.2 - r.1) ≤ s.nxt
  omega

private theorem seg_sends {s t : Sender} {g : Segment} (h : s.Sound) (inRec : s.control.phase = .recovery) (e : s.nextSeg = some (t, g)) :
    Sends s t [g] := by
  have st := nextSeg_step h inRec e
  rw [nextSeg_eq] at e
  have back : ∀ {r}, s.candidate = some r → s.resend (s.upTo r) = (t, g) → Sends s t [g] := fun {r} c e => by
    have b := unsacked_bounds h (candidate_some c)
    obtain ⟨rfl, rfl⟩ : (s.resend (s.upTo r)).1 = t ∧ (s.resend (s.upTo r)).2 = g := by rw [e]; exact ⟨rfl, rfl⟩
    exact again_sends st b.2.2.2.1
  cases c : s.candidate with
  | none =>
    rw [c] at e
    cases n : s.sendNew with
    | none =>
      rw [n] at e
      simp only [rescueLast] at e
      split_ifs at e
      obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp e
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      have b := holes_bounds h.asc q (List.mem_of_getLast? hq)
      refine one st rfl rfl ?_
      show max q.1 (q.2 - s.smss) + (q.2 - max q.1 (q.2 - s.smss)) ≤ s.nxt
      omega
    | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact new_sends h n
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e
    · exact back c (by simpa using e)
    · cases n : s.sendNew with
      | none => rw [n] at e; exact back c (by simpa using e)
      | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact new_sends h n

private theorem hole_sends {s t : Sender} {g : Segment} (h : s.Sound) (e : s.nextHole = some (t, g)) : Sends s t [g] := by
  have st := nextHole_step h e
  unfold nextHole at e
  cases c : s.unsacked s.highRxt with
  | none => rw [c] at e; exact new_sends h e
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e
    · have b := unsacked_bounds h c
      simp only [Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ : (s.resend (s.upTo (r.1, min r.2 s.control.recover))).1 = t ∧
          (s.resend (s.upTo (r.1, min r.2 s.control.recover))).2 = g := by rw [e]; exact ⟨rfl, rfl⟩
      exact again_sends st ((min_le_left _ _).trans b.2.2.2.1)
    · exact new_sends h e

private theorem limited_sends {s t : Sender} {g : Segment} (h : s.Sound) (e : s.nextLimited = some (t, g)) : Sends s t [g] := by
  unfold nextLimited at e
  obtain ⟨⟨t', g'⟩, n, eq⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have S := new_sends h n
  exact ⟨S.una, S.total, S.rto, S.sent, S.each, S.point, S.smss, S.marks⟩

/-- A loop whose steps keep `P`. -/
private theorem loop_sends {next : Sender → Option (Sender × Segment)} {P : Control → Prop}
    (step : ∀ {s t g}, s.Sound → P s.control → next s = some (t, g) → Step s t g ∧ Sends s t [g]) :
    ∀ (n p : ℕ) {s : Sender}, s.Sound → P s.control → Sends s (loop next n p s).1 (loop next n p s).2
  | 0, _, s, _, _ => .refl s
  | n + 1, p, s, h, on => by
    unfold loop
    split_ifs
    · cases e : next s with
      | none => exact .refl s
      | some x =>
        obtain ⟨t, g⟩ := x
        obtain ⟨st, S⟩ := step h on e
        exact S.trans (loop_sends step n (p + g.size) st.sound (by rw [st.control]; exact on))
    · exact .refl s

theorem more_sends {s : Sender} (h : s.Sound) (inRec : s.control.phase = .recovery) : Sends s s.recoverMore.1 s.recoverMore.2 :=
  loop_sends (P := fun c => c.phase = .recovery) (fun h on e => ⟨nextSeg_step h on e, seg_sends h on e⟩) _ _ h inRec

theorem refill_sends {s : Sender} (h : s.Sound) : Sends s s.refill.1 s.refill.2 :=
  loop_sends (P := fun _ => True) (fun h _ e => ⟨nextHole_step h e, hole_sends h e⟩) _ _ h trivial

theorem limited_all {s : Sender} (h : s.Sound) : Sends s s.limitedTransmit.1 s.limitedTransmit.2 :=
  loop_sends (P := fun _ => True) (fun h _ e => ⟨nextLimited_step h e, limited_sends h e⟩) _ _ h trivial

private theorem lengths_pos (cubic : Bool) (smss : ℕ) : ∀ n l r, ∀ x ∈ lengths cubic smss n l r, 1 ≤ x
  | 0, _, _, x, mem => by simp [lengths] at mem
  | n + 1, l, r, x, mem => by
    unfold lengths at mem
    simp only at mem
    split_ifs at mem with zero
    · simp at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · exact lengths_pos cubic smss n _ _ x mem

private theorem cut_each : ∀ (start : ℕ) (ns : List ℕ), (∀ n ∈ ns, 1 ≤ n) → freshBytes (cut start ns) = ns.sum ∧
    ∀ g ∈ cut start ns, 1 ≤ g.size ∧ g.start + g.size ≤ start + ns.sum
  | _, [], _ => ⟨rfl, by simp [cut]⟩
  | start, n :: ns, pos => by
    obtain ⟨sum, each⟩ := cut_each (start + n) ns fun m mem => pos m (.tail _ mem)
    refine ⟨by simp [cut, freshBytes, sum], fun g mem => ?_⟩
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨pos _ List.mem_cons_self, by show start + n ≤ _; omega⟩
    · have := each g mem; exact ⟨this.1, by omega⟩

theorem fill_sends {s : Sender} (h : s.Sound) : Sends s s.fill.1 s.fill.2 := by
  have sum := lengths_sum s.control.isCubic s.smss (s.total - s.nxt) (s.total - s.nxt) (s.control.window - (s.nxt - s.una))
  obtain ⟨all, each⟩ := cut_each s.nxt _ (lengths_pos s.control.isCubic s.smss (s.total - s.nxt) (s.total - s.nxt) (s.control.window - (s.nxt - s.una)))
  have := h.nxt
  refine ⟨rfl, rfl, rfl, ?_, fun g mem => ?_, fun le => ?_, rfl, rfl⟩
  · show s.nxt + _ = s.nxt + freshBytes (cut _ _); rw [all]
  · have := each g mem; exact ⟨this.1, by omega⟩
  · exact le.trans (Nat.le_add_right _ _)

theorem Control.enter_marks (c : Control) (f k : ℕ) (cut : Bool) : (c.enter f k cut).marks = c.marks := by
  cases c <;> simp only [Control.enter, Control.marks]

/-- The start of a recovery. Its first segment is sent again. -/
theorem enter_sends {s : Sender} (h : s.Sound) (out : s.una < s.nxt) : Sends s s.enter.1 s.enter.2 := by
  obtain ⟨c1, c2, c3⟩ := enter_control s.control (s.nxt - s.una - s.limited) s.nxt (decide (s.una < s.marked))
  have b := first_bounds h out
  have M := more_sends (entered_sound h out) c1
  have pos := h.smss
  have top := h.nxt
  rw [enter_eq]
  refine ⟨M.una, M.total, M.rto, ?_, fun g mem => ?_, fun _ => M.point ?_, M.smss.trans c3, M.marks.trans (Control.enter_marks ..)⟩
  · refine M.sent.trans ?_
    show s.nxt + _ = _
    simp only [freshBytes, ite_true, Nat.zero_add]
  · rcases List.mem_cons.mp mem with rfl | mem
    · simp only [upTo]; omega
    · exact M.each g mem
  · show (Control.enter _ _ _ _).recover ≤ s.nxt; rw [c2]

theorem duplicate_sends {d : Sender} (h : d.Sound) (out : d.una < d.nxt) (advanced : Bool) :
    Sends d (d.onDuplicate advanced).1 (d.onDuplicate advanced).2 := by
  unfold onDuplicate
  split_ifs
  · exact enter_sends h out
  · exact (fill_sends h).trans (limited_all (fill_keeps h).1)
  · exact limited_all h

theorem Control.count_marks (c : Control) : c.countDup.marks = c.marks := by cases c <;> simp only [Control.countDup, Control.marks]

/-- The second part of an acknowledgment. -/
theorem answer_sends {m : Mode} {t : Sender} (h : t.Sound) (advanced isNew : Bool)
    (still : m = .recovery → t.una < t.control.recover → t.control.phase = .recovery) (out : isNew = true → t.una < t.nxt) :
    Sends t (answer m t advanced isNew).1 (answer m t advanced isNew).2 := by
  unfold answer
  by_cases r : m = .recovery
  · by_cases p : t.una < t.control.recover
    · simp only [r, p, ↓reduceIte]; exact more_sends h (still r p)
    · simp only [r, p, ↓reduceIte]; exact fill_sends h
  · simp only [r, ↓reduceIte]
    cases isNew with
    | true =>
      have d := (countDup_keeps h).1
      obtain ⟨c1, c2, c3⟩ := countDup_control t.control
      have counts : Sends t { t with control := t.control.countDup } [] :=
        ⟨rfl, rfl, rfl, rfl, by simp, fun le => (show t.control.countDup.recover ≤ t.nxt by rw [c2]; exact le), c3, Control.count_marks _⟩
      simp only [↓reduceIte]
      split_ifs
      · exact counts.trans (refill_sends d)
      · exact counts.trans (duplicate_sends d (out rfl) advanced)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact refill_sends h
      · exact fill_sends h
      · exact .refl t

theorem Control.new_marks (c : Control) (a k x n r : ℕ) (e : Bool) : (c.newAck a k x n r e).marks = c.marks := by
  cases c <;> simp only [Control.newAck, Control.marks]

theorem Control.partial_marks (c : Control) (a k x r : ℕ) (e : Bool) : (c.partialAck a k x r e).marks = c.marks := by
  cases c <;> simp only [Control.partialAck, Control.marks]

/-- The first part of an acknowledgment moves no RecoveryPoint up, and its timeout is that of an estimator or stays. -/
theorem noted_fields {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) : (s.noted ack now).total = s.total ∧
    (s.noted ack now).control.recover ≤ s.control.recover ∧ (s.noted ack now).control.marks = s.control.marks ∧
      ((s.noted ack now).rto = s.rto ∨ ∃ e : TcpSpec.Estimator, (s.noted ack now).rto = e.rto) := by
  unfold noted
  by_cases a : s.una < min ack.edge s.nxt
  · simp only [a, decide_true, ↓reduceIte]
    refine ⟨rfl, ?_, ?_, .inr ⟨_, rfl⟩⟩
    all_goals by_cases p : s.mode = .recovery ∧ min ack.edge s.nxt < s.control.recover
    · show (s.advance ack (min ack.edge s.nxt) now).control.recover ≤ _
      rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_left p, (partialAck_control _ _ _ _ _ _).2.1]
    · show (s.advance ack (min ack.edge s.nxt) now).control.recover ≤ _
      rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_right p, (newAck_control _ _ _ _ _ _ _ fun inRec => by
        have := h.point inRec
        have : ¬ min ack.edge s.nxt < s.control.recover := fun lt => p ⟨mode_recovery.mpr inRec, lt⟩
        exact ⟨by omega, by omega⟩).2.1]
      unfold TcpSpec.passed; split_ifs <;> omega
    · show (s.advance ack (min ack.edge s.nxt) now).control.marks = _
      rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_left p]; exact Control.partial_marks ..
    · show (s.advance ack (min ack.edge s.nxt) now).control.marks = _
      rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_right p]; exact Control.new_marks ..
  · simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, le_rfl, trivial, .inl trivial⟩

/-- **What an acknowledgment sends, whatever it contains.** `point` is what the validator checks of each controller, and it stays. -/
theorem onAck_sends {s : Sender} (h : s.Sound) (point : s.control.recover ≤ s.nxt) (ack : Ack) (now : ℕ) :
    s.una ≤ (s.onAck ack now).1.una ∧ (s.onAck ack now).1.nxt = s.nxt + freshBytes (s.onAck ack now).2 ∧
      (∀ g ∈ (s.onAck ack now).2, 1 ≤ g.size ∧ g.start + g.size ≤ s.total) ∧
      (s.onAck ack now).1.control.recover ≤ (s.onAck ack now).1.nxt ∧ (s.onAck ack now).1.control.marks = s.control.marks ∧
      ((s.onAck ack now).1.rto = s.rto ∨ ∃ e : TcpSpec.Estimator, (s.onAck ack now).1.rto = e.rto) := by
  rw [onAck_eq h]
  obtain ⟨so, tu, tn⟩ := noted_sound h ack now
  obtain ⟨total, recover, marks, rto⟩ := noted_fields h ack now
  have S := answer_sends so (decide (s.una < min ack.edge s.nxt)) (s.reports ack) (m := s.mode)
    (fun r p => by have b := noted_recovery h ack now r; exact b.2 (b.1.mpr p))
    (fun n => by
      rw [tu, tn]
      have w := so.board
      rw [tu, tn] at w
      exact outstanding w (of_decide_eq_true n))
  refine ⟨?_, S.sent.trans (by rw [tn]), fun g mem => total ▸ S.each g mem, S.point (by rw [tn]; exact recover.trans point), S.marks.trans marks, ?_⟩
  · exact (le_max_left _ _).trans_eq (S.una.trans tu).symm
  · exact S.rto.symm ▸ rto

/-- **A sender with nothing outstanding sends nothing**, and its counters stay. -/
theorem onAck_quiet {s : Sender} (h : s.Sound) (point : s.control.recover ≤ s.nxt) (idle : s.nxt ≤ s.una) (ack : Ack) (now : ℕ) :
    (s.onAck ack now).2 = [] ∧ (s.onAck ack now).1.una = s.una := by
  have eq : s.una = s.nxt := le_antisymm h.una idle
  have still : ¬ s.una < min ack.edge s.nxt := by omega
  have out : s.mode ≠ .recovery := fun r => by have := h.point (mode_recovery.mp r); omega
  obtain ⟨so, tu, tn⟩ := noted_sound h ack now
  have after : (s.noted ack now).mode ≠ .afterTimeout := fun m => by
    have := (noted_outside h ack now out).2.mp (mode_after.mp m).2
    omega
  have old : s.reports ack = false := by
    by_contra new
    have w := so.board
    rw [tu, tn] at w
    have := outstanding w (of_decide_eq_true (Bool.not_eq_false _ ▸ new))
    omega
  have none' : answer s.mode (s.noted ack now) (decide (s.una < min ack.edge s.nxt)) (s.reports ack) = (s.noted ack now, []) := by
    unfold answer
    simp only [out, old, still, after, ↓reduceIte, Bool.false_eq_true, decide_false]
  rw [onAck_eq h, none']
  exact ⟨rfl, tu.trans (by show max _ _ = _; omega)⟩

end Sender

end SackSpec
