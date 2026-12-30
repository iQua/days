import Proof.Sack.Holes
import Mathlib.Tactic.SplitIfs

/-!
# Every step keeps the sender sound

`Sound` is the invariant of a sender: SND.UNA, SND.NXT and the size of the flow are in order, the scoreboard has separate,
ascending ranges between SND.UNA and SND.NXT, and HighRxt and RecoveryPoint have a meaning in each mode.

* `onAck_keeps`, `onTimeout_keeps`, `begin_sound`: it holds at the start and after each step, **whatever an ACK contains**.
* `nextSeg_step`, `nextHole_step`, `nextLimited_step`: each segment has at least one octet, and `left` bounds how many follow.
-/

namespace SackSpec

open TcpSpec

-- A comparison of whole states must not evaluate the window limit.
attribute [local irreducible] maxWindow seg word

namespace Sender

structure Sound (s : Sender) : Prop where
  una : s.una ≤ s.nxt
  nxt : s.nxt ≤ s.total
  board : Within s.una s.nxt s.sacked
  limited : s.limited ≤ s.nxt - s.una
  smss : 0 < s.smss
  /-- In a recovery RecoveryPoint is not reached. -/
  point : s.control.phase = .recovery → s.una < s.control.recover
  high : s.mode ≠ .ordinary → s.highRxt ≤ s.nxt
  below : s.mode = .afterTimeout → s.highRxt ≤ s.control.recover

theorem Sound.asc {s : Sender} (h : s.Sound) : Ascending s.nxt s.una s.sacked := h.board.ascending h.una

/-- So many segments can follow. -/
def left (s : Sender) : ℕ := (s.total - s.nxt) + (s.total - max s.highRxt s.una) + if s.rescue < s.una then 1 else 0

/-- What a segment of a loop changes. -/
structure Step (s t : Sender) (g : Segment) : Prop where
  sound : t.Sound
  control : t.control = s.control
  una : t.una = s.una
  sacked : t.sacked = s.sacked
  total : t.total = s.total
  size : 1 ≤ g.size
  most : g.size ≤ s.smss
  left : t.left < s.left

theorem mode_congr {s t : Sender} (c : t.control = s.control) (u : t.una = s.una) : t.mode = s.mode := by simp only [mode, c, u]

theorem mode_recovery {s : Sender} : s.mode = .recovery ↔ s.control.phase = .recovery := by
  unfold mode; split_ifs <;> simp_all

/-! ## One segment -/

theorem sendNew_step {s t : Sender} {g : Segment} (h : s.Sound) (e : s.sendNew = some (t, g)) :
    Step s t g ∧ t = { s with nxt := min (s.nxt + s.smss) s.total } ∧ g = ⟨s.nxt, min (s.nxt + s.smss) s.total - s.nxt, false⟩ := by
  unfold sendNew at e
  split_ifs at e with lt
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have p := h.smss
  have u := h.una
  have v := h.nxt
  have l := h.limited
  have m : ({ s with nxt := min (s.nxt + s.smss) s.total } : Sender).mode = s.mode := mode_congr rfl rfl
  refine ⟨⟨⟨by show s.una ≤ min _ _; omega, min_le_right _ _, h.board.mono (by show s.nxt ≤ min _ _; omega), by show s.limited ≤ min _ _ - s.una; omega, h.smss,
    h.point, fun n => ?_, fun n => h.below (m ▸ n)⟩, rfl, rfl, rfl, rfl, by show 1 ≤ min _ _ - s.nxt; omega,
    by show min _ _ - s.nxt ≤ s.smss; omega, ?_⟩, rfl, rfl⟩
  · have := h.high (m ▸ n); show s.highRxt ≤ min _ _; omega
  · show (s.total - min (s.nxt + s.smss) s.total) + (s.total - max s.highRxt s.una) + (if s.rescue < s.una then 1 else 0) < _
    simp only [left]; omega

/-- The first octet beyond `start` that is not SACKed. -/
theorem unsacked_bounds {s : Sender} (h : s.Sound) {start : ℕ} {r : Range} (e : s.unsacked start = some r) :
    s.una ≤ r.1 ∧ start ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ s.nxt ∧ (∀ x, r.1 ≤ x → x < r.2 → ¬ isSacked s.sacked x) ∧
      ∀ x, s.una ≤ x → start ≤ x → x < r.1 → isSacked s.sacked x := by
  unfold unsacked at e
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp e
  have mem := List.mem_of_find?_eq_some hq
  have lt : start < q.2 := by simpa using List.find?_some hq
  have b := holes_bounds h.asc q mem
  have apart := (hole_apart h.asc q mem).2
  refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, b.2.2, ?_, ?_⟩
  · rintro x l u ⟨r, hr, l', u'⟩
    simp only at l u
    rcases apart r hr with a | a <;> omega
  · -- an octet before this hole lies in a range, else it would be in an earlier hole
    intro x l l' u
    simp only at u
    by_contra free
    obtain ⟨p, hp, lp, up⟩ := exists_hole h.asc l (by omega) free
    obtain ⟨i, hi, e1, before⟩ := List.find?_eq_some_iff_getElem.mp hq |>.2
    obtain ⟨j, hj, e2⟩ := List.getElem_of_mem hp
    have order := holes_sorted h.asc
    rcases Nat.lt_trichotomy j i with c | c | c
    · have := before j c
      rw [e2] at this
      simp at this; omega
    · subst c; rw [e1] at e2; rw [← e2] at lp up; omega
    · have := List.pairwise_iff_getElem.mp order i j hi hj c
      rw [e1, e2] at this; omega

theorem resend_step {s : Sender} (h : s.Sound) {r : Range} (low : s.una ≤ r.1) (beyond : s.highRxt ≤ r.1) (pos : r.1 < r.2) (high : r.2 ≤ s.nxt)
    (after : s.mode = .afterTimeout → r.2 ≤ s.control.recover) :
    Step s (s.resend (s.upTo r)).1 (s.resend (s.upTo r)).2 := by
  have p := h.smss
  have n := h.nxt
  have m : (s.resend (s.upTo r)).1.mode = s.mode := mode_congr rfl rfl
  refine ⟨⟨h.una, h.nxt, h.board, h.limited, h.smss, h.point, fun _ => ?_, fun a => ?_⟩, rfl, rfl, rfl, rfl, ?_, by show min _ _ - r.1 ≤ s.smss; omega, ?_⟩
  · show min _ _ ≤ s.nxt; omega
  · have := after (m ▸ a); show min _ _ ≤ s.control.recover; omega
  · show 1 ≤ min _ _ - r.1; omega
  · show (s.total - s.nxt) + (s.total - max (min (r.1 + s.smss) r.2) s.una) + (if s.rescue < s.una then 1 else 0) < _
    simp only [left]; omega

/-- The octet of rules 1 and 3. -/
def candidate (s : Sender) : Option Range := (s.unsacked s.highRxt).filter fun h => decide (h.1 < s.highestSack)

/-- Rule 4. -/
def rescueLast (s : Sender) : Option (Sender × Segment) :=
  if s.rescue < s.una then
    (holes s.nxt s.una s.sacked).getLast?.map fun h =>
      ({ s with rescue := s.control.recover }, ⟨max h.1 (h.2 - s.smss), h.2 - max h.1 (h.2 - s.smss), true⟩)
  else none

/-- NextSeg () in the order in which a program decides. -/
theorem nextSeg_eq (s : Sender) : s.nextSeg =
    match s.candidate with
    | some h => if isLost s.smss s.sacked h.1 then some (s.resend (s.upTo h)) else
        match s.sendNew with
        | some x => some x
        | none => some (s.resend (s.upTo h))
    | none => match s.sendNew with
        | some x => some x
        | none => s.rescueLast := by
  have e : s.nextSeg = (((s.candidate.filter fun h => isLost s.smss s.sacked h.1).map fun h => s.resend (s.upTo h)) <|> s.sendNew <|>
      (s.candidate.map fun h => s.resend (s.upTo h)) <|> s.rescueLast) := rfl
  rw [e]
  cases s.candidate with
  | none => cases s.sendNew <;> rfl
  | some h => cases l : isLost s.smss s.sacked h.1 <;> cases s.sendNew <;> simp [Option.filter, l]

theorem candidate_some {s : Sender} {r : Range} (e : s.candidate = some r) : s.unsacked s.highRxt = some r :=
  (Option.filter_eq_some_iff.mp e).1

theorem rescue_step {s t : Sender} {g : Segment} (h : s.Sound) (inRec : s.control.phase = .recovery) (e : s.rescueLast = some (t, g)) : Step s t g := by
  unfold rescueLast at e
  split_ifs at e with lt
  obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have b := holes_bounds h.asc q (List.mem_of_getLast? hq)
  have p := h.smss
  have r := h.point inRec
  refine ⟨⟨h.una, h.nxt, h.board, h.limited, h.smss, h.point, h.high, h.below⟩, rfl, rfl, rfl, rfl, by show 1 ≤ q.2 - _; omega,
    by show q.2 - _ ≤ s.smss; omega, ?_⟩
  simp only [left]
  rw [ite_eq_left lt, ite_eq_right (by omega)]; omega

theorem nextSeg_step {s t : Sender} {g : Segment} (h : s.Sound) (inRec : s.control.phase = .recovery) (e : s.nextSeg = some (t, g)) : Step s t g := by
  rw [nextSeg_eq] at e
  have m : s.mode = .recovery := mode_recovery.mpr inRec
  have back : ∀ {r}, s.candidate = some r → s.resend (s.upTo r) = (t, g) → Step s t g := fun {r} c e => by
    have b := unsacked_bounds h (candidate_some c)
    have := resend_step h b.1 b.2.1 b.2.2.1 b.2.2.2.1 (by rw [m]; simp)
    rwa [e] at this
  cases c : s.candidate with
  | none =>
    rw [c] at e
    cases n : s.sendNew with
    | none => rw [n] at e; exact rescue_step h inRec e
    | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact (sendNew_step h n).1
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e
    · exact back c (by simpa using e)
    · cases n : s.sendNew with
      | none => rw [n] at e; exact back c (by simpa using e)
      | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact (sendNew_step h n).1

theorem nextHole_step {s t : Sender} {g : Segment} (h : s.Sound) (e : s.nextHole = some (t, g)) : Step s t g := by
  unfold nextHole at e
  cases c : s.unsacked s.highRxt with
  | none => rw [c] at e; exact (sendNew_step h e).1
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e with lt
    · have b := unsacked_bounds h c
      have := resend_step (r := (r.1, min r.2 s.control.recover)) h b.1 b.2.1 (by simp only; omega) (by simp only; omega)
        (fun _ => min_le_right _ _)
      simp only [Option.some.injEq] at e
      rwa [e] at this
    · exact (sendNew_step h e).1

theorem nextLimited_step {s t : Sender} {g : Segment} (h : s.Sound) (e : s.nextLimited = some (t, g)) : Step s t g := by
  unfold nextLimited at e
  obtain ⟨⟨t', g'⟩, n, eq⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨st, rfl, rfl⟩ := sendNew_step h n
  have so := st.sound
  refine ⟨⟨so.una, so.nxt, so.board, ?_, so.smss, so.point, so.high, so.below⟩, rfl, rfl, rfl, rfl, st.size, st.most, st.left⟩
  have := h.limited
  have := h.una
  have := so.una
  have := st.size
  simp only at *
  omega

/-! ## The loops -/

theorem loop_keeps {next : Sender → Option (Sender × Segment)} (step : ∀ {s t g}, s.Sound → next s = some (t, g) → Step s t g) :
    ∀ (n p : ℕ) {s : Sender}, s.Sound → (loop next n p s).1.Sound ∧ (loop next n p s).1.control = s.control ∧
      (loop next n p s).1.una = s.una ∧ (loop next n p s).1.total = s.total
  | 0, _, s, h => ⟨h, rfl, rfl, rfl⟩
  | n + 1, p, s, h => by
    unfold loop
    split_ifs
    · cases e : next s with
      | none => exact ⟨h, rfl, rfl, rfl⟩
      | some x =>
        obtain ⟨t, g⟩ := x
        have st := step h e
        obtain ⟨a, b, c, d⟩ := loop_keeps step n (p + g.size) st.sound
        exact ⟨a, b.trans st.control, c.trans st.una, d.trans st.total⟩
    · exact ⟨h, rfl, rfl, rfl⟩

/-- `nextSeg` runs only in a recovery. -/
theorem loop_recovery_keeps : ∀ (n p : ℕ) {s : Sender}, s.Sound → s.control.phase = .recovery →
    (loop nextSeg n p s).1.Sound ∧ (loop nextSeg n p s).1.control = s.control ∧ (loop nextSeg n p s).1.una = s.una ∧
      (loop nextSeg n p s).1.total = s.total
  | 0, _, s, h, _ => ⟨h, rfl, rfl, rfl⟩
  | n + 1, p, s, h, inRec => by
    unfold loop
    split_ifs
    · cases e : s.nextSeg with
      | none => exact ⟨h, rfl, rfl, rfl⟩
      | some x =>
        obtain ⟨t, g⟩ := x
        have st := nextSeg_step h inRec e
        obtain ⟨a, b, c, d⟩ := loop_recovery_keeps n (p + g.size) st.sound (by rw [st.control]; exact inRec)
        exact ⟨a, b.trans st.control, c.trans st.una, d.trans st.total⟩
    · exact ⟨h, rfl, rfl, rfl⟩

theorem lengths_sum (cubic : Bool) (smss : ℕ) : ∀ n l r, (lengths cubic smss n l r).sum ≤ l
  | 0, _, _ => by simp [lengths]
  | n + 1, l, r => by
    unfold lengths
    simp only
    split_ifs
    · simp
    · have := lengths_sum cubic smss n (l - TcpHost.amount cubic smss l r) (r - TcpHost.amount cubic smss l r)
      have : TcpHost.amount cubic smss l r ≤ l := by unfold TcpHost.amount; split_ifs <;> omega
      rw [List.sum_cons]; omega

theorem fill_keeps {s : Sender} (h : s.Sound) : s.fill.1.Sound ∧ s.fill.1.control = s.control ∧ s.fill.1.una = s.una ∧ s.fill.1.total = s.total := by
  have sum := lengths_sum s.control.isCubic s.smss (s.total - s.nxt) (s.total - s.nxt) (s.control.window - (s.nxt - s.una))
  have m : s.fill.1.mode = s.mode := mode_congr rfl rfl
  have a := h.una
  have b := h.nxt
  have c := h.limited
  refine ⟨⟨?_, ?_, h.board.mono ?_, ?_, h.smss, h.point, fun n => ?_, fun n => h.below (m ▸ n)⟩, rfl, rfl, rfl⟩ <;> simp only [fill]
  · omega
  · omega
  · omega
  · omega
  · have := h.high (m ▸ n); omega

/-! ## A whole step -/

theorem setTimer_keeps {s : Sender} (h : s.Sound) (now : ℕ) (restart : Bool) (out : List Segment) : (s.setTimer now restart out).Sound :=
  ⟨h.una, h.nxt, h.board, h.limited, h.smss, h.point, h.high, h.below⟩

theorem grow_control (c : Cubic) (now a : ℕ) : (c.grow now a).recover = c.recover ∧ (c.grow now a).phase = c.phase ∧ (c.grow now a).smss = c.smss := by
  obtain ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k'⟩ := c
  unfold Cubic.grow
  simp only
  by_cases e : epoch = word
  · simp only [e, ↓reduceIte, Cubic.start, and_self]
  · simp only [e, ↓reduceIte, and_self]

theorem reno_newAck_control (s : Reno) (a k : ℕ) (out : s.phase = .recovery → full s.recover k) :
    (s.newAck a k).phase ≠ .recovery ∧ (s.newAck a k).recover = passed s.recover k ∧ (s.newAck a k).smss = s.smss := by
  unfold Reno.newAck
  cases p : s.phase with
  | slowStart => simp only; split_ifs <;> simp
  | avoidance => simp
  | recovery => simp [out p]

theorem cubic_newAck_control (s : Cubic) (a n r k : ℕ) (out : s.phase = .recovery → full s.recover k) :
    (s.newAck a n r k).phase ≠ .recovery ∧ (s.newAck a n r k).recover = passed s.recover k ∧ (s.newAck a n r k).smss = s.smss := by
  obtain ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k'⟩ := s
  cases phase with
  | slowStart =>
    simp only [Cubic.newAck]
    split_ifs <;> simp only [Cubic.start, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
  | avoidance =>
    obtain ⟨g1, g2, g3⟩ := grow_control ⟨smss, cwnd, ssthresh, .avoidance, 0, recover, wmax, prior, west, epoch, smooth srtt r, k'⟩ n (toSeg a smss)
    simp only at g1 g2 g3
    simp only [Cubic.newAck, g1, g2, g3, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
  | recovery =>
    have f : full recover k := out rfl
    simp only [Cubic.newAck, f, ↓reduceIte, Cubic.start, ne_eq, reduceCtorEq, not_false_eq_true, and_self]

/-- The end of a recovery, or an ACK outside one. -/
theorem newAck_control (c : Control) (a k x n r : ℕ) (e : Bool) (out : c.phase = .recovery → full c.recover k) :
    (c.newAck a k x n r e).phase ≠ .recovery ∧ (c.newAck a k x n r e).recover = passed c.recover k ∧ (c.newAck a k x n r e).smss = c.smss := by
  cases c with
  | reno s => exact reno_newAck_control s a k out
  | cubic s => exact cubic_newAck_control s a n r k out
  | dctcp s =>
    simp only [Control.newAck, Dctcp.progress, Control.phase, Control.recover, Control.smss] at *
    split_ifs with h h
    · simp [h.2.1, passed]
    · exact ⟨h.2.2, by simp [h.2.1, passed], rfl⟩
    · exact reno_newAck_control s.reno a k out

theorem partialAck_control (c : Control) (a k x r : ℕ) (e : Bool) :
    (c.partialAck a k x r e).phase = c.phase ∧ (c.partialAck a k x r e).recover = c.recover ∧ (c.partialAck a k x r e).smss = c.smss := by
  cases c <;> simp only [Control.partialAck, Control.phase, Control.recover, Control.smss, and_self]

theorem countDup_control (c : Control) : c.countDup.phase = c.phase ∧ c.countDup.recover = c.recover ∧ c.countDup.smss = c.smss := by
  cases c <;> simp only [Control.countDup, Control.phase, Control.recover, Control.smss, and_self]

theorem enter_control (c : Control) (f k : ℕ) (cut : Bool) :
    (c.enter f k cut).phase = .recovery ∧ (c.enter f k cut).recover = k ∧ (c.enter f k cut).smss = c.smss := by
  cases c with
  | reno s => exact ⟨rfl, rfl, rfl⟩
  | cubic s => obtain ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k'⟩ := s; exact ⟨rfl, rfl, (rfl : smss = smss)⟩
  | dctcp s => cases cut <;> exact ⟨rfl, rfl, rfl⟩

/-- **What this group knows about the timeout of the controllers.** No other proof opens `Reno.timeout`, `Cubic.timeout` or
`Dctcp.expiry`, so their rules for the window, the threshold and `prior` can change without a change here. -/
theorem timeout_control (c : Control) (f k : ℕ) (t : ℕ → ℕ → ℕ) :
    (c.timeout f k t).phase = .slowStart ∧ (c.timeout f k t).recover = k ∧ (c.timeout f k t).smss = c.smss := by
  cases c with
  | reno s => exact ⟨rfl, rfl, rfl⟩
  | cubic s => obtain ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k'⟩ := s; exact ⟨rfl, rfl, rfl⟩
  | dctcp s => exact ⟨rfl, rfl, rfl⟩

/-- The slow start threshold in the unit of the controller. -/
def _root_.SackSpec.Control.limit : Control → ℕ
  | .reno s => s.ssthresh
  | .cubic s => s.ssthresh
  | .dctcp s => s.reno.ssthresh

def _root_.SackSpec.Control.withLimit (c : Control) (t : ℕ) : Control :=
  match c with
  | .reno s => .reno { s with ssthresh := t }
  | .cubic s => .cubic { s with ssthresh := t }
  | .dctcp s => .dctcp { s with reno := { s.reno with ssthresh := t } }

/-- The choice of the threshold is made after the timeout of the controller, whatever that does. -/
theorem timeout_choice (c : Control) (f k : ℕ) (t : ℕ → ℕ → ℕ) :
    c.timeout f k t = (c.timeout f k fun _ new => new).withLimit (t c.limit (c.timeout f k fun _ new => new).limit) := by
  cases c with
  | reno s => rfl
  | dctcp s => rfl
  | cubic s =>
    simp only [Control.timeout]
    generalize ({ s with phase := Control.leaveRecovery s.phase } : Cubic).timeout f k = r
    obtain ⟨a, b, c, d, e, g, h, i, j, l, m, n⟩ := r
    rfl

/-- The sender after the first part of an ACK, before it sends. -/
theorem advance_keeps {s : Sender} (h : s.Sound) (ack : Ack) {edge : ℕ} (now : ℕ) (lt : s.una < edge) (le : edge ≤ s.nxt) (blocks : List Range) :
    ({ s.advance ack edge now with sacked := update edge s.nxt s.sacked blocks } : Sender).Sound := by
  have board := update_within (una := edge) h.board blocks
  by_cases p : s.mode = .recovery ∧ edge < s.control.recover
  · have c : (s.advance ack edge now).control = s.control.partialAck (edge - s.una) edge s.nxt (max (now - ack.echo) 1) ack.ece := ite_eq_left p
    obtain ⟨c1, c2, c3⟩ := partialAck_control s.control (edge - s.una) edge s.nxt (max (now - ack.echo) 1) ack.ece
    have inRec := mode_recovery.mp p.1
    refine ⟨le, h.nxt, board, Nat.zero_le _, ?_, fun _ => ?_, fun _ => h.high (by rw [p.1]; simp), fun a => ?_⟩
    · show 0 < (s.advance ack edge now).control.smss; rw [c, c3]; exact h.smss
    · show edge < (s.advance ack edge now).control.recover; rw [c, c2]; exact p.2
    · have : (s.advance ack edge now).control.phase = .recovery := by rw [c, c1]; exact inRec
      exact absurd (a.symm.trans (mode_recovery.mpr this)) (by simp)
  · have c : (s.advance ack edge now).control = s.control.newAck (edge - s.una) edge s.nxt now (max (now - ack.echo) 1) ack.ece := ite_eq_right p
    obtain ⟨c1, c2, c3⟩ := newAck_control s.control (edge - s.una) edge s.nxt now (max (now - ack.echo) 1) ack.ece (fun inRec => by
      have := h.point inRec
      have : ¬ edge < s.control.recover := fun lt => p ⟨mode_recovery.mpr inRec, lt⟩
      exact ⟨by omega, by omega⟩)
    rw [← c] at c1 c2 c3
    have after : ({ s.advance ack edge now with sacked := update edge s.nxt s.sacked blocks } : Sender).mode ≠ .ordinary →
        s.mode = .afterTimeout ∧ (s.advance ack edge now).control.recover = s.control.recover := by
      intro n
      have lt' : edge < (s.advance ack edge now).control.recover := by
        by_contra ge
        exact n ((ite_eq_right c1).trans (ite_eq_right ge))
      have keep : (s.advance ack edge now).control.recover = s.control.recover := by
        rw [c2] at lt' ⊢
        unfold passed at lt' ⊢
        split_ifs at lt' ⊢
        · omega
        · rfl
      refine ⟨?_, keep⟩
      have inRec : s.control.phase ≠ .recovery := fun r => p ⟨mode_recovery.mpr r, keep ▸ lt'⟩
      unfold mode
      rw [ite_eq_right inRec, ite_eq_left (by rw [keep] at lt'; omega)]
    refine ⟨le, h.nxt, board, Nat.zero_le _, by show 0 < (s.advance ack edge now).control.smss; rw [c3]; exact h.smss, fun r => absurd r c1, fun n => ?_, fun a => ?_⟩
    · exact h.high (by rw [(after n).1]; simp)
    · have x := after (by rw [a]; simp)
      show s.highRxt ≤ (s.advance ack edge now).control.recover
      rw [x.2]; exact h.below x.1

theorem countDup_keeps {s : Sender} (h : s.Sound) : ({ s with control := s.control.countDup } : Sender).Sound ∧
    ({ s with control := s.control.countDup } : Sender).mode = s.mode := by
  obtain ⟨c1, c2, c3⟩ := countDup_control s.control
  have m : ({ s with control := s.control.countDup } : Sender).mode = s.mode := by simp only [mode, c1, c2]
  exact ⟨⟨h.una, h.nxt, h.board, h.limited, by show 0 < s.control.countDup.smss; rw [c3]; exact h.smss,
    fun p => by show s.una < s.control.countDup.recover; rw [c2]; exact h.point (c1 ▸ p),
    fun n => h.high (m ▸ n), fun a => by show s.highRxt ≤ s.control.countDup.recover; rw [c2]; exact h.below (m ▸ a)⟩, m⟩

/-- The state in which step (4) begins to send. -/
def entered (s : Sender) : Sender :=
  { s with control := s.control.enter (s.nxt - s.una - s.limited) s.nxt (decide (s.una < s.marked)),
           highRxt := (s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))).2, rescue := (s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))).2 }

theorem first_bounds {s : Sender} (h : s.Sound) (out : s.una < s.nxt) :
    s.una ≤ ((s.unsacked s.una).getD (s.una, s.nxt)).1 ∧ ((s.unsacked s.una).getD (s.una, s.nxt)).1 < ((s.unsacked s.una).getD (s.una, s.nxt)).2 ∧
      ((s.unsacked s.una).getD (s.una, s.nxt)).2 ≤ s.nxt := by
  cases e : s.unsacked s.una with
  | none => simpa using out
  | some r => have b := unsacked_bounds h e; exact ⟨b.1, b.2.2.1, b.2.2.2.1⟩

theorem entered_sound {s : Sender} (h : s.Sound) (out : s.una < s.nxt) : s.entered.Sound := by
  obtain ⟨c1, c2, c3⟩ := enter_control s.control (s.nxt - s.una - s.limited) s.nxt (decide (s.una < s.marked))
  have b := first_bounds h out
  have inRec : s.entered.mode = .recovery := mode_recovery.mpr c1
  refine ⟨h.una, h.nxt, h.board, h.limited, by show 0 < (Control.enter _ _ _ _).smss; rw [c3]; exact h.smss, fun _ => by
    show s.una < (Control.enter _ _ _ _).recover; rw [c2]; exact out, fun _ => ?_, fun a => by rw [inRec] at a; simp at a⟩
  show min _ _ ≤ s.nxt
  omega

/-- `enter` as this state and the loop. -/
theorem enter_eq (s : Sender) : s.enter = (s.entered.recoverMore.1,
    ⟨(s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))).1, (s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))).2 -
      (s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))).1, true⟩ :: s.entered.recoverMore.2) := rfl

theorem enter_keeps {s : Sender} (h : s.Sound) (out : s.una < s.nxt) : s.enter.1.Sound := by
  obtain ⟨c1, -, -⟩ := enter_control s.control (s.nxt - s.una - s.limited) s.nxt (decide (s.una < s.marked))
  rw [enter_eq]
  exact (loop_recovery_keeps _ _ (entered_sound h out) c1).1

/-- An ACK can make a duplicate only if something is outstanding. -/
theorem outstanding {una nxt : ℕ} {rs qs : List Range} (w : Within una nxt qs) (new : octets rs < octets qs) : una < nxt := by
  cases qs with
  | nil => simp [octets] at new
  | cons r qs =>
    have := w.low r List.mem_cons_self
    have := w.high r List.mem_cons_self
    have := w.sep.2 r List.mem_cons_self
    omega

/-- The sender after the first part of an ACK: the window has moved and the scoreboard holds the blocks. -/
def noted (s : Sender) (ack : Ack) (now : ℕ) : Sender :=
  { (if decide (s.una < min ack.edge s.nxt) = true then s.advance ack (min ack.edge s.nxt) now else s) with
    sacked := update (max s.una (min ack.edge s.nxt)) s.nxt s.sacked ack.blocks }

/-- Whether an ACK reports octets as SACKed for the first time. -/
def reports (s : Sender) (ack : Ack) : Bool :=
  decide (octets (beyond (max s.una (min ack.edge s.nxt)) s.sacked) <
    octets (update (max s.una (min ack.edge s.nxt)) s.nxt s.sacked ack.blocks))

/-- What a duplicate ACK sends outside a recovery and not after a timeout. -/
def onDuplicate (d : Sender) (advanced : Bool) : Sender × List Segment :=
  if dupThresh ≤ d.control.dupAcks ∨ isLost d.smss d.sacked d.una then d.enter
  else
    let o := if advanced then d.fill else (d, [])
    let r := o.1.limitedTransmit
    (r.1, o.2 ++ r.2)

/-- The second part of an ACK: what is sent. `m` is the mode in which the ACK found the sender. -/
def answer (m : Mode) (t : Sender) (advanced isNew : Bool) : Sender × List Segment :=
  if m = .recovery then
    if t.una < t.control.recover then t.recoverMore else t.fill
  else
    let d := if isNew then { t with control := t.control.countDup } else t
    if d.mode = .afterTimeout then d.refill
    else if isNew then d.onDuplicate advanced
    else if advanced then d.fill
    else (d, [])

theorem noted_sound {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) : (s.noted ack now).Sound ∧
    (s.noted ack now).una = max s.una (min ack.edge s.nxt) ∧ (s.noted ack now).nxt = s.nxt := by
  unfold noted
  by_cases a : s.una < min ack.edge s.nxt
  · have m : max s.una (min ack.edge s.nxt) = min ack.edge s.nxt := by omega
    simp only [a, decide_true, ↓reduceIte, m]
    exact ⟨advance_keeps h ack now a (min_le_right _ _) _, rfl, rfl⟩
  · have m : max s.una (min ack.edge s.nxt) = s.una := by omega
    simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte, m]
    exact ⟨⟨h.una, h.nxt, update_within h.board _, h.limited, h.smss, h.point, h.high, h.below⟩, trivial, trivial⟩

/-- An ACK leaves RecoveryPoint, and a recovery that it does not end. -/
theorem noted_recovery {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) (found : s.mode = .recovery) :
    ((s.noted ack now).una < s.control.recover ↔ (s.noted ack now).una < (s.noted ack now).control.recover) ∧
      ((s.noted ack now).una < s.control.recover → (s.noted ack now).control.phase = .recovery) := by
  have inRec := mode_recovery.mp found
  have pt := h.point inRec
  have u := (noted_sound h ack now).2.1
  by_cases a : s.una < min ack.edge s.nxt
  · have m : max s.una (min ack.edge s.nxt) = min ack.edge s.nxt := by omega
    have e : (s.noted ack now).control = (s.advance ack (min ack.edge s.nxt) now).control := by
      unfold noted; simp only [a, decide_true, ↓reduceIte]
    rw [u, m, e]
    by_cases p : min ack.edge s.nxt < s.control.recover
    · have c : (s.advance ack (min ack.edge s.nxt) now).control = s.control.partialAck (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt
          (max (now - ack.echo) 1) ack.ece := ite_eq_left ⟨found, p⟩
      obtain ⟨c1, c2, -⟩ := partialAck_control s.control (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt (max (now - ack.echo) 1) ack.ece
      rw [c, c1, c2]; exact ⟨Iff.rfl, fun _ => inRec⟩
    · have c : (s.advance ack (min ack.edge s.nxt) now).control = s.control.newAck (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt now
          (max (now - ack.echo) 1) ack.ece := ite_eq_right fun q => p q.2
      obtain ⟨-, c2, -⟩ := newAck_control s.control (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt now (max (now - ack.echo) 1) ack.ece
        (fun _ => ⟨by omega, by omega⟩)
      rw [c, c2]
      exact ⟨⟨fun q => absurd q p, fun q => absurd q (by unfold passed; split_ifs <;> omega)⟩, fun q => absurd q p⟩
  · have e : (s.noted ack now).control = s.control := by
      unfold noted; simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e]; exact ⟨Iff.rfl, fun _ => inRec⟩

/-- An ACK that reaches RecoveryPoint ends the recovery. -/
theorem noted_ended {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) (found : s.mode = .recovery)
    (reached : ¬ (s.noted ack now).una < s.control.recover) : (s.noted ack now).control.phase ≠ .recovery := by
  have pt := h.point (mode_recovery.mp found)
  have u := (noted_sound h ack now).2.1
  rw [u] at reached
  have a : s.una < min ack.edge s.nxt := by omega
  have e : (s.noted ack now).control = (s.advance ack (min ack.edge s.nxt) now).control := by
    unfold noted; simp only [a, decide_true, ↓reduceIte]
  have c : (s.advance ack (min ack.edge s.nxt) now).control = s.control.newAck (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt now
      (max (now - ack.echo) 1) ack.ece := ite_eq_right fun q => by have := q.2; omega
  rw [e, c]
  exact (newAck_control s.control _ _ _ _ _ _ fun _ => ⟨by omega, by omega⟩).1

/-- An ACK that does not find a recovery starts none, and the mode changes only when RecoveryPoint is reached. -/
theorem noted_outside {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) (out : s.mode ≠ .recovery) :
    (s.noted ack now).control.phase ≠ .recovery ∧
      ((s.noted ack now).una < (s.noted ack now).control.recover ↔ (s.noted ack now).una < s.control.recover) := by
  have quiet : s.control.phase ≠ .recovery := fun p => out (mode_recovery.mpr p)
  have u := (noted_sound h ack now).2.1
  by_cases a : s.una < min ack.edge s.nxt
  · have m : max s.una (min ack.edge s.nxt) = min ack.edge s.nxt := by omega
    have e : (s.noted ack now).control = (s.advance ack (min ack.edge s.nxt) now).control := by
      unfold noted; simp only [a, decide_true, ↓reduceIte]
    have c : (s.advance ack (min ack.edge s.nxt) now).control = s.control.newAck (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt now
        (max (now - ack.echo) 1) ack.ece := ite_eq_right fun q => out q.1
    obtain ⟨c1, c2, -⟩ := newAck_control s.control (min ack.edge s.nxt - s.una) (min ack.edge s.nxt) s.nxt now (max (now - ack.echo) 1) ack.ece
      (fun p => absurd p quiet)
    rw [u, m, e, c, c2]
    exact ⟨c1, by unfold passed; split_ifs <;> omega⟩
  · have e : (s.noted ack now).control = s.control := by
      unfold noted; simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e]; exact ⟨quiet, Iff.rfl⟩

theorem mode_ordinary {s : Sender} : s.mode = .ordinary ↔ s.control.phase ≠ .recovery ∧ ¬ s.una < s.control.recover := by
  unfold mode; split_ifs <;> simp_all

theorem mode_after {s : Sender} : s.mode = .afterTimeout ↔ s.control.phase ≠ .recovery ∧ s.una < s.control.recover := by
  unfold mode; split_ifs <;> simp_all

theorem noted_smss {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) : (s.noted ack now).smss = s.smss := by
  unfold noted
  by_cases a : s.una < min ack.edge s.nxt
  · simp only [a, decide_true, ↓reduceIte]
    show (s.advance ack (min ack.edge s.nxt) now).control.smss = s.control.smss
    by_cases p : s.mode = .recovery ∧ min ack.edge s.nxt < s.control.recover
    · rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_left p]
      exact (partialAck_control _ _ _ _ _ _).2.2
    · rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_right p]
      exact (newAck_control _ _ _ _ _ _ _ fun inRec => by
        have := h.point inRec
        have : ¬ min ack.edge s.nxt < s.control.recover := fun lt => p ⟨mode_recovery.mpr inRec, lt⟩
        exact ⟨by omega, by omega⟩).2.2
  · simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

/-- In a recovery that goes on, RecoveryPoint stays. -/
theorem noted_recover {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) (found : s.mode = .recovery)
    (on : (s.noted ack now).una < s.control.recover) : (s.noted ack now).control.recover = s.control.recover := by
  rw [(noted_sound h ack now).2.1] at on
  unfold noted
  by_cases a : s.una < min ack.edge s.nxt
  · simp only [a, decide_true, ↓reduceIte]
    show (s.advance ack (min ack.edge s.nxt) now).control.recover = s.control.recover
    rw [show (s.advance ack (min ack.edge s.nxt) now).control = _ from ite_eq_left ⟨found, by omega⟩]
    exact (partialAck_control _ _ _ _ _ _).2.1
  · simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- What is sent does not move SND.UNA. -/
theorem next_una {next : Sender → Option (Sender × Segment)} (e : ∀ {s t g}, next s = some (t, g) → t.una = s.una) :
    ∀ (n p : ℕ) (s : Sender), (loop next n p s).1.una = s.una
  | 0, _, _ => rfl
  | n + 1, p, s => by
    unfold loop
    split_ifs
    · cases c : next s with
      | none => rfl
      | some x => exact (next_una e n (p + x.2.size) x.1).trans (e c)
    · rfl

theorem sendNew_una {s t : Sender} {g : Segment} (e : s.sendNew = some (t, g)) : t.una = s.una := by
  unfold sendNew at e
  split_ifs at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  rw [← e.1]

theorem nextSeg_una {s t : Sender} {g : Segment} (e : s.nextSeg = some (t, g)) : t.una = s.una := by
  have back : ∀ r, s.resend r = (t, g) → t.una = s.una := fun r h =>
    (congrArg (fun x : Sender × Segment => x.1.una) h).symm
  rw [nextSeg_eq] at e
  cases c : s.candidate with
  | none =>
    rw [c] at e
    cases n : s.sendNew with
    | none =>
      rw [n] at e
      simp only [rescueLast] at e
      split_ifs at e
      obtain ⟨q, -, h⟩ := Option.map_eq_some_iff.mp e
      exact (congrArg (fun x : Sender × Segment => x.1.una) h).symm
    | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact sendNew_una n
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e
    · exact back _ (by simpa using e)
    · cases n : s.sendNew with
      | none => rw [n] at e; exact back _ (by simpa using e)
      | some x => rw [n] at e; simp only [Option.some.injEq] at e; subst e; exact sendNew_una n

theorem nextHole_una {s t : Sender} {g : Segment} (e : s.nextHole = some (t, g)) : t.una = s.una := by
  unfold nextHole at e
  cases c : s.unsacked s.highRxt with
  | none => rw [c] at e; exact sendNew_una e
  | some r =>
    rw [c] at e
    simp only at e
    split_ifs at e
    · simp only [Option.some.injEq] at e; exact (congrArg (fun x : Sender × Segment => x.1.una) e).symm
    · exact sendNew_una e

theorem nextLimited_una {s t : Sender} {g : Segment} (e : s.nextLimited = some (t, g)) : t.una = s.una := by
  unfold nextLimited at e
  obtain ⟨x, n, h⟩ := Option.map_eq_some_iff.mp e
  exact (congrArg (fun x : Sender × Segment => x.1.una) h).symm.trans (sendNew_una (t := x.1) (g := x.2) n)

theorem answer_una (m : Mode) (t : Sender) (advanced isNew : Bool) : (answer m t advanced isNew).1.una = t.una := by
  have dup : ∀ d : Sender, (d.onDuplicate advanced).1.una = d.una := fun d => by
    unfold onDuplicate
    split_ifs
    · rw [enter_eq]; exact next_una nextSeg_una _ _ _
    · exact next_una nextLimited_una _ _ _
    · exact next_una nextLimited_una _ _ _
  unfold answer
  cases isNew <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> first
    | exact next_una nextSeg_una _ _ _
    | exact next_una nextHole_una _ _ _
    | exact dup _
    | rfl

/-- `onAck` in two parts. -/
theorem onAck_eq {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) :
    s.onAck ack now = (((answer s.mode (s.noted ack now) (decide (s.una < min ack.edge s.nxt)) (s.reports ack)).1.setTimer now
        (decide (s.una < min ack.edge s.nxt)) (answer s.mode (s.noted ack now) (decide (s.una < min ack.edge s.nxt)) (s.reports ack)).2),
      (answer s.mode (s.noted ack now) (decide (s.una < min ack.edge s.nxt)) (s.reports ack)).2) := by
  have e : answer s.mode (s.noted ack now) (decide (s.una < min ack.edge s.nxt)) (s.reports ack) =
      if s.mode = .recovery then
        if (s.noted ack now).una < s.control.recover then (s.noted ack now).recoverMore else (s.noted ack now).fill
      else
        let d := if s.reports ack then { s.noted ack now with control := (s.noted ack now).control.countDup } else s.noted ack now
        if d.mode = .afterTimeout then d.refill
        else if s.reports ack then d.onDuplicate (decide (s.una < min ack.edge s.nxt))
        else if decide (s.una < min ack.edge s.nxt) then d.fill
        else (d, []) := by
    unfold answer
    by_cases r : s.mode = .recovery
    · simp only [r, ↓reduceIte, (noted_recovery h ack now r).1]
    · simp only [r, ↓reduceIte]
  rw [e]; rfl

theorem onDuplicate_keeps {d : Sender} (h : d.Sound) (out : d.una < d.nxt) (advanced : Bool) : (d.onDuplicate advanced).1.Sound := by
  unfold onDuplicate
  split_ifs
  · exact enter_keeps h out
  · exact (loop_keeps nextLimited_step _ _ (fill_keeps h).1).1
  · exact (loop_keeps nextLimited_step _ _ h).1

theorem answer_keeps {m : Mode} {t : Sender} (h : t.Sound) (advanced isNew : Bool)
    (still : m = .recovery → t.una < t.control.recover → t.control.phase = .recovery) (out : isNew = true → t.una < t.nxt) :
    (answer m t advanced isNew).1.Sound := by
  unfold answer
  by_cases r : m = .recovery
  · by_cases p : t.una < t.control.recover
    · simp only [r, p, ↓reduceIte]; exact (loop_recovery_keeps _ _ h (still r p)).1
    · simp only [r, p, ↓reduceIte]; exact (fill_keeps h).1
  · simp only [r, ↓reduceIte]
    cases isNew with
    | true =>
      have d := (countDup_keeps h).1
      simp only [↓reduceIte]
      split_ifs
      · exact (loop_keeps nextHole_step _ _ d).1
      · exact onDuplicate_keeps d (out rfl) advanced
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact (loop_keeps nextHole_step _ _ h).1
      · exact (fill_keeps h).1
      · exact h

/-- **An ACK keeps the sender sound, whatever it acknowledges and whatever blocks it reports.** -/
theorem onAck_keeps {s : Sender} (h : s.Sound) (ack : Ack) (now : ℕ) : (s.onAck ack now).1.Sound := by
  rw [onAck_eq h]
  obtain ⟨so, tu, tn⟩ := noted_sound h ack now
  refine setTimer_keeps (answer_keeps so _ _ (fun r p => ?_) fun n => ?_) _ _ _
  · have b := noted_recovery h ack now r
    exact b.2 (b.1.mpr p)
  · rw [tu, tn]
    have w := so.board
    rw [tu, tn] at w
    exact outstanding w (of_decide_eq_true n)

/-- **The timer keeps the sender sound.** -/
theorem onTimeout_keeps {s : Sender} (h : s.Sound) (now : ℕ) : (s.onTimeout now).1.Sound := by
  unfold onTimeout
  by_cases x : s.timer ≠ some now
  · rw [ite_eq_left x]; exact h
  rw [ite_eq_right x]
  refine setTimer_keeps ?_ _ _ _
  obtain ⟨c1, c2, c3⟩ := timeout_control s.control (s.nxt - s.una) s.nxt
    (fun present new => if s.una < s.byTimer then present else if s.mode = .ordinary then new else min present new)
  refine ⟨h.una, h.nxt, .nil _ _, Nat.zero_le _, ?_, fun p => ?_, fun _ => min_le_right _ _, fun _ => ?_⟩
  · exact lt_of_lt_of_eq h.smss c3.symm
  · exact absurd (c1.symm.trans p) (by simp)
  · exact le_of_le_of_eq (min_le_right _ _) c2.symm

/-- A flow starts sound. -/
theorem begin_sound (total : ℕ) (c : Control) (now : ℕ) (pos : 0 < c.smss) (out : c.phase ≠ .recovery) :
    (begin total c now).1.Sound := by
  unfold begin
  simp only
  refine setTimer_keeps (fill_keeps ?_).1 _ _ _
  exact ⟨le_rfl, Nat.zero_le _, .nil _ _, le_rfl, pos, fun p => absurd p out, fun _ => le_rfl, fun _ => Nat.zero_le _⟩

end Sender

end SackSpec
