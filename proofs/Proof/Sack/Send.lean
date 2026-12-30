import Proof.Sack.State

/-!
# One segment in Rust

`Rep g b timer` says that a `TcpGenerator` and its `SackSender` hold a sound sender of the specification, and that `again`
counts what the second part of SetPipe () counts. Each function that chooses a segment makes the choice of the specification
and keeps `Rep`.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec TcpSpec

def segmentOf (x : sack.Segment) : Segment := ⟨x.start.val, x.size.val, x.again⟩

/-- The sender that the two parts hold. The caller keeps the timer. -/
def senderOf (g : Gen) (b : Board) (timer : Option ℕ) : Sender :=
  { total := g.total_bytes.val, una := g.highest_ack.val, nxt := g.next_sequence.val, sacked := Ring.view b.ranges,
    highRxt := b.high_rxt.val, rescue := b.rescue.val, limited := b.limited.val, byTimer := b.by_timer.val, marked := b.marked.val,
    control := controlOf g.control, est := ⟨g.srtt_ns.val, g.rtt_var_ns.val⟩, rto := g.rto_ns.val, timer }

structure Rep (g : Gen) (b : Board) (timer : Option ℕ) : Prop where
  good : Ring.Good b.ranges
  sound : (senderOf g b timer).Sound
  ready : Ready (controlOf g.control)
  mss : g.mss_bytes.val = (controlOf g.control).smss
  room : g.total_bytes.val + 5 ≤ Usize.max
  again : b.again.val = if (senderOf g b timer).mode = .ordinary then 0 else
    bare b.high_rxt.val (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val

theorem Rep.stands {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) :
    Stands b g.highest_ack.val g.next_sequence.val (Ring.view b.ranges) :=
  ⟨r.good, rfl, r.sound.board, r.sound.una, by scalar_tac, by have := r.room; have : g.next_sequence.val ≤ g.total_bytes.val := r.sound.nxt; omega⟩

/-! ## New data -/

/-- **New data.** -/
theorem send_new_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) :
    ∃ o g', sack.send_new g = ok (o, g') ∧
      (senderOf g b tm).sendNew = o.map (fun x => (senderOf g' b tm, segmentOf x)) ∧ Rep g' b tm ∧ (o = none → g' = g) := by
  have le : g.next_sequence.val ≤ g.total_bytes.val := r.sound.nxt
  by_cases c : g.next_sequence ≥ g.total_bytes
  · have c' : ¬ g.next_sequence.val < g.total_bytes.val := by have : g.total_bytes.val ≤ g.next_sequence.val := c; omega
    refine ⟨none, g, by simp only [sack.send_new, c, ↓reduceIte], ?_, r, fun _ => rfl⟩
    exact ite_eq_right c'
  · have c' : g.next_sequence.val < g.total_bytes.val := by have : ¬ g.total_bytes.val ≤ g.next_sequence.val := c; omega
    obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := g.total_bytes) (y := g.next_sequence) le)
    have mv : (core.cmp.impls.OrdU64.min g.mss_bytes i).val = min g.mss_bytes.val i.val := core.cmp.impls.OrdU64.min_val _ _
    obtain ⟨e, he, ev⟩ := success (U64.add_spec (x := g.next_sequence) (y := core.cmp.impls.OrdU64.min g.mss_bytes i) (by scalar_tac))
    have e1 : e.val = min (g.next_sequence.val + (senderOf g b tm).smss) g.total_bytes.val := by
      have : (senderOf g b tm).smss = g.mss_bytes.val := r.mss.symm
      rw [ev, mv, iv.1, this]; omega
    have new : (senderOf g b tm).sendNew = some (senderOf { g with next_sequence := e } b tm,
        ⟨g.next_sequence.val, (core.cmp.impls.OrdU64.min g.mss_bytes i).val, false⟩) := by
      have : (senderOf g b tm).sendNew = some ({ senderOf g b tm with nxt := min (g.next_sequence.val + (senderOf g b tm).smss) g.total_bytes.val },
          ⟨g.next_sequence.val, min (g.next_sequence.val + (senderOf g b tm).smss) g.total_bytes.val - g.next_sequence.val, false⟩) := ite_eq_left c'
      rw [this, ← e1, show e.val - g.next_sequence.val = (core.cmp.impls.OrdU64.min g.mss_bytes i).val by omega]
      rfl
    have st := (Sender.sendNew_step r.sound new).1
    refine ⟨some ⟨g.next_sequence, core.cmp.impls.OrdU64.min g.mss_bytes i, false⟩, { g with next_sequence := e },
      by simp only [sack.send_new, c, ↓reduceIte, hi, bind_ok, lift, he], new, ⟨r.good, st.sound, r.ready, r.mss, r.room, ?_⟩, by simp⟩
    have m : (senderOf { g with next_sequence := e } b tm).mode = (senderOf g b tm).mode := Sender.mode_congr rfl rfl
    rw [m, r.again]
    split_ifs with o
    · rfl
    · have h1 : b.high_rxt.val ≤ g.next_sequence.val := r.sound.high o
      have h2 : g.highest_ack.val ≤ g.next_sequence.val := r.sound.una
      exact (bare_beyond h1 (by show _ ≤ e.val; omega) h2).symm

/-! ## Octets again -/

/-- What `resend` does. -/
theorem resend_run (b : Board) (h : sack.Range) (m : U64) (pos : h.start.val ≤ h.end.val)
    (fits : b.again.val + min m.val (h.end.val - h.start.val) ≤ U64.max) :
    ∃ z e a, sack.SackSender.resend b h m = ok (⟨h.start, z, true⟩, { b with again := a, high_rxt := e }) ∧
      z.val = min m.val (h.end.val - h.start.val) ∧ e.val = min (h.start.val + m.val) h.end.val ∧ a.val = b.again.val + z.val := by
  obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := h.end) (y := h.start) pos)
  have mv : (core.cmp.impls.OrdU64.min m i).val = min m.val i.val := core.cmp.impls.OrdU64.min_val _ _
  obtain ⟨e, he, ev⟩ := success (U64.add_spec (x := h.start) (y := core.cmp.impls.OrdU64.min m i) (by scalar_tac))
  obtain ⟨a, ha, av⟩ := success (U64.add_spec (x := b.again) (y := core.cmp.impls.OrdU64.min m i) (by rw [mv, iv.1]; exact fits))
  exact ⟨_, e, a, by simp only [sack.SackSender.resend, hi, bind_ok, lift, he, ha], by rw [mv, iv.1], by rw [ev, mv, iv.1]; omega, av⟩

/-- **A hole is sent again.** Between HighRxt and the hole every octet is SACKed. -/
theorem resend_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (h : sack.Range) (busy : (senderOf g b tm).mode ≠ .ordinary)
    (low : g.highest_ack.val ≤ h.start.val) (beyond : b.high_rxt.val ≤ h.start.val) (pos : h.start.val < h.end.val)
    (high : h.end.val ≤ g.next_sequence.val) (free : ∀ x, h.start.val ≤ x → x < h.end.val → ¬ isSacked (Ring.view b.ranges) x)
    (covered : ∀ x, g.highest_ack.val ≤ x → b.high_rxt.val ≤ x → x < h.start.val → isSacked (Ring.view b.ranges) x)
    (after : (senderOf g b tm).mode = .afterTimeout → h.end.val ≤ (senderOf g b tm).control.recover) :
    ∃ x b', sack.SackSender.resend b h g.mss_bytes = ok (x, b') ∧
      (senderOf g b tm).resend ((senderOf g b tm).upTo (pair h)) = (senderOf g b' tm, segmentOf x) ∧ Rep g b' tm := by
  have sm : (senderOf g b tm).smss = g.mss_bytes.val := r.mss.symm
  have mpos : 0 < g.mss_bytes.val := sm ▸ r.sound.smss
  have count : b.again.val = bare b.high_rxt.val (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val := by rw [r.again, ite_eq_right busy]
  -- the counter after this segment
  have more : bare (min (h.start.val + g.mss_bytes.val) h.end.val) (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val =
      b.again.val + min g.mss_bytes.val (h.end.val - h.start.val) := by
    rw [bare_raise (l := h.start.val) low (by omega) (by omega) fun x l u => free x l (by omega), bare_over beyond covered, count]; omega
  have fits : b.again.val + min g.mss_bytes.val (h.end.val - h.start.val) ≤ U64.max := by
    rw [← more]
    exact (bare_le _ _ _ _).trans (by scalar_tac)
  obtain ⟨z, e, a, run, zv, ev, av⟩ := resend_run b h g.mss_bytes pos.le fits
  have eq : (senderOf g b tm).resend ((senderOf g b tm).upTo (pair h)) =
      (senderOf g { b with again := a, high_rxt := e } tm, segmentOf ⟨h.start, z, true⟩) := by
    unfold Sender.resend Sender.upTo
    rw [sm]
    simp only [pair, senderOf, segmentOf, ev, zv]
    simp only [Prod.mk.injEq, Segment.mk.injEq, true_and, and_true]
    omega
  have st := Sender.resend_step r.sound (r := pair h) low beyond pos high after
  rw [eq] at st
  refine ⟨_, _, run, eq, ⟨r.good, st.sound, r.ready, r.mss, r.room, ?_⟩⟩
  have m : (senderOf g { b with again := a, high_rxt := e } tm).mode = (senderOf g b tm).mode := Sender.mode_congr rfl rfl
  rw [m, ite_eq_right busy]
  show a.val = bare e.val _ _ _
  rw [ev, more, av, zv]

/-! ## The choices -/

/-- `hole_from` at HighRxt. -/
theorem unsacked_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (start : U64) :
    ∃ o, sack.SackSender.hole_from b (core.cmp.impls.OrdU64.max start g.highest_ack) g.next_sequence = ok o ∧
      o.map pair = (senderOf g b tm).unsacked start.val := by
  have mv : (core.cmp.impls.OrdU64.max start g.highest_ack).val = max start.val g.highest_ack.val := core.cmp.impls.OrdU64.max_val _ _
  obtain ⟨o, ho, ov⟩ := hole_from_spec r.stands (core.cmp.impls.OrdU64.max start g.highest_ack) (by rw [mv]; exact le_max_right _ _)
  refine ⟨o, ho, ov.trans ?_⟩
  rw [mv]
  unfold holeFrom Sender.unsacked
  have b' := holes_bounds r.sound.asc
  have same : (holes g.next_sequence.val g.highest_ack.val (Ring.view b.ranges)).find? (fun h => decide (max start.val g.highest_ack.val < h.2)) =
      (holes g.next_sequence.val g.highest_ack.val (Ring.view b.ranges)).find? (fun h => decide (start.val < h.2)) := by
    apply List.find?_congr
    intro h hh
    have x := b' h hh
    simp only [senderOf] at x
    rw [decide_eq_decide]; omega
  rw [same]
  show _ = Option.map _ ((holes g.next_sequence.val g.highest_ack.val (Ring.view b.ranges)).find? (fun h => decide (start.val < h.2)))
  cases e : (holes g.next_sequence.val g.highest_ack.val (Ring.view b.ranges)).find? (fun h => decide (start.val < h.2)) with
  | none => rfl
  | some h =>
    have x := b' h (List.mem_of_find?_eq_some e)
    simp only [senderOf] at x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega

theorem candidate_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) :
    ∃ o, sack.SackSender.candidate b g.highest_ack g.next_sequence = ok o ∧ o.map pair = (senderOf g b tm).candidate := by
  have zero : (0#usize).val = 0 := rfl
  have one : (1#usize).val = 1 := rfl
  obtain ⟨o, ho, ov⟩ := unsacked_spec r b.high_rxt
  have len := r.stands.len
  by_cases c : b.ranges.len = 0#usize
  · refine ⟨none, by simp only [sack.SackSender.candidate, sack.ring.RangeRing.impl.len, bind_ok, c, ↓reduceIte], ?_⟩
    have empty : Ring.view b.ranges = [] := List.length_eq_zero_iff.mp (by rw [← len, c]; rfl)
    have top : (senderOf g b tm).highestSack = 0 := by simp [Sender.highestSack, senderOf, empty]
    simp only [Sender.candidate, top, Nat.not_lt_zero, decide_false]
    cases (senderOf g b tm).unsacked (senderOf g b tm).highRxt <;> rfl
  · have c' : 0 < b.ranges.len.val := Nat.pos_of_ne_zero fun h => c (UScalar.eq_of_val_eq (by rw [h]; rfl))
    obtain ⟨i, hi, iv⟩ := success (Usize.sub_spec (x := b.ranges.len) (y := 1#usize) (by omega))
    obtain ⟨x, hx, xv⟩ := Ring.get_view r.good i (by rw [← len]; omega)
    have top : (senderOf g b tm).highestSack = x.end.val := by
      have : (Ring.view b.ranges).getLast? = some (pair x) := by
        rw [xv, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [← len]; omega)]
        congr 2; rw [← len]; omega
      simp [Sender.highestSack, senderOf, this, pair]
    refine ⟨o.filter fun h => decide (h.start < x.end), ?_, ?_⟩
    · simp only [sack.SackSender.candidate, sack.ring.RangeRing.impl.len, bind_ok, c, ↓reduceIte, hi, hx, lift, ho]
      cases o with
      | none => rfl
      | some h => by_cases l : h.start < x.end <;> simp [Option.filter, l]
    · simp only [Sender.candidate, top]
      rw [show (senderOf g b tm).highRxt = b.high_rxt.val from rfl, ← ov]
      cases o with
      | none => rfl
      | some h =>
        by_cases l : h.start < x.end
        · have l' : h.start.val < x.end.val := l
          simp [Option.filter, l, l', pair]
        · have l' : ¬ h.start.val < x.end.val := l
          simp [Option.filter, l, l', pair]

theorem rescue_tail_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (recover : U64)
    (inRec : (senderOf g b tm).control.phase = .recovery) (hr : recover.val = (senderOf g b tm).control.recover) :
    ∃ o b', sack.SackSender.rescue_tail b g.highest_ack g.next_sequence g.mss_bytes recover = ok (o, b') ∧
      (senderOf g b tm).rescueLast = o.map (fun x => (senderOf g b' tm, segmentOf x)) ∧ Rep g b' tm ∧ (o = none → b' = b) := by
  have sm : (senderOf g b tm).smss = g.mss_bytes.val := r.mss.symm
  by_cases c : g.highest_ack ≤ b.rescue
  · have c' : ¬ b.rescue.val < g.highest_ack.val := by have : g.highest_ack.val ≤ b.rescue.val := c; omega
    exact ⟨none, b, by simp only [sack.SackSender.rescue_tail, c, ↓reduceIte], ite_eq_right c', r, fun _ => rfl⟩
  have c' : b.rescue.val < g.highest_ack.val := by have : ¬ g.highest_ack.val ≤ b.rescue.val := c; omega
  obtain ⟨o, ho, ov⟩ := last_hole_spec r.stands
  have eq : (senderOf g b tm).rescueLast = ((o.map pair).map fun h =>
      ({ senderOf g b tm with rescue := (senderOf g b tm).control.recover }, (⟨max h.1 (h.2 - (senderOf g b tm).smss), h.2 - max h.1 (h.2 - (senderOf g b tm).smss), true⟩ : Segment))) := by
    rw [ov]; exact ite_eq_left c'
  cases o with
  | none => exact ⟨none, b, by simp only [sack.SackSender.rescue_tail, c, ↓reduceIte, ho, bind_ok], eq, r, fun _ => rfl⟩
  | some h =>
    have mem := List.mem_of_getLast? ov.symm
    have x := holes_bounds r.sound.asc _ mem
    simp only [pair, senderOf] at x
    obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := h.end) (y := h.start) (by omega))
    have mv : (core.cmp.impls.OrdU64.min g.mss_bytes i).val = min g.mss_bytes.val i.val := core.cmp.impls.OrdU64.min_val _ _
    obtain ⟨u, hu, uv⟩ := success (U64.sub_spec (x := h.end) (y := core.cmp.impls.OrdU64.min g.mss_bytes i) (by omega))
    have eq' : (senderOf g b tm).rescueLast = some (senderOf g { b with rescue := recover } tm,
        segmentOf ⟨u, core.cmp.impls.OrdU64.min g.mss_bytes i, true⟩) := by
      rw [eq, sm]
      simp only [Option.map_some, pair, Option.some.injEq, Prod.mk.injEq, segmentOf, Segment.mk.injEq, and_true]
      refine ⟨?_, by omega, by omega⟩
      rw [← hr]; rfl
    have st := Sender.rescue_step r.sound inRec eq'
    exact ⟨some ⟨u, core.cmp.impls.OrdU64.min g.mss_bytes i, true⟩, { b with rescue := recover }, by simp only [sack.SackSender.rescue_tail, c, ↓reduceIte, ho, bind_ok, hi, lift, hu], eq',
      ⟨r.good, st.sound, r.ready, r.mss, r.room, r.again⟩, by simp⟩

/-- What a choice returns: the segment and the state of the specification, or nothing and no change. -/
def Chosen (spec : Option (Sender × Segment)) (tm : Option ℕ) (g : Gen) (b : Board) (o : Option sack.Segment) (b' : Board) (g' : Gen) : Prop :=
  spec = o.map (fun x => (senderOf g' b' tm, segmentOf x)) ∧ Rep g' b' tm ∧ (o = none → b' = b ∧ g' = g)

/-- **NextSeg () in Rust.** -/
theorem next_in_recovery_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (recover : U64)
    (inRec : (senderOf g b tm).control.phase = .recovery) (hr : recover.val = (senderOf g b tm).control.recover) :
    ∃ o b' g', sack.SackSender.next_in_recovery b g recover = ok (o, b', g') ∧ Chosen (senderOf g b tm).nextSeg tm g b o b' g' := by
  have m : (senderOf g b tm).mode = .recovery := Sender.mode_recovery.mpr inRec
  obtain ⟨c, hc, cv⟩ := candidate_spec r
  obtain ⟨n, g1, hn, nv, r1, same⟩ := send_new_spec r
  cases c with
  | none =>
    have cv : (senderOf g b tm).candidate = none := cv.symm
    cases n with
    | none =>
      obtain rfl := same rfl
      obtain ⟨o, b', run, ov, r', same'⟩ := rescue_tail_spec r recover inRec hr
      refine ⟨o, b', _, (by simp only [sack.SackSender.next_in_recovery, hc, hn, run, bind_ok]; rfl), ?_, r', fun h => ⟨same' h, rfl⟩⟩
      rw [Sender.nextSeg_eq, cv, nv]; exact ov
    | some x =>
      refine ⟨some x, b, g1, (by simp only [sack.SackSender.next_in_recovery, hc, hn, bind_ok]; rfl), ?_, r1, by simp⟩
      rw [Sender.nextSeg_eq, cv, nv]; rfl
  | some h =>
    have cv : (senderOf g b tm).candidate = some (pair h) := cv.symm
    have bd := Sender.unsacked_bounds r.sound (Sender.candidate_some cv)
    simp only [pair, senderOf] at bd
    obtain ⟨x, b', run, xv, r'⟩ := resend_spec r h (by rw [m]; simp) bd.1 bd.2.1 bd.2.2.1 bd.2.2.2.1 bd.2.2.2.2.1 bd.2.2.2.2.2 (by rw [m]; simp)
    have lost := is_lost_spec r.stands h.start g.mss_bytes (by omega)
    have lost' : isLost g.mss_bytes.val (Ring.view b.ranges) h.start.val = isLost (senderOf g b tm).smss (senderOf g b tm).sacked (pair h).1 := by
      rw [show (senderOf g b tm).smss = g.mss_bytes.val from r.mss.symm]; rfl
    rw [lost'] at lost
    cases l : isLost (senderOf g b tm).smss (senderOf g b tm).sacked (pair h).1 with
    | true =>
      rw [l] at lost
      refine ⟨some x, b', g, (by simp only [sack.SackSender.next_in_recovery, hc, lost, run, bind_ok, ↓reduceIte]; rfl), ?_, r', by simp⟩
      rw [Sender.nextSeg_eq, cv]; simp only [l, ↓reduceIte, xv, Option.map_some]
    | false =>
      rw [l] at lost
      cases n with
      | none =>
        obtain rfl := same rfl
        refine ⟨some x, b', _, (by simp only [sack.SackSender.next_in_recovery, hc, lost, run, hn, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl), ?_, r', by simp⟩
        rw [Sender.nextSeg_eq, cv, nv]; simp only [l, Bool.false_eq_true, ↓reduceIte, xv, Option.map_some, Option.map_none]
      | some y =>
        refine ⟨some y, b, g1, (by simp only [sack.SackSender.next_in_recovery, hc, lost, hn, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl), ?_, r1, by simp⟩
        rw [Sender.nextSeg_eq, cv, nv]; simp only [l, Bool.false_eq_true, ↓reduceIte, Option.map_some]

/-- **The holes after a timeout.** -/
theorem next_after_timeout_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (recover : U64)
    (busy : (senderOf g b tm).mode ≠ .ordinary) (hr : recover.val = (senderOf g b tm).control.recover) :
    ∃ o b' g', sack.SackSender.next_after_timeout b g recover = ok (o, b', g') ∧ Chosen (senderOf g b tm).nextHole tm g b o b' g' := by
  obtain ⟨c, hc, cv⟩ := unsacked_spec r b.high_rxt
  obtain ⟨n, g1, hn, nv, r1, same⟩ := send_new_spec r
  have cv : (senderOf g b tm).unsacked (senderOf g b tm).highRxt = c.map pair := cv.symm
  cases c with
  | none =>
    refine ⟨n, b, g1, (by simp only [sack.SackSender.next_after_timeout, lift, hc, hn, bind_ok]; rfl), ?_, r1, fun h => ⟨rfl, same h⟩⟩
    unfold Sender.nextHole; rw [cv]; exact nv
  | some h =>
    have bd := Sender.unsacked_bounds r.sound cv
    simp only [pair, senderOf] at bd
    by_cases l : h.start < recover
    · have l' : h.start.val < recover.val := l
      have mv : (core.cmp.impls.OrdU64.min h.end recover).val = min h.end.val recover.val := core.cmp.impls.OrdU64.min_val _ _
      obtain ⟨x, b', run, xv, r'⟩ := resend_spec r { h with «end» := core.cmp.impls.OrdU64.min h.end recover } busy bd.1 bd.2.1
        (by simp only [mv]; omega) (by simp only [mv]; omega) (fun x a u => bd.2.2.2.2.1 x a (by simp only [mv] at u; omega)) bd.2.2.2.2.2
        (fun _ => by rw [← hr]; simp only [mv]; omega)
      refine ⟨some x, b', g, (by simp only [sack.SackSender.next_after_timeout, lift, hc, bind_ok, l, ↓reduceIte, run]; rfl), ?_, r', by simp⟩
      unfold Sender.nextHole
      rw [cv]
      simp only [Option.map_some, ← hr, pair, l', ↓reduceIte]
      rw [← xv]; simp only [pair, mv]
    · have l' : ¬ h.start.val < recover.val := l
      refine ⟨n, b, g1, (by simp only [sack.SackSender.next_after_timeout, lift, hc, hn, bind_ok, l, ↓reduceIte]; rfl), ?_, r1, fun h => ⟨rfl, same h⟩⟩
      unfold Sender.nextHole
      rw [cv]
      simp only [Option.map_some, ← hr, pair, l', ↓reduceIte]; exact nv

/-- **Limited Transmit.** -/
theorem next_limited_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) :
    ∃ o b' g', sack.SackSender.next_limited b g = ok (o, b', g') ∧ Chosen (senderOf g b tm).nextLimited tm g b o b' g' := by
  obtain ⟨n, g1, hn, nv, r1, same⟩ := send_new_spec r
  cases n with
  | none =>
    obtain rfl := same rfl
    refine ⟨none, b, _, (by simp only [sack.SackSender.next_limited, hn, bind_ok]; rfl), ?_, r, fun _ => ⟨rfl, rfl⟩⟩
    unfold Sender.nextLimited; rw [nv]; rfl
  | some x =>
    have lim : (senderOf g b tm).nextLimited = some ({ senderOf g1 b tm with limited := b.limited.val + x.size.val }, segmentOf x) := by
      unfold Sender.nextLimited; rw [nv]; rfl
    have st := Sender.nextLimited_step r.sound lim
    have bound : b.limited.val + x.size.val ≤ U64.max := by
      have : b.limited.val + x.size.val ≤ g1.next_sequence.val - g1.highest_ack.val := st.sound.limited
      scalar_tac
    obtain ⟨i, hi, iv⟩ := success (U64.add_spec (x := b.limited) (y := x.size) bound)
    have e : ({ senderOf g1 b tm with limited := b.limited.val + x.size.val } : Sender) = senderOf g1 { b with limited := i } tm := by rw [← iv]; rfl
    rw [e] at lim st
    have run : sack.SackSender.next_limited b g = ok (some x, { b with limited := i }, g1) := by
      simp only [sack.SackSender.next_limited, hn, bind_ok]
      change (do let i ← b.limited + x.size; ok (some x, { b with limited := i }, g1)) = _
      rw [hi, bind_tc_ok]
    exact ⟨some x, _, g1, run, lim, ⟨r.good, st.sound, r1.ready, r1.mss, r1.room, r1.again⟩, by simp⟩

end SackProof
