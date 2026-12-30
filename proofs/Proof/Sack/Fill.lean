import Proof.Sack.Loop

/-!
# New data outside a recovery, and the start of a recovery, in Rust
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec TcpSpec

/-- What a function that sends has done: the state and the segments of the specification, after those that `out` had. -/
structure Did (spec : Sender × List Segment) (tm : Option ℕ) (out : alloc.vec.Vec sack.Segment) (g : Gen) (b : Board)
    (out' : alloc.vec.Vec sack.Segment) : Prop where
  rep : Rep g b tm
  eq : spec = (senderOf g b tm, (segmentsOf out').drop out.length)
  keep : (segmentsOf out').take out.length = segmentsOf out
  le : out.length ≤ out'.length

theorem segmentsOf_length (out : alloc.vec.Vec sack.Segment) : (segmentsOf out).length = out.length := by
  simp [segmentsOf, alloc.vec.Vec.length]

theorem Did.whole {spec : Sender × List Segment} {tm : Option ℕ} {out out' : alloc.vec.Vec sack.Segment} {g : Gen} {b : Board}
    (d : Did spec tm out g b out') : segmentsOf out' = segmentsOf out ++ spec.2 := by
  conv_lhs => rw [← List.take_append_drop out.length (segmentsOf out'), d.keep]
  rw [d.eq]

theorem Did.of_whole {spec : Sender × List Segment} {tm : Option ℕ} {out out' : alloc.vec.Vec sack.Segment} {g : Gen} {b : Board}
    (r : Rep g b tm) (e : spec.1 = senderOf g b tm) (w : segmentsOf out' = segmentsOf out ++ spec.2) : Did spec tm out g b out' := by
  have l := segmentsOf_length out
  refine ⟨r, ?_, by rw [w, ← l, List.take_left], ?_⟩
  · rw [w, ← l, List.drop_left, ← e]
  · rw [← segmentsOf_length out', w, ← l, List.length_append]; omega

theorem Did.nothing {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (out : alloc.vec.Vec sack.Segment) :
    Did (senderOf g b tm, []) tm out g b out := .of_whole r rfl (by simp)

/-! ## New data -/

theorem fill_loop_spec (total mss : U64) (cubic : Bool) (pos : 0 < mss.val) :
    ∀ (n : ℕ) (start room : U64) (out : alloc.vec.Vec sack.Segment), start.val ≤ total.val → total.val - start.val ≤ n →
      out.length + (total.val - start.val) ≤ Usize.max →
      ∃ e out', sack.fill_loop total start out mss cubic room = ok (e, out') ∧
        e.val = start.val + (Sender.lengths cubic mss.val n (total.val - start.val) room.val).sum ∧
        segmentsOf out' = segmentsOf out ++ Sender.cut start.val (Sender.lengths cubic mss.val n (total.val - start.val) room.val) ∧
        out'.length + (total.val - e.val) ≤ out.length + (total.val - start.val) := by
  intro n
  induction n with
  | zero =>
    intro start room out le fuel _
    have no : ¬ start < total := fun h => by have : start.val < total.val := h; omega
    refine ⟨start, out, ?_, by simp [Sender.lengths], by simp [Sender.lengths, Sender.cut], le_rfl⟩
    rw [sack.fill_loop.eq_def]
    by_cases c : room > 0#u64 <;> simp only [c, no, ↓reduceIte]
  | succ n ih =>
    intro start room out le fuel space
    have zero : (0#u64).val = 0 := rfl
    have stop : TcpHost.amount cubic mss.val (total.val - start.val) room.val = 0 → sack.fill_loop total start out mss cubic room = ok (start, out) →
        ∃ e out', sack.fill_loop total start out mss cubic room = ok (e, out') ∧
        e.val = start.val + (Sender.lengths cubic mss.val (n + 1) (total.val - start.val) room.val).sum ∧
        segmentsOf out' = segmentsOf out ++ Sender.cut start.val (Sender.lengths cubic mss.val (n + 1) (total.val - start.val) room.val) ∧
        out'.length + (total.val - e.val) ≤ out.length + (total.val - start.val) := fun a run =>
      ⟨start, out, run, by simp [Sender.lengths, a], by simp [Sender.lengths, a, Sender.cut], le_rfl⟩
    by_cases c : room > 0#u64
    swap
    · have c' : room.val = 0 := by have : ¬ 0 < room.val := c; omega
      exact stop (by simp only [TcpHost.amount]; split_ifs <;> omega) (by rw [sack.fill_loop.eq_def]; simp only [c, ↓reduceIte])
    have c' : 0 < room.val := c
    by_cases d : start < total
    swap
    · have d' : total.val - start.val = 0 := by have : ¬ start.val < total.val := d; omega
      exact stop (by simp only [TcpHost.amount]; split_ifs <;> omega) (by rw [sack.fill_loop.eq_def]; simp only [c, d, ↓reduceIte])
    have d' : start.val < total.val := d
    obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := total) (y := start) le)
    have wv : (core.cmp.impls.OrdU64.min mss i).val = min mss.val i.val := core.cmp.impls.OrdU64.min_val _ _
    by_cases w : cubic = true ∧ room < core.cmp.impls.OrdU64.min mss i
    · obtain ⟨rfl, w⟩ := w
      have w' : room.val < (core.cmp.impls.OrdU64.min mss i).val := w
      exact stop (by simp only [TcpHost.amount]; split_ifs <;> simp_all)
        (by rw [sack.fill_loop.eq_def]; simp only [c, d, ↓reduceIte, hi, bind_ok, lift, w])
    -- a segment
    have sv : (core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room).val = min (min mss.val i.val) room.val := by
      rw [core.cmp.impls.OrdU64.min_val, wv]
    generalize hz : core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room = z at sv
    obtain ⟨i2, h2, v2⟩ := success (U64.add_spec (x := start) (y := z) (by scalar_tac))
    obtain ⟨r1, hr, rv⟩ := success (U64.sub_spec (x := room) (y := z) (by omega))
    obtain ⟨o1, ho, ov⟩ := success (alloc.vec.Vec.push_spec out ⟨start, z, false⟩ (by have : out.val.length = out.length := rfl; omega))
    have len : o1.length = out.length + 1 := by simp [alloc.vec.Vec.length, ov]
    have split : segmentsOf o1 = segmentsOf out ++ [⟨start.val, z.val, false⟩] := by simp [segmentsOf, ov, segmentOf]
    have am : TcpHost.amount cubic mss.val (total.val - start.val) room.val = z.val := by
      have w' : ¬ (cubic = true ∧ room.val < min mss.val i.val) := fun h => w ⟨h.1, show room.val < _ by rw [wv]; exact h.2⟩
      simp only [TcpHost.amount]
      split_ifs <;> simp_all
    obtain ⟨e, o2, run, ev, segs, budget⟩ := ih i2 r1 o1 (by omega) (by omega) (by omega)
    have l1 : total.val - start.val - z.val = total.val - i2.val := by omega
    have l2 : room.val - z.val = r1.val := by omega
    refine ⟨e, o2, ?_, ?_, ?_, by omega⟩
    · rw [sack.fill_loop.eq_def]
      cases cubic with
      | false => simp only [c, d, ↓reduceIte, hi, bind_ok, lift, hz, h2, hr, ho, run, Bool.false_eq_true]
      | true =>
        have w' : ¬ room < core.cmp.impls.OrdU64.min mss i := fun h => w ⟨rfl, h⟩
        simp only [c, d, ↓reduceIte, hi, bind_ok, lift, hz, h2, hr, ho, run, w']
    · rw [Sender.lengths]
      simp only [am, show z.val ≠ 0 by omega, ↓reduceIte, List.sum_cons, l1, l2]
      omega
    · rw [segs, split, Sender.lengths]
      simp only [am, show z.val ≠ 0 by omega, ↓reduceIte, l1, l2, Sender.cut, List.append_assoc, List.singleton_append]
      rw [show i2.val = start.val + z.val from v2]

theorem fill_eq (g : Gen) (out : alloc.vec.Vec sack.Segment) :
    sack.fill g out = Std.bind (g.next_sequence - g.highest_ack) fun f =>
      Std.bind (tcp.TcpCongestionControl.cwnd_bytes g.control g.mss_bytes) fun w =>
        Std.bind (sack.fill_loop g.total_bytes g.next_sequence out g.mss_bytes (controlOf g.control).isCubic (core.num.U64.saturating_sub w f)) fun r =>
          Std.bind (r.1 - g.highest_ack) fun flight =>
            ok ({ g with next_sequence := r.1, bytes_in_flight := flight }, r.2) := by
  obtain ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o, control⟩ := g
  cases control <;> simp only [sack.fill, bind_ok, lift] <;> rfl

/-- **New data outside a recovery.** -/
theorem fill_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (out : alloc.vec.Vec sack.Segment)
    (room : out.length + (senderOf g b tm).left ≤ Usize.max) :
    ∃ g' out', sack.fill g out = ok (g', out') ∧ Did (senderOf g b tm).fill tm out g' b out' ∧
      out'.length + (senderOf g' b tm).left ≤ out.length + (senderOf g b tm).left ∧
      g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val := by
  obtain ⟨w, hw, wv⟩ := Controller.window g.control g.mss_bytes r.ready
  have sm : g.mss_bytes.val = (senderOf g b tm).smss := r.mss
  have un : g.highest_ack.val ≤ g.next_sequence.val := r.sound.una
  have nt : g.next_sequence.val ≤ g.total_bytes.val := r.sound.nxt
  obtain ⟨f, hf, fv⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) un)
  have left : (senderOf g b tm).left = (g.total_bytes.val - g.next_sequence.val) + (g.total_bytes.val - max b.high_rxt.val g.highest_ack.val) +
      if b.rescue.val < g.highest_ack.val then 1 else 0 := rfl
  obtain ⟨e, out', run, ev, segs, budget⟩ := fill_loop_spec g.total_bytes g.mss_bytes (senderOf g b tm).control.isCubic (sm ▸ r.sound.smss)
    (g.total_bytes.val - g.next_sequence.val) g.next_sequence (core.num.U64.saturating_sub w f) out nt le_rfl (by omega)
  have rv : (core.num.U64.saturating_sub w f).val = (senderOf g b tm).control.window - ((senderOf g b tm).nxt - (senderOf g b tm).una) := by
    rw [sat_sub_val, wv, fv.1]; rfl
  rw [rv, sm] at ev segs
  have grown : g.next_sequence.val ≤ e.val := by omega
  obtain ⟨flight, hflight, value⟩ := success (U64.sub_spec (x := e) (y := g.highest_ack) (un.trans grown))
  let g' := { g with next_sequence := e, bytes_in_flight := flight }
  have go : sack.fill g out = ok (g', out') := by
    rw [fill_eq, hf, bind_ok, hw, bind_ok]
    refine (congrArg (fun m => Std.bind m _) run).trans ?_
    rw [bind_ok, hflight, bind_ok]
  have eq : (senderOf g b tm).fill.1 = senderOf g' b tm := by
    show ({ senderOf g b tm with nxt := _ } : Sender) = { senderOf g b tm with nxt := e.val }
    rw [ev]; rfl
  have keeps := Sender.fill_keeps r.sound
  have m : (senderOf g' b tm).mode = (senderOf g b tm).mode := Sender.mode_congr rfl rfl
  refine ⟨g', out', go, .of_whole ⟨r.good, eq ▸ keeps.1, r.ready, r.mss, r.room, ?_⟩ eq segs, ?_, value.1⟩
  · rw [m, r.again]
    split_ifs with o
    · rfl
    · exact (bare_beyond (r.sound.high o) grown un).symm
  · have left' : (senderOf g' b tm).left = (g.total_bytes.val - e.val) + (g.total_bytes.val - max b.high_rxt.val g.highest_ack.val) +
      if b.rescue.val < g.highest_ack.val then 1 else 0 := rfl
    omega

/-! ## The start of a recovery -/

theorem all_sacked {s : Sender} (h : s.Sound) {start : ℕ} (e : s.unsacked start = none) {x : ℕ} (l : s.una ≤ x) (l' : start ≤ x) (u : x < s.nxt) :
    isSacked s.sacked x := by
  by_contra free
  obtain ⟨q, hq, a, c⟩ := exists_hole h.asc l u free
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp e) q hq
  simp at this; omega

theorem left_le (s : Sender) : s.left ≤ 2 * s.total + 1 := by unfold Sender.left; split_ifs <;> omega

/-- The first segment of step (4). -/
def firstOf (b : Board) (una nxt mss : U64) : Option sack.Range → Result (Board × sack.Segment)
  | none => Std.bind (sack.SackSender.resend { b with again := 0#u64 } ⟨una, nxt⟩ mss) fun r => ok ({ r.2 with again := 0#u64 }, r.1)
  | some h => Std.bind (sack.SackSender.resend { b with again := 0#u64 } h mss) fun r => ok (r.2, r.1)

theorem enter_run (b : Board) (g : Gen) (out : alloc.vec.Vec sack.Segment) :
    sack.SackSender.enter b g out = Std.bind (g.next_sequence - g.highest_ack) fun i =>
      Std.bind (tcp.TcpCongestionControl.cwnd_bytes g.control g.mss_bytes) fun w =>
      Std.bind (sack.enter_recovery g.control (core.cmp.impls.OrdU64.min (core.num.U64.saturating_sub i b.limited) w) g.next_sequence (g.highest_ack < b.marked)) fun c =>
        Std.bind (sack.SackSender.hole_from b g.highest_ack g.next_sequence) fun o =>
          Std.bind (firstOf b g.highest_ack g.next_sequence g.mss_bytes o) fun r =>
            Std.bind (alloc.vec.Vec.push out r.2) fun out =>
              sack.SackSender.transmit { r.1 with rescue := r.1.high_rxt } { g with control := c } .Recovery g.next_sequence out := by
  simp only [sack.SackSender.enter, bind_ok, lift]
  congr

/-- **Step (4) in Rust.** -/
theorem enter_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (outstanding : g.highest_ack.val < g.next_sequence.val)
    (out : alloc.vec.Vec sack.Segment) (room : out.length + 2 * g.total_bytes.val + 2 ≤ Usize.max) :
    ∃ b' g' out', sack.SackSender.enter b g out = ok (b', g', out') ∧ Did (senderOf g b tm).enter tm out g' b' out' := by
  have sm : g.mss_bytes.val = (senderOf g b tm).smss := r.mss
  obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) outstanding.le)
  obtain ⟨w, hw, wv⟩ := Controller.window g.control g.mss_bytes r.ready
  obtain ⟨c, hc, cv⟩ := enter_recovery_spec g.control (core.cmp.impls.OrdU64.min (core.num.U64.saturating_sub i b.limited) w) g.next_sequence
    (g.highest_ack < b.marked) r.ready
  have cv : controlOf c = (senderOf g b tm).entered.control := by
    rw [cv, core.cmp.impls.OrdU64.min_val, wv, enter_min, sat_sub_val, iv.1]; rfl
  obtain ⟨o, ho, ov⟩ := hole_from_spec r.stands g.highest_ack le_rfl
  have ov : o.map pair = (senderOf g b tm).unsacked g.highest_ack.val := ov
  have bd := Sender.first_bounds r.sound outstanding
  -- the first segment
  obtain ⟨b1, x, hb, hx, high, count, rest⟩ : ∃ (b1 : Board) (x : sack.Segment),
      firstOf b g.highest_ack g.next_sequence g.mss_bytes o = ok (b1, x) ∧
      segmentOf x = ⟨((senderOf g b tm).upTo (((senderOf g b tm).unsacked g.highest_ack.val).getD (g.highest_ack.val, g.next_sequence.val))).1,
        ((senderOf g b tm).upTo (((senderOf g b tm).unsacked g.highest_ack.val).getD (g.highest_ack.val, g.next_sequence.val))).2 -
          ((senderOf g b tm).upTo (((senderOf g b tm).unsacked g.highest_ack.val).getD (g.highest_ack.val, g.next_sequence.val))).1, true⟩ ∧
      b1.high_rxt.val = ((senderOf g b tm).upTo (((senderOf g b tm).unsacked g.highest_ack.val).getD (g.highest_ack.val, g.next_sequence.val))).2 ∧
      b1.again.val = bare b1.high_rxt.val (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val ∧
      b1 = { b with again := b1.again, high_rxt := b1.high_rxt } := by
    have zero : (0#u64).val = 0 := rfl
    cases o with
    | none =>
      have none' : (senderOf g b tm).unsacked g.highest_ack.val = none := ov.symm
      rw [none']
      obtain ⟨z, e, a, run, zv, ev, av⟩ := resend_run { b with again := 0#u64 } ⟨g.highest_ack, g.next_sequence⟩ g.mss_bytes outstanding.le (by
        simp only [zero]; scalar_tac)
      refine ⟨{ b with again := 0#u64, high_rxt := e }, _, by rw [firstOf, run, bind_ok], ?_, ?_, ?_, rfl⟩
      · simp only [segmentOf, Sender.upTo, ← sm, Option.getD_none, Segment.mk.injEq, true_and, and_true]
        simp only at zv; omega
      · simp only [Sender.upTo, ← sm, Option.getD_none]; exact ev
      · show 0 = bare e.val _ _ _
        have hi' : e.val ≤ g.next_sequence.val := by simp only at ev; omega
        have lo' : g.highest_ack.val ≤ e.val := by simp only at ev; omega
        have cov : ∀ x, g.highest_ack.val ≤ x → g.highest_ack.val ≤ x → x < e.val → isSacked (Ring.view b.ranges) x := fun x l _ u =>
          all_sacked r.sound none' l l (show x < g.next_sequence.val by omega)
        rw [bare_over lo' cov, bare_above le_rfl]
    | some h =>
      have some' : (senderOf g b tm).unsacked g.highest_ack.val = some (pair h) := ov.symm
      have ub := Sender.unsacked_bounds r.sound some'
      simp only [pair, senderOf] at ub
      rw [some']
      obtain ⟨z, e, a, run, zv, ev, av⟩ := resend_run { b with again := 0#u64 } h g.mss_bytes ub.2.2.1.le (by simp only [zero]; scalar_tac)
      refine ⟨{ b with again := a, high_rxt := e }, _, by rw [firstOf, run, bind_ok], ?_, ?_, ?_, rfl⟩
      · simp only [segmentOf, Sender.upTo, ← sm, Option.getD_some, pair, Segment.mk.injEq, true_and, and_true]; omega
      · simp only [Sender.upTo, ← sm, Option.getD_some, pair]; exact ev
      · show a.val = bare e.val _ _ _
        rw [bare_raise (l := h.start.val) (m := e.val) ub.1 (by omega) (by omega) (fun x l u => ub.2.2.2.2.1 x l (by omega)),
          bare_over (l := g.highest_ack.val) ub.1 (fun x l _ u => ub.2.2.2.2.2 x l l u), bare_above le_rfl, av]
        simp only [zero]; omega
  obtain ⟨o1, hp, pv⟩ := success (alloc.vec.Vec.push_spec out x (by have : out.val.length = out.length := rfl; omega))
  have len : o1.length = out.length + 1 := by simp [alloc.vec.Vec.length, pv]
  have en : senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm = (senderOf g b tm).entered := by
    rw [rest]
    unfold Sender.entered
    unfold senderOf at high ⊢
    simp only [cv]
    simp only [high]
    rfl
  have so := Sender.entered_sound r.sound outstanding
  have ph := (Sender.enter_control (senderOf g b tm).control ((senderOf g b tm).nxt - (senderOf g b tm).una - (senderOf g b tm).limited) (senderOf g b tm).nxt
    (decide ((senderOf g b tm).una < (senderOf g b tm).marked)))
  have inRec : (senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm).control.phase = .recovery := by rw [en]; exact ph.1
  have busy : (senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm).mode ≠ .ordinary := by
    rw [Sender.mode_recovery.mpr inRec]; simp
  have view : Ring.view b1.ranges = Ring.view b.ranges := by rw [rest]
  have rep : Rep { g with control := c } { b1 with rescue := b1.high_rxt } tm := by
    refine ⟨by show Ring.Good b1.ranges; rw [rest]; exact r.good, en ▸ so, ?_, ?_, r.room, ?_⟩
    · show Ready (controlOf c); rw [cv]; exact enter_ready r.ready _ _ _
    · show g.mss_bytes.val = (controlOf c).smss; rw [cv, sm]; exact ph.2.2.symm
    · rw [ite_eq_right busy]
      show b1.again.val = bare b1.high_rxt.val (Ring.view b1.ranges) _ _
      rw [view]; exact count
  obtain ⟨b2, g2, o2, run, rep2, eq, keep, le, -⟩ := transmit_spec rep .Recovery g.next_sequence ⟨inRec, by rw [en]; exact ph.2.1.symm⟩ (fun _ => busy) o1 (by
    have := left_le (senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm)
    have t : (senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm).total = g.total_bytes.val := rfl
    omega)
  have d : Did (startOf .Recovery (senderOf { g with control := c } { b1 with rescue := b1.high_rxt } tm)) tm o1 g2 b2 o2 := ⟨rep2, eq, keep, le⟩
  refine ⟨b2, g2, o2, ?_, .of_whole rep2 ?_ ?_⟩
  · rw [enter_run, hi, bind_ok, hw, bind_ok, hc, bind_ok, ho, bind_ok, hb, bind_ok, hp, bind_ok]
    exact run
  · rw [Sender.enter_eq, ← en]
    show (startOf .Recovery _).1 = _
    rw [eq]
  · rw [d.whole, Sender.enter_eq, ← en]
    have : segmentsOf o1 = segmentsOf out ++ [segmentOf x] := by simp [segmentsOf, pv]
    rw [this, hx, List.append_assoc]; rfl

end SackProof
