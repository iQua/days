import Proof.Sack.Fill

/-!
# An ACK and a timeout in Rust

* `on_ack_refines`: `sack::on_ack` is `Sender.onAck`.
* `on_timeout_refines`: `sack::on_timeout` is `Sender.onTimeout`.
* `new_refines`: the state before the first segment, and `fill` is what the start sends.

The caller keeps the timer. `timerAfter` says what a `TimerAction` asks for.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec TcpSpec
open TcpProof (phaseOf)

theorem word_val : word = 18446744073709551615 := rfl
theorem maxRto_val : maxRto = 60000000000 := rfl

-- A comparison of whole states must not evaluate the window limit.
attribute [local irreducible] maxWindow seg word

def modeOf : sack.Mode → Mode
  | .Ordinary => .ordinary
  | .Recovery => .recovery
  | .AfterTimeout => .afterTimeout

theorem mode_spec (g : Gen) (b : Board) (tm : Option ℕ) : ∃ m, sack.mode g = ok m ∧ modeOf m = (senderOf g b tm).mode := by
  obtain ⟨p, hp, pv⟩ := phase_spec g.control
  obtain ⟨r, hr, rv⟩ := recover_spec g.control
  have flag := recovery_iff p
  have run : sack.mode g = if phaseOf p = .recovery then ok .Recovery else if g.highest_ack < r then ok .AfterTimeout else ok .Ordinary := by
    simp only [sack.mode, hp, bind_ok]
    refine (congrArg (fun m => Std.bind m _) flag).trans ?_
    rw [bind_ok]
    by_cases c : phaseOf p = .recovery
    · simp only [c, decide_true, ↓reduceIte]
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, hr, bind_ok]
  rw [run]
  unfold Sender.mode
  rw [show (senderOf g b tm).control = controlOf g.control from rfl, ← pv, ← rv]
  by_cases c : phaseOf p = .recovery
  · exact ⟨.Recovery, by simp only [c, ↓reduceIte], by simp only [c, ↓reduceIte]; rfl⟩
  · by_cases d : g.highest_ack < r
    · have d' : (senderOf g b tm).una < r.val := d
      exact ⟨.AfterTimeout, by simp only [c, d, ↓reduceIte], by simp only [c, d', ↓reduceIte]; rfl⟩
    · have d' : ¬ (senderOf g b tm).una < r.val := d
      exact ⟨.Ordinary, by simp only [c, d, ↓reduceIte], by simp only [c, d', ↓reduceIte]; rfl⟩

/-- The timer is not part of what the two hold. -/
theorem Rep.timer {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (tm' : Option ℕ) : Rep g b tm' :=
  ⟨r.good, ⟨r.sound.una, r.sound.nxt, r.sound.board, r.sound.limited, r.sound.smss, r.sound.point, r.sound.high, r.sound.below⟩, r.ready, r.mss,
    r.room, r.again⟩

/-- `settle` writes only the copies of values of the controller. -/
theorem settle_spec (g : Gen) (le : g.highest_ack.val ≤ g.next_sequence.val) : ∃ i j k, sack.settle g =
    ok { g with bytes_in_flight := i, duplicate_acks := j, recovery_high_sequence := k } := by
  obtain ⟨i, hi, -⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) le)
  obtain ⟨j, hj, -⟩ := dup_spec g.control
  obtain ⟨k, hk, -⟩ := recover_spec g.control
  exact ⟨i, j, k, by simp only [sack.settle, hi, hj, hk, bind_ok]⟩

theorem sends_spec (una : U64) (out : Slice sack.Segment) : ∀ (n : ℕ) (i : Usize), out.val.length - i.val ≤ n →
    sack.sends_loop out una i = ok ((out.val.drop i.val).any fun x => x.start.val == una.val) := by
  intro n
  induction n with
  | zero =>
    intro i fuel
    have no : ¬ i < Slice.len out := fun h => by have : i.val < (Slice.len out).val := h; simp at this; omega
    rw [sack.sends_loop.eq_def]
    simp only [no, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i fuel
    rw [sack.sends_loop.eq_def]
    by_cases c : i < Slice.len out
    · have c' : i.val < out.val.length := by have : i.val < (Slice.len out).val := c; simpa using this
      obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec out i (by simpa using c'))
      have one : (1#usize).val = 1 := rfl
      obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by have := out.property; omega))
      have get : out.val[i.val] = x := by rw [xv]
      rw [List.drop_eq_getElem_cons c', get, List.any_cons]
      simp only [c, ↓reduceIte, hx, bind_ok]
      by_cases d : x.start = una
      · simp [d]
      · have d' : ¬ x.start.val = una.val := fun h => d (UScalar.eq_of_val_eq h)
        simp only [d, ↓reduceIte, hj, bind_ok]
        rw [ih j (by omega), jv, one]
        simp [d']
    · have c' : ¬ i.val < out.val.length := fun h => c (show i.val < (Slice.len out).val by simpa using h)
      simp only [c, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-! ## The first part of an ACK -/

/-- The ACK that a packet carries. Its size has no effect on the sender. -/
def ackOf (a : sack.SackAck) : Ack := ⟨a.edge.val, blocksOf a.blocks, a.echoed_sent_time_ns.val, a.ece, 0⟩

/-- **The window moves.** -/
theorem advance_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (m : sack.Mode) (recover : U64) (ack : sack.SackAck)
    (edge now : U64) (hm : modeOf m = (senderOf g b tm).mode) (hr : recover.val = (senderOf g b tm).control.recover)
    (lt : g.highest_ack.val < edge.val) (le : edge.val ≤ g.next_sequence.val) :
    ∃ g' k, sack.advance g b m recover ack edge now = ok (g', { b with marked := k, limited := 0#u64 }) ∧
      senderOf g' { b with marked := k, limited := 0#u64 } tm = (senderOf g b tm).advance (ackOf ack) edge.val now.val ∧
      Ready (controlOf g'.control) ∧ g'.mss_bytes = g.mss_bytes ∧ g'.next_sequence = g.next_sequence ∧ g'.total_bytes = g.total_bytes ∧
      g'.highest_ack = edge := by
  obtain ⟨bytes, hb, bv⟩ := success (U64.sub_spec (x := edge) (y := g.highest_ack) lt.le)
  obtain ⟨flight, hf, fv⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) r.sound.una)
  have one : (1#u64).val = 1 := rfl
  have sv : (core.cmp.impls.OrdU64.max (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) 1#u64).val =
      max (now.val - ack.echoed_sent_time_ns.val) 1 := by rw [core.cmp.impls.OrdU64.max_val, sat_sub_val, one]
  generalize hs : core.cmp.impls.OrdU64.max (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) 1#u64 = sample at sv
  obtain ⟨rto, s, v, he, ev, rv⟩ := Controller.estimate g.srtt_ns g.rtt_var_ns sample
  have hcut := cuts_at_marks_spec g.control bytes edge g.next_sequence.val ack.ece
  have sum : edge.val + (flight.val - bytes.val) = g.next_sequence.val := by omega
  have word' : g.next_sequence.val ≤ word := by
    have := g.next_sequence.hBounds
    have w : word = 2 ^ 64 - 1 := by simp only [word]
    rw [w]; scalar_tac
  -- the controller
  obtain ⟨w, c, hw, hc, ctl⟩ : ∃ w c, sack.own_window g.control = ok w ∧
      tcp.TcpCongestionControl.on_ack g.control bytes now sample flight edge ack.ece = ok c ∧
      (((senderOf g b tm).mode = .recovery ∧ edge.val < (senderOf g b tm).control.recover → ∃ q, sack.set_window c w = ok q ∧
          controlOf q = (controlOf g.control).partialAck bytes.val edge.val g.next_sequence.val sample.val ack.ece ∧ Ready (controlOf q)) ∧
        (¬ ((senderOf g b tm).mode = .recovery ∧ edge.val < (senderOf g b tm).control.recover) →
          controlOf c = (controlOf g.control).newAck bytes.val edge.val g.next_sequence.val now.val sample.val ack.ece ∧ Ready (controlOf c))) := by
    by_cases p : (senderOf g b tm).mode = .recovery ∧ edge.val < (senderOf g b tm).control.recover
    · obtain ⟨c, q, w, h1, h2, h3, h4, h5⟩ := partial_spec g.control bytes now sample flight edge ack.ece r.ready (Sender.mode_recovery.mp p.1) p.2
        (by rw [sum]; exact word')
      rw [sum] at h4
      exact ⟨w, c, h2, h1, fun _ => ⟨q, h3, h4, h5⟩, fun n => absurd p n⟩
    · obtain ⟨c, h1, h2, h3⟩ := Controller.grow g.control bytes now sample flight edge ack.ece r.ready
      have st : sat (edge.val + (flight.val - bytes.val)) = g.next_sequence.val := by rw [sum]; simp only [sat]; omega
      rw [st] at h2
      obtain ⟨w, hw⟩ : ∃ w, sack.own_window g.control = ok w := by cases g.control <;> exact ⟨_, rfl⟩
      exact ⟨w, c, hw, h1, fun n => absurd n p, fun _ => ⟨h2, h3⟩⟩
  -- the whole function
  have marks : (if (controlOf g.control).cutsAtMarks bytes.val edge.val g.next_sequence.val ack.ece = true then ok ({ b with marked := g.next_sequence } : Board) else ok b) =
      ok { b with marked := if (controlOf g.control).cutsAtMarks bytes.val edge.val g.next_sequence.val ack.ece = true then g.next_sequence else b.marked } := by
    split_ifs <;> rfl
  have same : ∀ q, controlOf q = ((senderOf g b tm).advance (ackOf ack) edge.val now.val).control →
      senderOf { g with highest_ack := edge, srtt_ns := s, rtt_var_ns := v, rto_ns := rto, control := q }
        { b with marked := if (controlOf g.control).cutsAtMarks bytes.val edge.val g.next_sequence.val ack.ece = true then g.next_sequence else b.marked,
                 limited := 0#u64 } tm = (senderOf g b tm).advance (ackOf ack) edge.val now.val := by
    intro q hq
    have e1 : ((senderOf g b tm).advance (ackOf ack) edge.val now.val).est = ⟨s.val, v.val⟩ := by rw [ev, sv]; rfl
    have e2 : ((senderOf g b tm).advance (ackOf ack) edge.val now.val).rto = rto.val := by rw [rv, sv]; rfl
    have e3 : ((senderOf g b tm).advance (ackOf ack) edge.val now.val).marked =
        (if (controlOf g.control).cutsAtMarks bytes.val edge.val g.next_sequence.val ack.ece = true then g.next_sequence else b.marked).val := by
      rw [bv.1, apply_ite UScalar.val]; rfl
    have shape : (senderOf g b tm).advance (ackOf ack) edge.val now.val =
        { total := g.total_bytes.val, una := edge.val, nxt := g.next_sequence.val, sacked := Ring.view b.ranges, highRxt := b.high_rxt.val,
          rescue := b.rescue.val, limited := 0, byTimer := b.by_timer.val,
          marked := ((senderOf g b tm).advance (ackOf ack) edge.val now.val).marked,
          control := ((senderOf g b tm).advance (ackOf ack) edge.val now.val).control,
          est := ((senderOf g b tm).advance (ackOf ack) edge.val now.val).est,
          rto := ((senderOf g b tm).advance (ackOf ack) edge.val now.val).rto, timer := tm } := rfl
    rw [shape, e1, e2, e3, ← hq]; rfl
  have run : sack.advance g b m recover ack edge now =
      Std.bind (if modeOf m = .recovery ∧ edge.val < recover.val then sack.set_window c w else ok c) fun q =>
        ok ({ g with highest_ack := edge, srtt_ns := s, rtt_var_ns := v, rto_ns := rto, control := q },
          { b with marked := if (controlOf g.control).cutsAtMarks bytes.val edge.val g.next_sequence.val ack.ece = true then g.next_sequence else b.marked,
                   limited := 0#u64 }) := by
    simp only [sack.advance, hb, hf, bind_ok, lift, hs, he]
    change Std.bind (sack.cuts_at_marks g.control bytes edge ack.ece) _ = _
    rw [hcut, bind_ok]
    rw [marks, bind_ok]
    simp only [hw, hc, bind_ok]
    cases m with
    | Recovery =>
      by_cases d : edge < recover
      · have d' : edge.val < recover.val := d
        simp only [bind_ok, ↓reduceIte, d, d', modeOf, and_self]
      · have d' : ¬ edge.val < recover.val := d
        simp only [bind_ok, ↓reduceIte, d, d', modeOf, and_false]
    | Ordinary => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, modeOf]
    | AfterTimeout => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, modeOf]
  rw [hm, hr] at run
  rw [run]
  by_cases p : (senderOf g b tm).mode = .recovery ∧ edge.val < (senderOf g b tm).control.recover
  · obtain ⟨q, hq, qv, ready⟩ := ctl.1 p
    refine ⟨_, _, by rw [ite_eq_left p, hq, bind_ok], same q ?_, ready, rfl, rfl, rfl, rfl⟩
    rw [qv, bv.1, sv]; exact (ite_eq_left p).symm
  · obtain ⟨qv, ready⟩ := ctl.2 p
    refine ⟨_, _, by rw [ite_eq_right p, bind_ok], same c ?_, ready, rfl, rfl, rfl, rfl⟩
    rw [qv, bv.1, sv]; exact (ite_eq_right p).symm

/-- The test of a flow without loss. -/
def quietOf (b : Board) (x : sack.SackBlocks) : Result (Board × Bool) :=
  if x.count = 0#usize
  then
    do
    let e ← sack.ring.RangeRing.is_empty b.ranges
    let q ← if e then ok (b.again = 0#u64) else ok false
    ok (b, q)
  else ok (b, false)

theorem quiet_spec (b : Board) (x : sack.SackBlocks) :
    quietOf b x = ok (b, decide (x.count = 0#usize ∧ b.ranges.len = 0#usize ∧ b.again = 0#u64)) := by
  unfold quietOf
  by_cases c : x.count = 0#usize
  · by_cases d : b.ranges.len = 0#usize
    · simp only [c, d, sack.ring.RangeRing.is_empty, bind_ok, ↓reduceIte, decide_true, true_and]
    · simp only [c, d, sack.ring.RangeRing.is_empty, bind_ok, ↓reduceIte, decide_false, Bool.false_eq_true, false_and, and_false]
  · simp only [c, ↓reduceIte, false_and, decide_false]

/-- **The scoreboard takes the blocks.** The quiet case leaves out work, not a rule. -/
theorem note_spec {b : Board} {old una nxt : U64} {rs : List Range} (st : Stands b old.val nxt.val rs) (le : old.val ≤ una.val)
    (le' : una.val ≤ nxt.val) (x : sack.SackBlocks) :
    ∃ n q a, (if decide (x.count = 0#usize ∧ b.ranges.len = 0#usize ∧ b.again = 0#u64) = true then ok (b, false) else
        Std.bind (sack.SackSender.update b old una nxt x) fun r => ok (r.2, r.1)) = ok (({ b with ranges := q, again := a } : Board), n) ∧
      Stands { b with ranges := q, again := a } una.val nxt.val (update una.val nxt.val rs (blocksOf x)) ∧
      a.val = b.again.val - (bare b.high_rxt.val rs old.val nxt.val -
        bare b.high_rxt.val (update una.val nxt.val rs (blocksOf x)) una.val nxt.val) ∧
      bare b.high_rxt.val (update una.val nxt.val rs (blocksOf x)) una.val nxt.val ≤ bare b.high_rxt.val rs old.val nxt.val ∧
      n = decide (octets (beyond una.val rs) < octets (update una.val nxt.val rs (blocksOf x))) := by
  by_cases c : x.count = 0#usize ∧ b.ranges.len = 0#usize ∧ b.again = 0#u64
  · obtain ⟨c1, c2, c3⟩ := c
    have none' : rs = [] := List.length_eq_zero_iff.mp (by rw [← st.len, c2]; rfl)
    have no : blocksOf x = [] := by rw [blocksOf, c1]; rfl
    have up : update una.val nxt.val rs (blocksOf x) = [] := by rw [no, none']; rfl
    refine ⟨false, b.ranges, b.again, by rw [ite_eq_left (by simp [c1, c2, c3])], ?_, ?_, ?_, ?_⟩
    · rw [up]
      exact ⟨st.good, by rw [← none']; exact st.view, .nil _ _, le', st.word, by have := st.room; omega⟩
    · rw [c3]; simp
    · rw [up, none', bare_split b.high_rxt.val [] le le']; omega
    · rw [up, none']; simp [beyond, octets]
  · obtain ⟨n, q, a, run, h1, h2, h3, h4⟩ := update_spec st le le' x
    refine ⟨n, q, a, by rw [ite_eq_right (by simpa using c), run, bind_ok], h1, h2, h3, ?_⟩
    rw [Bool.eq_iff_iff, h4, decide_eq_true_iff]

/-! ## What an ACK sends -/

theorem Did.andThen {s1 s2 : Sender} {l1 l2 : List Segment} {tm : Option ℕ} {out o1 o2 : alloc.vec.Vec sack.Segment} {g1 g2 : Gen} {b1 b2 : Board}
    (d : Did (s1, l1) tm out g1 b1 o1) (e : Did (s2, l2) tm o1 g2 b2 o2) : Did (s2, l1 ++ l2) tm out g2 b2 o2 :=
  .of_whole e.rep (congrArg Prod.fst e.eq) (by rw [e.whole, d.whole, List.append_assoc])

theorem finds_loss_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (lt : g.highest_ack.val < g.next_sequence.val) :
    sack.SackSender.finds_loss b g = ok (decide (dupThresh ≤ (senderOf g b tm).control.dupAcks ∨
      isLost (senderOf g b tm).smss (senderOf g b tm).sacked (senderOf g b tm).una)) := by
  have three : sack.DUP_THRESH.val = 3 := by simp only [sack.DUP_THRESH]; rfl
  obtain ⟨d, hd, dv⟩ := dup_spec g.control
  have dv : d.val = (senderOf g b tm).control.dupAcks := dv
  have lost := is_lost_spec r.stands g.highest_ack g.mss_bytes lt
  rw [show g.mss_bytes.val = (senderOf g b tm).smss from r.mss] at lost
  simp only [sack.SackSender.finds_loss, hd, bind_ok]
  by_cases c : d ≥ sack.DUP_THRESH
  · have c' : dupThresh ≤ (senderOf g b tm).control.dupAcks := by
      rw [← dv]; show 3 ≤ d.val; rw [← three]; exact c
    simp only [c, ↓reduceIte, c', true_or, decide_true]
  · have c' : ¬ dupThresh ≤ (senderOf g b tm).control.dupAcks := by
      rw [← dv]; show ¬ 3 ≤ d.val; rw [← three]; exact c
    simp only [c, ↓reduceIte, c', false_or]
    rw [lost]
    simp only [Bool.decide_eq_true]; rfl

theorem count_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (fresh : Bool) :
    ∃ c, (if fresh = true then Std.bind (sack.count_duplicate g.control) fun c => ok ({ g with control := c } : Gen) else ok g) = ok { g with control := c } ∧
      Rep { g with control := c } b tm ∧
      senderOf { g with control := c } b tm = if fresh = true then { senderOf g b tm with control := (senderOf g b tm).control.countDup } else senderOf g b tm := by
  cases fresh with
  | false => exact ⟨g.control, by simp, r, by simp⟩
  | true =>
    obtain ⟨c, hc, cv⟩ := count_duplicate_spec g.control
    have e : senderOf { g with control := c } b tm = { senderOf g b tm with control := (senderOf g b tm).control.countDup } := by
      rw [show (senderOf g b tm).control = controlOf g.control from rfl, ← cv]; rfl
    have k := Sender.countDup_keeps r.sound
    refine ⟨c, by simp only [↓reduceIte, hc, bind_ok], ⟨r.good, e ▸ k.1, ?_, ?_, r.room, ?_⟩, by simpa using e⟩
    · show Ready (controlOf c); rw [cv]; exact countDup_ready r.ready
    · show g.mss_bytes.val = (controlOf c).smss
      rw [cv, (Sender.countDup_control _).2.2]; exact r.mss
    · rw [e, k.2]; exact r.again

def afterOf (q : sack.Mode) : Result Bool :=
  match q with
  | .Ordinary => ok false
  | .Recovery => ok false
  | .AfterTimeout => ok true

/-- **Steps (1) to (3) and the refill after a timeout, in Rust.** -/
theorem outside_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (advanced fresh : Bool)
    (lt : fresh = true → g.highest_ack.val < g.next_sequence.val) (out : alloc.vec.Vec sack.Segment)
    (room : out.length + 2 * g.total_bytes.val + 3 ≤ Usize.max) {m : Mode} (hm : m ≠ .recovery) :
    ∃ g' b' out', sack.outside_a_recovery g b advanced fresh out = ok (g', b', out') ∧
      Did (Sender.answer m (senderOf g b tm) advanced fresh) tm out g' b' out' := by
  obtain ⟨c, hc, rc, ec⟩ := count_spec r fresh
  obtain ⟨p, hp, pv⟩ := recover_spec c
  obtain ⟨q, hq, qv⟩ := mode_spec { g with control := c } b tm
  have budget := left_le (senderOf { g with control := c } b tm)
  have tot : (senderOf { g with control := c } b tm).total = g.total_bytes.val := rfl
  unfold Sender.answer
  rw [ite_eq_right hm, ← ec]
  simp only []
  have start : sack.outside_a_recovery g b advanced fresh out = Std.bind (afterOf q) fun after =>
    if after then Std.bind (sack.SackSender.transmit b { g with control := c } .AfterTimeout p out) fun r => ok (r.2.1, r.1, r.2.2)
    else if fresh then Std.bind (sack.SackSender.finds_loss b { g with control := c }) fun l =>
        if l then Std.bind (sack.SackSender.enter b { g with control := c } out) fun r => ok (r.2.1, r.1, r.2.2)
        else Std.bind (if advanced then sack.fill { g with control := c } out else ok ({ g with control := c }, out)) fun r =>
          Std.bind (sack.SackSender.transmit b r.1 .Limited p r.2) fun r => ok (r.2.1, r.1, r.2.2)
      else Std.bind (if advanced then sack.fill { g with control := c } out else ok ({ g with control := c }, out)) fun r => ok (r.1, b, r.2) := by
    unfold sack.outside_a_recovery
    refine (congrArg (fun m => Std.bind m _) hc).trans ?_
    rw [bind_ok]
    simp only [hp, hq, bind_ok]
    cases fresh <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [start]
  -- new data, if the ACK moved the window
  obtain ⟨g1, o1, h1, d1, l1⟩ : ∃ g1 o1, (if advanced = true then sack.fill { g with control := c } out else ok ({ g with control := c }, out)) = ok (g1, o1) ∧
      Did (if advanced = true then (senderOf { g with control := c } b tm).fill else (senderOf { g with control := c } b tm, [])) tm out g1 b o1 ∧
      o1.length + (senderOf g1 b tm).left ≤ out.length + (senderOf { g with control := c } b tm).left := by
    cases advanced with
    | true =>
      obtain ⟨g1, o1, run, d, l, -⟩ := fill_spec rc out (by omega)
      exact ⟨g1, o1, run, d, l⟩
    | false => exact ⟨_, _, by simp, by simpa using Did.nothing rc out, le_rfl⟩
  by_cases after : (senderOf { g with control := c } b tm).mode = .afterTimeout
  · have e : q = .AfterTimeout := by rw [after] at qv; cases q <;> simp_all [modeOf]
    subst e
    rw [ite_eq_left after]
    simp only [afterOf, bind_ok, ↓reduceIte]
    obtain ⟨b2, g2, o2, run, rep, eq, keep, le, -⟩ := transmit_spec rc .AfterTimeout p ⟨by rw [after]; simp, pv⟩ (by simp) out (by omega)
    exact ⟨g2, b2, o2, by rw [run, bind_ok], rep, eq, keep, le⟩
  · have e : afterOf q = ok false := by
      cases q with
      | AfterTimeout => exact absurd qv.symm after
      | _ => rfl
    rw [ite_eq_right after, e, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fresh with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨g1, b, o1, by rw [h1, bind_ok], d1⟩
    | true =>
      have lt' := lt rfl
      simp only [↓reduceIte]
      rw [finds_loss_spec rc lt', bind_ok]
      unfold Sender.onDuplicate
      by_cases l : dupThresh ≤ (senderOf { g with control := c } b tm).control.dupAcks ∨
          isLost (senderOf { g with control := c } b tm).smss (senderOf { g with control := c } b tm).sacked (senderOf { g with control := c } b tm).una
      · obtain ⟨b2, g2, o2, run, d⟩ := enter_spec rc lt' out (by show _ + 2 * g.total_bytes.val + 2 ≤ _; omega)
        simp only [l, decide_true, ↓reduceIte]
        exact ⟨g2, b2, o2, by rw [run, bind_ok], d⟩
      · simp only [l, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [h1, bind_ok]
        obtain ⟨b2, g2, o2, run, rep, eq, keep, le, -⟩ := transmit_spec d1.rep .Limited p trivial (by simp) o1 (by omega)
        refine ⟨g2, b2, o2, by simp only [run, bind_ok], ?_⟩
        have first : (if advanced = true then (senderOf { g with control := c } b tm).fill else (senderOf { g with control := c } b tm, [])).1 = senderOf g1 b tm :=
          congrArg Prod.fst d1.eq
        rw [first]
        exact Did.andThen d1 (s2 := (senderOf g1 b tm).limitedTransmit.1) (l2 := (senderOf g1 b tm).limitedTransmit.2) ⟨rep, eq, keep, le⟩

/-! ## The whole ACK -/

/-- The timer after an action. `fresh` is the present time plus the RTO. -/
def timerAfter : sack.TimerAction → ℕ → Option ℕ → Option ℕ
  | .Stop, _, _ => none
  | .Restart, fresh, _ => some fresh
  | .Keep, fresh, old => old <|> some fresh

theorem Did.timer {s : Sender} {l : List Segment} {tm tm' : Option ℕ} {out out' : alloc.vec.Vec sack.Segment} {g : Gen} {b : Board}
    (d : Did (s, l) tm out g b out') (t : Sender) (h : t = { s with timer := tm' }) : Did (t, l) tm' out g b out' := by
  refine .of_whole (d.rep.timer tm') ?_ d.whole
  have : s = senderOf g b tm := congrArg Prod.fst d.eq
  rw [h, this]; rfl

/-- **`sack::on_ack` is `Sender.onAck`**, for every ACK and every list of blocks. -/
theorem on_ack_refines {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (ack : sack.SackAck) (now : U64)
    (out : alloc.vec.Vec sack.Segment) (room : out.length + 2 * g.total_bytes.val + 3 ≤ Usize.max) :
    ∃ a g' b' out', sack.on_ack g b ack now out = ok (a, g', b', out') ∧
      Did ((senderOf g b tm).onAck (ackOf ack) now.val) (timerAfter a (now.val + g'.rto_ns.val) tm) out g' b' out' := by
  have so := r.sound
  have ev : (core.cmp.impls.OrdU64.min ack.edge g.next_sequence).val = min ack.edge.val g.next_sequence.val := core.cmp.impls.OrdU64.min_val _ _
  generalize he : core.cmp.impls.OrdU64.min ack.edge g.next_sequence = edge at ev
  obtain ⟨m, hm, mv⟩ := mode_spec g b tm
  obtain ⟨p, hp, pv⟩ := recover_spec g.control
  have pv : p.val = (senderOf g b tm).control.recover := pv
  have test : (g.highest_ack < edge) ↔ (senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt := by
    show g.highest_ack.val < edge.val ↔ _; rw [ev]; rfl
  -- the window
  obtain ⟨g1, k, lim, h1, e1, ready, smss, nxt, total, una⟩ : ∃ (g1 : Gen) (k lim : U64),
      (if g.highest_ack < edge then sack.advance g b m p ack edge now else ok (g, b)) = ok (g1, { b with marked := k, limited := lim }) ∧
      senderOf g1 { b with marked := k, limited := lim } tm = (if decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt) = true then
        (senderOf g b tm).advance (ackOf ack) (min (ackOf ack).edge (senderOf g b tm).nxt) now.val else senderOf g b tm) ∧
      Ready (controlOf g1.control) ∧ g1.mss_bytes = g.mss_bytes ∧ g1.next_sequence = g.next_sequence ∧ g1.total_bytes = g.total_bytes ∧
      g1.highest_ack.val = max (senderOf g b tm).una (min (ackOf ack).edge (senderOf g b tm).nxt) := by
    by_cases c : g.highest_ack < edge
    · obtain ⟨g1, k, run, e, h2, h3, h4, h5, h6⟩ := advance_spec r m p ack edge now mv pv c (by rw [ev]; exact min_le_right _ _)
      have c' := test.mp c
      refine ⟨g1, k, 0#u64, by rw [ite_eq_left c]; exact run, ?_, h2, h3, h4, h5, ?_⟩
      · rw [e, ite_eq_left (by simpa using c'), ev]; rfl
      · rw [h6, ev, Nat.max_eq_right c'.le]; rfl
    · have c' : ¬ (senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt := fun h => c (test.mpr h)
      refine ⟨g, b.marked, b.limited, by rw [ite_eq_right c], by rw [ite_eq_right (by simpa using c')], r.ready, rfl, rfl, rfl, ?_⟩
      show (senderOf g b tm).una = _; omega
  have ule : g1.highest_ack.val ≤ g.next_sequence.val := by
    rw [una]; exact max_le so.una (min_le_right _ _)
  have uge : g.highest_ack.val ≤ g1.highest_ack.val := by rw [una]; exact le_max_left _ _
  -- the scoreboard
  have st0 := r.stands
  have st1 : Stands { b with marked := k, limited := lim } g.highest_ack.val g1.next_sequence.val (Ring.view b.ranges) :=
    ⟨st0.good, st0.view, by rw [nxt]; exact st0.within, by rw [nxt]; exact st0.le, by rw [nxt]; exact st0.word, by rw [nxt]; exact st0.room⟩
  obtain ⟨fresh, ring, a, h2, st, av, ale, fv⟩ := note_spec st1 uge (by rw [nxt]; exact ule) ack.blocks
  have n : senderOf g1 { b with marked := k, limited := lim, ranges := ring, again := a } tm = (senderOf g b tm).noted (ackOf ack) now.val := by
    unfold Sender.noted
    rw [← e1]
    have v : Ring.view ring = update (max (senderOf g b tm).una (min (ackOf ack).edge (senderOf g b tm).nxt)) (senderOf g b tm).nxt (senderOf g b tm).sacked (ackOf ack).blocks := by
      rw [← una]; have := st.view; rw [nxt] at this; exact this
    rw [← v]; rfl
  have fv : fresh = (senderOf g b tm).reports (ackOf ack) := by
    rw [fv, nxt, una]; rfl
  obtain ⟨nso, nu, nn⟩ := Sender.noted_sound so (ackOf ack) now.val
  -- the two hold the sender of the specification, once the counter is right
  have rep : ∀ c : U64, c.val = (if ((senderOf g b tm).noted (ackOf ack) now.val).mode = .ordinary then 0 else
      bare b.high_rxt.val (Ring.view ring) g1.highest_ack.val g1.next_sequence.val) →
      Rep g1 { b with marked := k, limited := lim, ranges := ring, again := c } tm := by
    intro c hc
    have n' : senderOf g1 { b with marked := k, limited := lim, ranges := ring, again := c } tm = (senderOf g b tm).noted (ackOf ack) now.val := n
    refine ⟨st.good, n' ▸ nso, ready, ?_, by rw [total]; exact r.room, by rw [n']; exact hc⟩
    have : ((senderOf g b tm).noted (ackOf ack) now.val).smss = (senderOf g b tm).smss := Sender.noted_smss so _ _
    rw [smss, r.mss]
    exact this.symm.trans (by rw [← n]; rfl)
  have count : (senderOf g b tm).mode ≠ .ordinary → a.val = bare b.high_rxt.val (Ring.view ring) g1.highest_ack.val g1.next_sequence.val := by
    intro busy
    have ra := r.again
    rw [ite_eq_right busy] at ra
    rw [av]
    simp only at ale ⊢
    rw [ra, show Ring.view ring = _ from st.view]
    rw [nxt] at ale ⊢
    omega
  have zero : (0#u64).val = 0 := rfl
  -- what is sent
  have budget : ∀ t : Sender, t.total = g.total_bytes.val → out.length + t.left ≤ Usize.max := fun t ht => by have := left_le t; omega
  obtain ⟨g2, b2, o2, h3, d⟩ : ∃ g2 b2 o2, (if modeOf m = .recovery then
        if g1.highest_ack < p then
          Std.bind (sack.SackSender.transmit { b with marked := k, limited := lim, ranges := ring, again := a } g1 .Recovery p out) fun r => ok (r.2.1, r.1, r.2.2)
        else Std.bind (sack.fill g1 out) fun r => ok (r.1, { b with marked := k, limited := lim, ranges := ring, again := 0#u64 }, r.2)
      else sack.outside_a_recovery g1 { b with marked := k, limited := lim, ranges := ring, again := a } (g.highest_ack < edge) fresh out :
        Result (Gen × Board × alloc.vec.Vec sack.Segment)) = ok (g2, b2, o2) ∧
      Did (Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
        (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))) tm out g2 b2 o2 := by
    have uu : g1.highest_ack.val = ((senderOf g b tm).noted (ackOf ack) now.val).una := by rw [una, nu]
    rw [mv]
    by_cases found : (senderOf g b tm).mode = .recovery
    · rw [ite_eq_left found]
      unfold Sender.answer
      rw [ite_eq_left found]
      obtain ⟨n1, n2⟩ := Sender.noted_recovery so (ackOf ack) now.val found
      by_cases c : g1.highest_ack < p
      · have c' : ((senderOf g b tm).noted (ackOf ack) now.val).una < (senderOf g b tm).control.recover := by rw [← uu, ← pv]; exact c
        have ph := n2 c'
        have mo := Sender.mode_recovery.mpr ph
        have rr := rep a (by rw [ite_eq_right (by rw [mo]; simp)]; exact count (by rw [found]; simp))
        obtain ⟨b2, g2, o2, run, rep2, eq, keep, le, -⟩ := transmit_spec rr .Recovery p
          ⟨by rw [n]; exact ph, by rw [n, Sender.noted_recover so _ _ found c']; exact pv⟩ (fun _ => by rw [n, mo]; simp) out (budget _ (by show g1.total_bytes.val = _; rw [total]))
        rw [ite_eq_left c, ite_eq_left (n1.mp c')]
        exact ⟨g2, b2, o2, by rw [run, bind_ok], rep2, by rw [← n]; exact eq, keep, le⟩
      · have c' : ¬ ((senderOf g b tm).noted (ackOf ack) now.val).una < (senderOf g b tm).control.recover := by rw [← uu, ← pv]; exact c
        have mo := Sender.mode_ordinary.mpr ⟨Sender.noted_ended so (ackOf ack) now.val found c', fun h => c' (n1.mpr h)⟩
        have rr := rep 0#u64 (by rw [ite_eq_left mo]; rfl)
        obtain ⟨g2, o2, run, d, -⟩ := fill_spec rr out (budget _ (by show g1.total_bytes.val = _; rw [total]))
        rw [ite_eq_right c, ite_eq_right fun h => c' (n1.mpr h)]
        exact ⟨g2, _, o2, by rw [run, bind_ok], by rw [← n]; exact d⟩
    · rw [ite_eq_right found]
      obtain ⟨n1, n2⟩ := Sender.noted_outside so (ackOf ack) now.val found
      have rr := rep a (by
        by_cases o : (senderOf g b tm).mode = .ordinary
        · have o' := Sender.mode_ordinary.mp o
          have u0 : (senderOf g b tm).una ≤ ((senderOf g b tm).noted (ackOf ack) now.val).una := by rw [nu]; exact le_max_left _ _
          rw [ite_eq_left (Sender.mode_ordinary.mpr ⟨n1, fun h => o'.2 (u0.trans_lt (n2.mp h))⟩), av]
          have := r.again
          rw [ite_eq_left o] at this
          simp only [this, Nat.zero_sub]
        · rw [count o]
          split_ifs with q
          · -- RecoveryPoint is reached, and nothing at or beyond it was sent again
            have q' := Sender.mode_ordinary.mp q
            have af : (senderOf g b tm).mode = .afterTimeout := by cases e : (senderOf g b tm).mode <;> simp_all
            have hb := so.below af
            have : ¬ ((senderOf g b tm).noted (ackOf ack) now.val).una < (senderOf g b tm).control.recover := fun h => q'.2 (n2.mpr h)
            exact bare_above (by rw [uu]; have : b.high_rxt.val ≤ _ := hb; omega)
          · rfl)
      have adv : decide (g.highest_ack < edge) = decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt) := by
        rw [decide_eq_decide]; exact test
      rw [adv, ← fv]
      have lt : fresh = true → g1.highest_ack.val < g1.next_sequence.val := fun f => by
        rw [fv] at f
        have w := nso.board
        rw [nu, nn] at w
        rw [una, nxt]
        exact Sender.outstanding w (of_decide_eq_true f)
      rw [← n]
      exact outside_spec rr _ fresh lt out (by rw [total]; exact room) found
  have w2 := d.rep.sound.una
  obtain ⟨i1, i2, i3, h4⟩ := settle_spec g2 w2
  have d' : Did (Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
        (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))) tm out
        { g2 with bytes_in_flight := i1, duplicate_acks := i2, recovery_high_sequence := i3 } b2 o2 :=
    ⟨⟨d.rep.good, d.rep.sound, d.rep.ready, d.rep.mss, d.rep.room, d.rep.again⟩, d.eq, d.keep, d.le⟩
  have kept : (Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
        (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))).1 = senderOf g2 b2 tm :=
    congrArg Prod.fst d.eq
  have u2 : g2.highest_ack.val = g1.highest_ack.val := by
    have a := Sender.answer_una (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
        (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))
    rw [kept] at a
    exact a.trans (by rw [nu, una])
  have sent : sack.sends (alloc.vec.Vec.deref o2) (alloc.vec.Vec.len out) g1.highest_ack = ok ((Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
        (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))).2.any fun x => x.start == g2.highest_ack.val) := by
    have := sends_spec g1.highest_ack (alloc.vec.Vec.deref o2) _ (alloc.vec.Vec.len out) le_rfl
    refine this.trans ?_
    have l : (alloc.vec.Vec.len out).val = out.length := by simp
    have v : (alloc.vec.Vec.deref o2).val = o2.val := by simp [alloc.vec.Vec.deref]
    rw [d.eq, u2, segmentsOf, ← List.map_drop, List.any_map, l, v]
    rfl
  -- the whole function
  have run : sack.on_ack g b ack now out = ok (
      (if g2.next_sequence.val ≤ g1.highest_ack.val then sack.TimerAction.Stop else if g.highest_ack < edge then .Restart else
        if (Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
          (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack))).2.any (fun x => x.start == g2.highest_ack.val) = true then .Restart else .Keep),
      { g2 with bytes_in_flight := i1, duplicate_acks := i2, recovery_high_sequence := i3 }, b2, o2) := by
    unfold sack.on_ack
    simp only [lift, he, hm, hp, bind_ok]
    refine (congrArg (fun m => Std.bind m _) h1).trans ?_
    rw [bind_ok]
    refine (congrArg (fun m => Std.bind m _) (quiet_spec { b with marked := k, limited := lim } ack.blocks)).trans ?_
    rw [bind_ok]
    refine (congrArg (fun m => Std.bind m _) h2).trans ?_
    rw [bind_ok]
    have flag : (match m with
        | sack.Mode.Ordinary => ok false
        | sack.Mode.Recovery => ok true
        | sack.Mode.AfterTimeout => ok false : Result Bool) = ok (decide (modeOf m = .recovery)) := by cases m <;> rfl
    refine (congrArg (fun m => Std.bind m _) flag).trans ?_
    rw [bind_ok]
    have h3' : (if decide (modeOf m = .recovery) = true then
        if g1.highest_ack < p then
          Std.bind (sack.SackSender.transmit { b with marked := k, limited := lim, ranges := ring, again := a } g1 .Recovery p out) fun r => ok (r.2.1, r.1, r.2.2)
        else Std.bind (sack.fill g1 out) fun r => ok (r.1, { b with marked := k, limited := lim, ranges := ring, again := 0#u64 }, r.2)
      else sack.outside_a_recovery g1 { b with marked := k, limited := lim, ranges := ring, again := a } (g.highest_ack < edge) fresh out :
        Result (Gen × Board × alloc.vec.Vec sack.Segment)) = ok (g2, b2, o2) := by simpa only [decide_eq_true_eq] using h3
    refine (congrArg (fun m => Std.bind m _) h3').trans ?_
    rw [bind_ok]
    change Std.bind (sack.settle g2) _ = _
    rw [h4, bind_ok]
    simp only []
    by_cases c1 : g2.next_sequence ≤ g1.highest_ack
    · have c1' : g2.next_sequence.val ≤ g1.highest_ack.val := c1
      simp only [c1, c1', ↓reduceIte]
    · have c1' : ¬ g2.next_sequence.val ≤ g1.highest_ack.val := c1
      simp only [c1, c1', ↓reduceIte]
      by_cases c2 : g.highest_ack < edge
      · simp only [c2, ↓reduceIte]
      · simp only [c2, ↓reduceIte]
        rw [sent, bind_ok]
        split_ifs <;> rfl
  refine ⟨_, _, _, _, run, ?_⟩
  rw [Sender.onAck_eq so]
  generalize Sender.answer (senderOf g b tm).mode ((senderOf g b tm).noted (ackOf ack) now.val)
    (decide ((senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt)) ((senderOf g b tm).reports (ackOf ack)) = sends at d' kept ⊢
  obtain ⟨s2, l2⟩ := sends
  simp only at kept
  subst kept
  refine Did.timer d' _ ?_
  simp only [Sender.setTimer]
  refine congrArg (fun t => ({ senderOf g2 b2 tm with timer := t } : Sender)) ?_
  change (if g2.next_sequence.val ≤ g2.highest_ack.val then none else _) = _
  rw [u2]
  by_cases c1 : g2.next_sequence.val ≤ g1.highest_ack.val
  · simp only [c1, ↓reduceIte, timerAfter]
  · simp only [c1, ↓reduceIte]
    by_cases c2 : g.highest_ack < edge
    · have c2' := test.mp c2
      simp only [c2, c2', decide_true, Bool.true_or, ↓reduceIte, timerAfter]; rfl
    · have c2' : ¬ (senderOf g b tm).una < min (ackOf ack).edge (senderOf g b tm).nxt := fun h => c2 (test.mpr h)
      simp only [c2, c2', decide_false, Bool.false_or, ↓reduceIte]
      by_cases c3 : (l2.any fun x => x.start == g1.highest_ack.val) = true
      · have c3' : (l2.any fun x => x.start == (senderOf g2 b2 tm).una) = true := by
          rw [show (senderOf g2 b2 tm).una = g1.highest_ack.val from u2]; exact c3
        rw [ite_eq_left c3', ite_eq_left c3]; rfl
      · have c3' : ¬ (l2.any fun x => x.start == (senderOf g2 b2 tm).una) = true := by
          rw [show (senderOf g2 b2 tm).una = g1.highest_ack.val from u2]; exact c3
        rw [ite_eq_right c3', ite_eq_right c3]; rfl

/-! ## A timeout -/

def ordinaryOf (m : sack.Mode) : Result Bool :=
  match m with
  | .Ordinary => ok true
  | .Recovery => ok false
  | .AfterTimeout => ok false

theorem clear_spec (r : sack.ring.RangeRing) (h : Ring.Good r) :
    ∃ q, sack.ring.RangeRing.clear r = ok q ∧ Ring.Good q ∧ Ring.view q = [] :=
  ⟨{ r with len := 0#usize }, rfl, ⟨h.head, Nat.zero_le _⟩, List.length_eq_zero_iff.mp (by rw [Ring.view_length]; rfl)⟩

/-- **`sack::on_timeout` is `Sender.onTimeout`** for the timer that runs. The caller starts the next one, unless nothing is
outstanding. -/
theorem on_timeout_refines {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (now : ℕ) (runs : tm = some now) :
    ∃ x g' b', sack.on_timeout g b = ok (x, g', b') ∧
      (senderOf g b tm).onTimeout now =
        (senderOf g' b' (if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (now + g'.rto_ns.val)), [segmentOf x]) ∧
      Rep g' b' (if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (now + g'.rto_ns.val)) := by
  have so := r.sound
  have un : g.highest_ack.val ≤ g.next_sequence.val := so.una
  have sm : g.mss_bytes.val = (senderOf g b tm).smss := r.mss
  have zero : (0#u64).val = 0 := rfl
  obtain ⟨m, hm, mv⟩ := mode_spec g b tm
  obtain ⟨f, hf, fv⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) un)
  have ord : ordinaryOf m = ok (decide ((senderOf g b tm).mode = .ordinary)) := by rw [← mv]; cases m <;> rfl
  -- the threshold
  obtain ⟨t, h2, tv⟩ : ∃ t : sack.Threshold, (if g.highest_ack < b.by_timer then ok sack.Threshold.Hold else
        if decide ((senderOf g b tm).mode = .ordinary) = true then ok .Set else ok .Lower) = ok t ∧
      choice t = fun present new => if (senderOf g b tm).una < (senderOf g b tm).byTimer then present else
        if (senderOf g b tm).mode = .ordinary then new else min present new := by
    by_cases a : g.highest_ack < b.by_timer
    · have a' : (senderOf g b tm).una < (senderOf g b tm).byTimer := a
      exact ⟨.Hold, by simp only [a, ↓reduceIte], by funext x y; rw [ite_eq_left a']; rfl⟩
    · have a' : ¬ (senderOf g b tm).una < (senderOf g b tm).byTimer := a
      by_cases o : (senderOf g b tm).mode = .ordinary
      · exact ⟨.Set, by simp only [a, o, decide_true, ↓reduceIte], by funext x y; rw [ite_eq_right a', ite_eq_left o]; rfl⟩
      · exact ⟨.Lower, by simp only [a, o, decide_false, Bool.false_eq_true, ↓reduceIte], by funext x y; rw [ite_eq_right a', ite_eq_right o]; rfl⟩
  obtain ⟨c, h3, cv, ready⟩ := expire_spec g.control f g.next_sequence t r.ready
  obtain ⟨q, h4, good, empty⟩ := clear_spec b.ranges r.good
  obtain ⟨z, e, a, h5, zv, ev, av⟩ := resend_run { b with ranges := q, again := 0#u64, limited := 0#u64 } ⟨g.highest_ack, g.next_sequence⟩ g.mss_bytes un
    (by simp only [zero]; scalar_tac)
  have rv : (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add g.rto_ns g.rto_ns) tcp.MAX_RTO_NS).val = backoff g.rto_ns.val := by
    have x : tcp.MAX_RTO_NS.val = 60000000000 := by simp only [tcp.MAX_RTO_NS]; rfl
    rw [core.cmp.impls.OrdU64.min_val, sat_add_val, x]
    simp only [backoff, sat, word_val, maxRto_val]; omega
  generalize hr : core.cmp.impls.OrdU64.min (core.num.U64.saturating_add g.rto_ns g.rto_ns) tcp.MAX_RTO_NS = rto at rv
  obtain ⟨i1, i2, i3, h6⟩ := settle_spec { g with rto_ns := rto, control := c } un
  have run : sack.on_timeout g b = ok (⟨g.highest_ack, z, true⟩,
      { g with rto_ns := rto, control := c, bytes_in_flight := i1, duplicate_acks := i2, recovery_high_sequence := i3 },
      { b with ranges := q, again := a, limited := 0#u64, high_rxt := e, by_timer := e }) := by
    unfold sack.on_timeout
    simp only [hm, bind_ok, lift]
    refine (congrArg (fun m => Std.bind m _) ord).trans ?_
    rw [bind_ok]
    simp only [hf, bind_ok]
    refine (congrArg (fun m => Std.bind m _) h2).trans ?_
    rw [bind_ok]
    simp only [h3, h4, h5, hr, h6, bind_ok]
    rfl
  have eq : (senderOf g b tm).onTimeout now = (senderOf
      { g with rto_ns := rto, control := c, bytes_in_flight := i1, duplicate_acks := i2, recovery_high_sequence := i3 }
      { b with ranges := q, again := a, limited := 0#u64, high_rxt := e, by_timer := e }
      (if g.next_sequence.val ≤ g.highest_ack.val then none else some (now + rto.val)), [segmentOf ⟨g.highest_ack, z, true⟩]) := by
    have go : ¬ (senderOf g b tm).timer ≠ some now := fun h => h runs
    have hi : ((senderOf g b tm).upTo ((senderOf g b tm).una, (senderOf g b tm).nxt)).2 = e.val := by rw [ev, sm]; rfl
    unfold Sender.onTimeout
    rw [ite_eq_right go]
    simp only [hi]
    refine Prod.ext ?_ ?_
    · unfold Sender.setTimer
      simp only [senderOf, cv, fv.1, tv, empty, rv, zero, Bool.true_or, ↓reduceIte]
    · show [(⟨g.highest_ack.val, e.val - g.highest_ack.val, true⟩ : Segment)] = _
      simp only [segmentOf]
      simp only at zv ev
      rw [show e.val - g.highest_ack.val = z.val by omega]
  have keeps := Sender.onTimeout_keeps so now
  rw [eq] at keeps
  refine ⟨_, _, _, run, eq, good, keeps, ready, ?_, r.room, ?_⟩
  · show g.mss_bytes.val = (controlOf c).smss
    rw [cv, (Sender.timeout_control _ _ _ _).2.2]; exact r.mss
  · obtain ⟨c1, c2, -⟩ := Sender.timeout_control (controlOf g.control) f.val g.next_sequence.val (choice t)
    rw [← cv] at c1 c2
    show a.val = if Sender.mode _ = .ordinary then 0 else bare e.val (Ring.view q) g.highest_ack.val g.next_sequence.val
    simp only at zv ev
    by_cases out : g.highest_ack.val < g.next_sequence.val
    · have busy : ¬ (senderOf { g with rto_ns := rto, control := c, bytes_in_flight := i1, duplicate_acks := i2, recovery_high_sequence := i3 }
          { b with ranges := q, again := a, limited := 0#u64, high_rxt := e, by_timer := e }
          (if g.next_sequence.val ≤ g.highest_ack.val then none else some (now + rto.val))).mode = .ordinary := fun h =>
        (Sender.mode_ordinary.mp h).2 (by show g.highest_ack.val < (controlOf c).recover; rw [c2]; exact out)
      rw [ite_eq_right busy, empty, bare_raise (l := g.highest_ack.val) (m := e.val) le_rfl (by omega) (by omega) (fun x _ _ h => by
        obtain ⟨p, hp, -⟩ := h; simp at hp), bare_above le_rfl, av]
      simp only [zero]; omega
    · rw [ite_eq_left (Sender.mode_ordinary.mpr ⟨by show (controlOf c).phase ≠ _; rw [c1]; simp, by
        show ¬ g.highest_ack.val < (controlOf c).recover; rw [c2]; exact out⟩), av]
      simp only [zero]; omega

/-! ## The start -/

/-- The sender before its first segment. -/
def fresh (total : ℕ) (c : Control) : Sender :=
  { total, una := 0, nxt := 0, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0, marked := 0, control := c,
    est := ⟨0, 0⟩, rto := initialRto, timer := none }

theorem begin_eq (total : ℕ) (c : Control) (now : ℕ) :
    Sender.begin total c now = ((fresh total c).fill.1.setTimer now false (fresh total c).fill.2, (fresh total c).fill.2) := rfl

/-- **The start.** With `fill_spec`, `sack::fill` then sends what `Sender.begin` sends. -/
theorem new_refines {g : Gen} (none' : g.highest_ack.val = 0 ∧ g.next_sequence.val = 0) (est : g.srtt_ns.val = 0 ∧ g.rtt_var_ns.val = 0)
    (rto : g.rto_ns.val = initialRto) (ready : Ready (controlOf g.control)) (mss : g.mss_bytes.val = (controlOf g.control).smss)
    (pos : 0 < g.mss_bytes.val) (out : (controlOf g.control).phase ≠ .recovery) (free : (controlOf g.control).recover = 0)
    (room : g.total_bytes.val + 5 ≤ Usize.max) :
    ∃ b, sack.SackSender.new = ok b ∧ Rep g b none ∧ senderOf g b none = fresh g.total_bytes.val (controlOf g.control) := by
  obtain ⟨q, hq, good, empty⟩ : ∃ q, sack.ring.RangeRing.new = ok q ∧ Ring.Good q ∧ Ring.view q = [] :=
    ⟨_, rfl, ⟨.inr ⟨rfl, rfl⟩, le_rfl⟩, rfl⟩
  have zero : (0#u64).val = 0 := rfl
  have eq : senderOf g ⟨q, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ none = fresh g.total_bytes.val (controlOf g.control) := by
    simp only [senderOf, fresh, none'.1, none'.2, est.1, est.2, rto, empty, zero]
  have ord : (senderOf g ⟨q, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ none).mode = .ordinary := by
    rw [eq]; exact Sender.mode_ordinary.mpr ⟨out, by show ¬ 0 < (controlOf g.control).recover; rw [free]; exact lt_irrefl 0⟩
  refine ⟨⟨q, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩, by simp only [sack.SackSender.new, hq, bind_ok], ⟨good, ?_, ready, mss, room, by rw [ite_eq_left ord]; rfl⟩, eq⟩
  rw [eq]
  exact ⟨le_rfl, Nat.zero_le _, .nil _ _, le_rfl, by show 0 < (controlOf g.control).smss; rw [← mss]; exact pos, fun p => absurd p out, fun _ => le_rfl, fun _ => Nat.zero_le _⟩

end SackProof
