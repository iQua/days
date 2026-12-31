import Proof.Bbr.Hear

/-!
# The TCP sender in an ACK, and the end of a recovery

`settle_spec` puts the scoreboard, the estimator and SND.UNA beside the packets of `hear_spec`, and ends the recovery that this ACK
completes. From here on the three states stand for one sender again.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf blocksOf ackOf)
open SackSpec (Ack isSacked bare update octets beyond)
open BbrSpec (Sender Sample divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n : ℕ} {s : Sender}

/-- The relation within a step, from its parts. -/
theorem mid_of {r : tcp.TcpReno} (rep : Rep g b tm) (reno : g.control = .Reno r) (tcp : s.tcp = senderOf (pour g flow.cwnd) b tm)
    (own : flow = ⟨row.seed, row.key, g.mss_bytes, g.total_bytes, flow.cwnd,
      decide ((controlOf g.control).phase = .recovery ∨ g.highest_ack.val < (controlOf g.control).recover)⟩)
    (whole : Whole row.state flow row.packets row.first.val row.end.val s) (room : Room n 0 0 s)
    (first : row.first.val = divUp g.highest_ack.val g.mss_bytes.val) (last : row.end.val = divUp g.next_sequence.val g.mss_bytes.val)
    (una : Edge g.mss_bytes.val g.total_bytes.val g.highest_ack.val) (nxt : Edge g.mss_bytes.val g.total_bytes.val g.next_sequence.val)
    (high : Edge g.mss_bytes.val g.total_bytes.val b.high_rxt.val) (point : Edge g.mss_bytes.val g.total_bytes.val (controlOf g.control).recover)
    (ranges : ∀ r ∈ SackProof.Ring.view b.ranges, Edge g.mss_bytes.val g.total_bytes.val r.1 ∧ Edge g.mss_bytes.val g.total_bytes.val r.2)
    (held : ∀ p ∈ s.packets, isSacked (SackProof.Ring.view b.ranges) p.start → p.isDelivered = true) (limited : b.limited.val = 0) :
    Mid g b row flow tm n s := by
  have poured := pour_reno reno flow.cwnd
  have flow' : flow = flowOf (pour g flow.cwnd) row := by
    rw [reno] at own
    rw [poured]
    exact own
  rw [reno] at point
  refine ⟨⟨?_, ⟨_, by rw [poured]⟩, tcp, by rw [← flow']; exact whole, room, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, limited⟩, flow'⟩
  · rw [poured]
    have ready := rep.ready
    rw [reno] at ready
    exact Rep.window rep (by rw [reno]; rfl) (by rw [reno]; rfl) (by rw [reno]; rfl) ready
  · rw [poured]; exact first
  · rw [poured]; exact last
  · rw [poured]; exact una
  · rw [poured]; exact nxt
  · rw [poured]; exact high
  · rw [poured]; exact point
  · rw [poured]; exact ranges
  · rw [tcp]; exact held

/-- **Within an ACK**: `v` octets have arrived, and `Room` keeps them apart. -/
structure Amid (g : Gen) (b : Board) (row : Row) (flow : bbr.Flow) (tm : Option ℕ) (n v : ℕ) (s : Sender) : Prop where
  mid : Mid g b row flow tm n s
  room : Room n v v s

/-! ## The scoreboard, the estimator and SND.UNA -/

/-- The sender of the ACK in Rust, before a recovery ends. -/
def toldGen (g : Gen) (una srtt var rto : U64) : Gen := { g with highest_ack := una, srtt_ns := srtt, rtt_var_ns := var, rto_ns := rto }

/-- **SND.UNA and the estimator**, and the place of SND.UNA in the store. -/
theorem told_spec (h : Core g b row tm n s) (ack : Ack) (now : ℕ) (una rtt first : U64) (hu : una.val = edgeOf s ack) (hr : rtt.val = rttOf ack now)
    (place : first.val = row.first.val) : ∃ srtt var rto k : U64,
      (if g.highest_ack < una then do
          let (i7, i8, i9) ← tcp.update_rto_ns g.srtt_ns g.rtt_var_ns rtt
          let i10 ← core.num.U64.div_ceil una (flowOf g row).smss
          ok (una, i8, i9, i7, i10, flowOf g row)
        else ok (g.highest_ack, g.srtt_ns, g.rtt_var_ns, g.rto_ns, first, flowOf g row)) = ok (una, srtt, var, rto, k, flowOf g row) ∧
      k.val = divUp una.val g.mss_bytes.val ∧
      ∀ b' : Board, senderOf (toldGen g una srtt var rto) b' tm = { toldTcp s ack now with
        sacked := SackProof.Ring.view b'.ranges, highRxt := b'.high_rxt.val, rescue := b'.rescue.val, limited := b'.limited.val,
        byTimer := b'.by_timer.val, marked := b'.marked.val } := by
  have pos : 0 < g.mss_bytes.val := by have := h.room.least; have := h.smss; omega
  have t1 : s.tcp.una = g.highest_ack.val := by rw [h.tcp]; rfl
  have e1 : s.tcp.est = ⟨g.srtt_ns.val, g.rtt_var_ns.val⟩ := by rw [h.tcp]; rfl
  have e2 : s.tcp.rto = g.rto_ns.val := by rw [h.tcp]; rfl
  by_cases c : g.highest_ack < una
  · have c' : s.tcp.una < edgeOf s ack := by rw [t1, ← hu]; exact c
    obtain ⟨rto, srtt, var, r1, v1, v2⟩ := SackProof.Controller.estimate g.srtt_ns g.rtt_var_ns rtt
    obtain ⟨k, r2, v3⟩ := ceil_run una (flowOf g row).smss pos
    refine ⟨srtt, var, rto, k, by rw [ite_eq_left c]; simp only [r1, bind_ok, uncurry_apply_pair, r2], v3, fun b' => ?_⟩
    unfold toldTcp
    simp only [c', decide_true, ↓reduceIte]
    rw [e1, ← hr, ← v1, h.tcp, ← hu]
    unfold toldGen senderOf
    simp only [v2, ← v1]
  · have c' : ¬ s.tcp.una < edgeOf s ack := by rw [t1, ← hu]; exact c
    have low : s.tcp.una ≤ edgeOf s ack := le_max_left _ _
    have same' : una = g.highest_ack := UScalar.eq_of_val_eq (by omega)
    refine ⟨g.srtt_ns, g.rtt_var_ns, g.rto_ns, first, by rw [ite_eq_right c, same'], by rw [place, h.first, same'], fun b' => ?_⟩
    unfold toldTcp
    simp only [c', decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e1, e2, h.tcp, ← hu]
    rfl

/-- What is known of the two states beside BBR after the first part. `g1` and `b1` are the sender and the board of Rust. -/
structure Told (g : Gen) (b : Board) (s : Sender) (ack : Ack) (now : ℕ) (una : U64) (tm : Option ℕ) (g1 : Gen) (b1 : Board) : Prop where
  gen : ∃ srtt var rto, g1 = toldGen g una srtt var rto
  board : ∃ q a, b1 = { b with ranges := q, again := a }
  tcp : senderOf g1 b1 tm = toldTcp s ack now
  good : SackProof.Ring.Good b1.ranges
  within : SackSpec.Within una.val g.next_sequence.val (SackProof.Ring.view b1.ranges)
  edge : Edge g.mss_bytes.val g.total_bytes.val una.val
  edges : ∀ r ∈ SackProof.Ring.view b1.ranges, Edge g.mss_bytes.val g.total_bytes.val r.1 ∧ Edge g.mss_bytes.val g.total_bytes.val r.2
  low : g.highest_ack.val ≤ una.val
  high : una.val ≤ g.next_sequence.val
  again : b1.again.val = b.again.val - (bare b.high_rxt.val (SackProof.Ring.view b.ranges) g.highest_ack.val g.next_sequence.val -
    bare b.high_rxt.val (SackProof.Ring.view b1.ranges) una.val g.next_sequence.val)
  less : bare b.high_rxt.val (SackProof.Ring.view b1.ranges) una.val g.next_sequence.val ≤
    bare b.high_rxt.val (SackProof.Ring.view b.ranges) g.highest_ack.val g.next_sequence.val

/-- **The relation of SACK after an ACK**, with or without the end of a recovery. `q` and `a1` are the ranges and the count after its blocks. -/
theorem rep_told (rep : Rep g b tm) (lim : b.limited.val = 0) {r : tcp.TcpReno} (reno : g.control = .Reno r) {una srtt var rto a1 : U64}
    {q : sack.ring.RangeRing} (good : SackProof.Ring.Good q) (within : SackSpec.Within una.val g.next_sequence.val (SackProof.Ring.view q))
    (low : g.highest_ack.val ≤ una.val) (high : una.val ≤ g.next_sequence.val)
    (again : a1.val = b.again.val - (bare b.high_rxt.val (SackProof.Ring.view b.ranges) g.highest_ack.val g.next_sequence.val -
      bare b.high_rxt.val (SackProof.Ring.view q) una.val g.next_sequence.val))
    (less : bare b.high_rxt.val (SackProof.Ring.view q) una.val g.next_sequence.val ≤
      bare b.high_rxt.val (SackProof.Ring.view b.ranges) g.highest_ack.val g.next_sequence.val) (p : tcp.TcpPhase) (a : U64)
    (way : (p = r.phase ∧ a = a1 ∧ ((senderOf g b tm).mode = .ordinary ∨ una.val < r.recovery_high_sequence.val)) ∨
      (p = .CongestionAvoidance ∧ a = 0#u64 ∧ r.recovery_high_sequence.val ≤ una.val)) :
    Rep { toldGen g una srtt var rto with control := .Reno { r with phase := p } } { b with ranges := q, again := a } tm := by
  have so := rep.sound
  have zero : (0#u64 : U64).val = 0 := rfl
  have ready : SackProof.Ready (controlOf g.control) := rep.ready
  rw [reno] at ready
  have mss := rep.mss
  rw [reno] at mss
  -- the mode before and after
  have m0 := busy_iff g b tm
  rw [reno] at m0
  have m1 := busy_iff { toldGen g una srtt var rto with control := .Reno { r with phase := p } } { b with ranges := q, again := a } tm
  have p0 : (controlOf (.Reno r)).phase = TcpProof.phaseOf r.phase := rfl
  have p1 : (controlOf (.Reno { r with phase := p })).phase = TcpProof.phaseOf p := rfl
  have q0 : (controlOf (.Reno r)).recover = r.recovery_high_sequence.val := rfl
  have q1 : (controlOf (.Reno { r with phase := p })).recover = r.recovery_high_sequence.val := rfl
  rw [p0, q0] at m0
  dsimp only at m1
  rw [p1, q1, show (toldGen g una srtt var rto).highest_ack = una from rfl] at m1
  have kept : (senderOf { toldGen g una srtt var rto with control := .Reno { r with phase := p } } { b with ranges := q, again := a } tm).mode ≠ .ordinary →
      (senderOf g b tm).mode ≠ .ordinary ∧ p = r.phase ∧ a = a1 ∧ una.val < r.recovery_high_sequence.val := by
    intro x
    rcases way with ⟨e1, e2, w | w⟩ | ⟨e1, e2, w⟩
    · have nope := not_iff_not.mpr m0
      rw [not_not] at nope
      have nope := nope.mp w
      rcases m1.mp x with y | y
      · exact absurd (Or.inl (by rw [← e1]; exact y)) nope
      · exact absurd (Or.inr (by omega)) nope
    · exact ⟨m0.mpr (.inr (by omega)), e1, e2, w⟩
    · rcases m1.mp x with y | y
      · rw [e1] at y; cases y
      · omega
  refine ⟨good, ⟨high, so.nxt, within, ?_, ?_, ?_, ?_, ?_⟩, ready, mss, rep.room, ?_⟩
  · show b.limited.val ≤ _; rw [lim]; exact Nat.zero_le _
  · have := so.smss
    rw [show (senderOf g b tm).smss = r.mss_bytes.val by show (controlOf g.control).smss = _; rw [reno]; rfl] at this
    exact this
  · intro y
    exact (kept (m1.mpr (.inl y))).2.2.2
  · intro y
    exact so.high (kept y).1
  · intro y
    obtain ⟨k1, k2, -, k3⟩ := kept (by rw [y]; decide)
    have : (senderOf g b tm).mode = .afterTimeout := by
      cases e : (senderOf g b tm).mode with
      | ordinary => exact absurd e k1
      | afterTimeout => rfl
      | recovery =>
        have e' : (controlOf g.control).phase = .recovery := SackSpec.Sender.mode_recovery.mp e
        rw [reno] at e'
        have : (senderOf { toldGen g una srtt var rto with control := .Reno { r with phase := p } } { b with ranges := q, again := a } tm).mode = .recovery :=
          SackSpec.Sender.mode_recovery.mpr (by rw [k2]; exact e')
        rw [this] at y; cases y
    have := so.below this
    show b.high_rxt.val ≤ r.recovery_high_sequence.val
    rw [show (senderOf g b tm).control.recover = r.recovery_high_sequence.val by show (controlOf g.control).recover = _; rw [reno]; rfl] at this
    exact this
  · have old := rep.again
    split
    · rename_i y
      rcases way with ⟨e1, e2, w | w⟩ | ⟨e1, e2, w⟩
      · rw [ite_eq_left w] at old
        show a.val = 0
        rw [e2]
        rw [again, old, Nat.zero_sub]
      · exact absurd y (m1.mpr (.inr w))
      · show a.val = 0; rw [e2]; rfl
    · rename_i y
      obtain ⟨k1, -, k2, -⟩ := kept y
      rw [ite_eq_right k1] at old
      show a.val = bare b.high_rxt.val (SackProof.Ring.view q) una.val g.next_sequence.val
      rw [k2]
      omega

/-- The same for the two states of `Told`. -/
theorem Told.rep {ack : Ack} {now : ℕ} {una : U64} {g1 : Gen} {b1 : Board} (t : Told g b s ack now una tm g1 b1) (h : Core g b row tm n s) {r : tcp.TcpReno} (reno : g.control = .Reno r) (p : tcp.TcpPhase) (a : U64)
    (way : (p = r.phase ∧ a = b1.again ∧ ((senderOf g b tm).mode = .ordinary ∨ una.val < r.recovery_high_sequence.val)) ∨
      (p = .CongestionAvoidance ∧ a = 0#u64 ∧ r.recovery_high_sequence.val ≤ una.val)) :
    Rep { g1 with control := .Reno { r with phase := p } } { b1 with again := a } tm := by
  obtain ⟨⟨srtt, var, rto, rfl⟩, ⟨q, a1, rfl⟩, tcp, good, within, edge, edges, low, high, again, less⟩ := t
  exact rep_told h.rep (by rw [h.limited]) reno good within low high again less p a way

/-- The board after the blocks. `fresh` says that the ACK reports octets above SND.UNA for the first time. -/
theorem board_spec (h : Core g b row tm n s) (ack : sack.SackAck) (good : Whole.Ack s (ackOf ack)) (now : ℕ) (una srtt var rto : U64)
    (hu : una.val = edgeOf s (ackOf ack))
    (shape : ∀ b' : Board, senderOf (toldGen g una srtt var rto) b' tm = { toldTcp s (ackOf ack) now with
        sacked := SackProof.Ring.view b'.ranges, highRxt := b'.high_rxt.val, rescue := b'.rescue.val, limited := b'.limited.val,
        byTimer := b'.by_timer.val, marked := b'.marked.val }) :
    ∃ fresh b1, sack.SackSender.update b g.highest_ack una g.next_sequence ack.blocks = ok (fresh, b1) ∧ fresh = reports s (ackOf ack) ∧
      SackProof.Ring.view b1.ranges = sackedOf s (ackOf ack) ∧ Told g b s (ackOf ack) now una tm (toldGen g una srtt var rto) b1 := by
  have so := h.sound
  have t1 : s.tcp.una = g.highest_ack.val := by rw [h.tcp]; rfl
  have t2 : s.tcp.nxt = g.next_sequence.val := by rw [h.tcp]; rfl
  have t3 : s.tcp.total = g.total_bytes.val := by rw [h.tcp]; rfl
  have t4 : s.tcp.sacked = SackProof.Ring.view b.ranges := by rw [h.tcp]; rfl
  have m := h.smss
  have le1 : g.highest_ack.val ≤ g.next_sequence.val := by rw [← t1, ← t2]; exact so.una
  have low : g.highest_ack.val ≤ una.val := by rw [hu]; unfold edgeOf; omega
  have high : una.val ≤ g.next_sequence.val := by rw [hu]; unfold edgeOf; omega
  have edge : Edge g.mss_bytes.val g.total_bytes.val una.val := by
    have := good.edge
    rw [m, t3] at this
    rw [hu]
    unfold edgeOf
    rw [t1, t2]
    rcases Nat.le_total (ackOf ack).edge g.next_sequence.val with c | c
    · rw [Nat.min_eq_left c]
      rcases Nat.le_total g.highest_ack.val (ackOf ack).edge with d | d
      · rw [Nat.max_eq_right d]; exact this
      · rw [Nat.max_eq_left d]; exact h.una
    · rw [Nat.min_eq_right c, Nat.max_eq_right le1]; exact h.nxt
  have sacked : sackedOf s (ackOf ack) = update una.val g.next_sequence.val (SackProof.Ring.view b.ranges) (blocksOf ack.blocks) := by
    unfold sackedOf; rw [← hu, t2, t4]; rfl
  obtain ⟨fresh, q, a, run, stands, again, less, flag⟩ := SackProof.update_spec h.rep.stands low high ack.blocks
  have view : SackProof.Ring.view q = update una.val g.next_sequence.val (SackProof.Ring.view b.ranges) (blocksOf ack.blocks) := stands.view
  have within := stands.within
  rw [← view] at within again less flag
  refine ⟨fresh, _, run, ?_, by rw [sacked]; exact view, ⟨⟨srtt, var, rto, rfl⟩, ⟨q, a, rfl⟩, ?_, stands.good, within, edge, ?_, low, high, again, less⟩⟩
  · unfold reports
    rw [Bool.eq_iff_iff, flag, decide_eq_true_eq, sacked, ← hu, t4, view]
  · rw [shape]
    unfold toldTcp
    dsimp only
    rw [sacked, h.tcp, view]
    rfl
  · rw [view]
    refine update_ends edge h.nxt h.ranges fun x hx => ?_
    have := good.blocks x hx
    rwa [m, t3] at this

/-- A packet that the scoreboard has is delivered after the first part. -/
theorem arrivedAt_held (h : Core g b row tm n s) {ack : Ack} (now : ℕ) (nxt : edgeOf s ack ≤ s.tcp.nxt)
    (high : ∀ r ∈ sackedOf s ack, r.2 ≤ s.tcp.nxt) (edges : ∀ r ∈ sackedOf s ack, Edge g.mss_bytes.val g.total_bytes.val r.1 ∧ Edge g.mss_bytes.val g.total_bytes.val r.2) :
    ∀ p ∈ (arrivedAt s ack now).1.packets, isSacked (sackedOf s ack) p.start → p.isDelivered = true := by
  intro p hp is
  have pos : 0 < g.mss_bytes.val := by have := h.room.least; have := h.smss; omega
  obtain ⟨e1, e2⟩ := checkAppLimited_tcp s
  have hp := (List.mem_filter.mp hp).1
  obtain ⟨p', hp', e⟩ := List.mem_map.mp hp
  rw [e2] at hp'
  by_cases c : arrives s.checkAppLimited ack p' = true
  · rw [ite_eq_left c] at e; rw [← e]
  · rw [ite_eq_right c] at e
    subst e
    obtain ⟨k, -, -, h1, h2, h3, -⟩ := h.packet hp'
    unfold arrives at c
    cases d : p'.isDelivered with
    | true => rfl
    | false =>
      exfalso
      apply c
      rw [d, Bool.not_false, Bool.true_and, Bool.or_eq_true]
      right
      have es : sackedOf s.checkAppLimited ack = sackedOf s ack := by unfold sackedOf edgeOf; rw [e1]
      rw [es, List.any_eq_true]
      obtain ⟨r, hr, l1, l2⟩ := is
      refine ⟨r, hr, decide_eq_true ⟨l1, ?_⟩⟩
      have total : s.tcp.nxt ≤ g.total_bytes.val := by have := h.sound.nxt; rwa [show s.tcp.total = g.total_bytes.val by rw [h.tcp]; rfl] at this
      rw [h2]
      exact (whole_below (edges r hr).2 ((high r hr).trans total) pos h3).mpr (by rw [← h1]; exact l2)

/-- **A recovery ends**, or it goes on. -/
theorem settle_spec (h : Holds g b row tm n s) {ack : Ack} {now : ℕ} {una : U64} {g1 : Gen} {b1 : Board} (t : Told g b s ack now una tm g1 b1)
    (hu : una.val = edgeOf s ack) (view : SackProof.Ring.view b1.ranges = sackedOf s ack) {st : bbr.Bbr} {ps : bbr.packets.Packets} {k : U64}
    (place : k.val = divUp una.val g.mss_bytes.val) {N v : ℕ} (whole : Whole st (flowOf g row) ps k.val row.end.val (arrivedAt s ack now).1)
    (room : Room N v v (arrivedAt s ack now).1) {m : sack.Mode} (mode : SackProof.modeOf m = s.tcp.mode) {recover : U64}
    (point : recover.val = (controlOf g.control).recover) :
    ∃ c2 b2 flow2, (do
        let b2 ← match m with
          | sack.Mode.Ordinary => ok true
          | sack.Mode.Recovery => ok false
          | sack.Mode.AfterTimeout => ok false
        if b2 then ok (g.control, b1, flowOf g row)
        else if recover <= una then do
            let tcc1 ← sack.bbr.set_phase g.control tcp.TcpPhase.CongestionAvoidance
            let flow3 ← bbr.Bbr.restore_cwnd st { flowOf g row with recovering := false }
            ok (tcc1, { b1 with again := 0#u64 }, flow3)
          else ok (g.control, b1, flowOf g row)) = ok (c2, b2, flow2) ∧
      Amid { g1 with control := c2 } b2 { row with state := st, first := k, packets := ps } flow2 tm N v (ended s (heard s ack now).1 ack) ∧
      b2.high_rxt = b.high_rxt := by
  obtain ⟨r, reno⟩ := h.reno
  have toCore := h.toCore
  have t1 : s.tcp.una = g.highest_ack.val := by rw [h.tcp]; rfl
  have t2 : s.tcp.nxt = g.next_sequence.val := by rw [h.tcp]; rfl
  have r0 : (controlOf g.control).recover = r.recovery_high_sequence.val := by rw [reno]; rfl
  have p0 : (controlOf g.control).phase = TcpProof.phaseOf r.phase := by rw [reno]; rfl
  have busy := busy_iff g b tm
  rw [← h.tcp, p0, r0] at busy
  have rep := t.rep toCore reno
  have gen := t.gen
  obtain ⟨srtt, var, rto, rfl⟩ := gen
  have board := t.board
  obtain ⟨q, a, rfl⟩ := board
  have held : ∀ p ∈ (arrivedAt s ack now).1.packets, isSacked (SackProof.Ring.view q) p.start → p.isDelivered = true := by
    have view : SackProof.Ring.view q = sackedOf s ack := view
    rw [view]
    have within := t.within
    have edges := t.edges
    dsimp only at within edges
    rw [view] at within edges
    exact arrivedAt_held toCore now (by rw [← hu, t2]; exact t.high) (by rw [t2]; exact within.high) edges
  have w := whole
  have e := heard_eq s ack now
  -- a recovery that goes on, or none
  have stay : (s.tcp.mode = .ordinary ∨ una.val < r.recovery_high_sequence.val) → ended s (heard s ack now).1 ack = (heard s ack now).1 →
      Amid { toldGen g una srtt var rto with control := g.control } { b with ranges := q, again := a } { row with state := st, first := k, packets := ps }
        (flowOf g row) tm N v (ended s (heard s ack now).1 ack) := by
    intro way same'
    rw [same', e]
    have rep := rep r.phase a (.inl ⟨rfl, rfl, by rw [← h.tcp]; exact way⟩)
    have shape : ({ toldGen g una srtt var rto with control := .Reno { r with phase := r.phase } } : Gen) = toldGen g una srtt var rto := by
      show ({ toldGen g una srtt var rto with control := .Reno r } : Gen) = _
      rw [← reno]; rfl
    rw [shape] at rep
    have poured : pour (toldGen g una srtt var rto) (flowOf g row).cwnd = toldGen g una srtt var rto := by
      rw [pour_reno (g := toldGen g una srtt var rto) (r := r) reno]
      show { toldGen g una srtt var rto with control := .Reno { r with cwnd_bytes := windowIn g.control } } = _
      rw [reno]
      show ({ toldGen g una srtt var rto with control := .Reno r } : Gen) = _
      rw [← reno]; rfl
    have flag : (flowOf g row).recovering = decide (TcpProof.phaseOf r.phase = .recovery ∨ una.val < r.recovery_high_sequence.val) := by
      show decide _ = _
      rw [p0, r0]
      refine decide_eq_decide.mpr ⟨fun x => ?_, fun x => ?_⟩
      · rcases way with y | y
        · exact absurd y (busy.mpr x)
        · exact .inr y
      · rcases x with y | y
        · exact .inl y
        · exact .inr (Nat.lt_of_le_of_lt t.low y)
    have tells : Tells (flowOf g row) (toldTcp s ack now) := by
      have := tells_flow (g := toldGen g una srtt var rto) (b := { b with ranges := q, again := a }) (tm := tm) rep ⟨r, reno⟩ row
      rw [t.tcp] at this
      have eq : flowOf (toldGen g una srtt var rto) row = flowOf g row := by
        have flag' : (flowOf (toldGen g una srtt var rto) row).recovering = (flowOf g row).recovering := by
          rw [flag]
          show decide ((controlOf g.control).phase = _ ∨ una.val < (controlOf g.control).recover) = _
          rw [p0, r0]
        unfold flowOf at flag' ⊢
        dsimp only at flag'
        rw [bbr.Flow.mk.injEq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, flag'⟩
      rwa [eq] at this
    have room' : Room N v v { (arrivedAt s ack now).1 with tcp := toldTcp s ack now } := by
      refine room.tell ?_ ?_
      · show s.tcp.control.smss = (arrivedAt s ack now).1.tcp.control.smss
        rw [arrivedAt_tcp]
      · have := room.cwnd
        show s.tcp.control.window ≤ N
        have eq : (arrivedAt s ack now).1.cwnd = s.tcp.control.window := by
          show (arrivedAt s ack now).1.tcp.control.window = _
          rw [arrivedAt_tcp]
        rwa [eq] at this
    refine ⟨mid_of (r := r) rep reno ?_ ?_ ?_ (room'.counted (Nat.zero_le _) (Nat.zero_le _)) place h.last t.edge h.nxt h.high h.point t.edges held h.limited, room'⟩
    · show toldTcp s ack now = senderOf (pour (toldGen g una srtt var rto) (flowOf g row).cwnd) _ tm
      rw [poured]; exact t.tcp.symm
    · unfold flowOf at flag ⊢
      dsimp only at flag
      rw [bbr.Flow.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      show decide _ = decide ((controlOf g.control).phase = _ ∨ una.val < (controlOf g.control).recover)
      rw [flag, p0, r0]
    · exact w.tell rfl rfl rfl rfl tells
  have control : (heard s ack now).1.tcp.control = s.tcp.control := by rw [e]; rfl
  have tc : s.tcp.control = .reno (TcpProof.renoOf r) := by rw [h.tcp]; show controlOf g.control = _; rw [reno]; rfl
  have recoverEq : (heard s ack now).1.tcp.control.recover = r.recovery_high_sequence.val := by rw [control, tc]; rfl
  have rv : recover.val = r.recovery_high_sequence.val := point.trans r0
  by_cases c0 : s.tcp.mode = .ordinary
  · have hm : m = .Ordinary := by
      rw [c0] at mode
      cases m <;> first | rfl | cases mode
    have same' : ended s (heard s ack now).1 ack = (heard s ack now).1 := by unfold ended; rw [ite_eq_right (fun x => x.1 c0)]
    exact ⟨g.control, _, _, by
      rw [hm]
      show Std.bind (ok true) _ = _
      rw [bind_ok, ite_eq_left rfl], stay (.inl c0) same', rfl⟩
  have no : ∀ {β : Type} (F : Bool → Result β), (Std.bind (match m with
        | sack.Mode.Ordinary => ok true
        | sack.Mode.Recovery => ok false
        | sack.Mode.AfterTimeout => ok false) F) = F false := by
    intro β F
    revert mode
    cases m <;> intro mode
    · exact absurd mode.symm c0
    · exact bind_ok _ _
    · exact bind_ok _ _
  by_cases c1 : recover ≤ una
  swap
  · have c1' : una.val < r.recovery_high_sequence.val := by rw [← rv]; exact Nat.lt_of_not_le c1
    have same' : ended s (heard s ack now).1 ack = (heard s ack now).1 := by
      unfold ended; rw [ite_eq_right (fun x => by have := x.2; rw [recoverEq, ← hu] at this; omega)]
    exact ⟨g.control, _, _, by
      refine (no _).trans ?_
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right c1], stay (.inr c1') same', rfl⟩
  · have c1' : r.recovery_high_sequence.val ≤ una.val := by rw [← rv]; exact c1
    have rep := rep .CongestionAvoidance 0#u64 (.inr ⟨rfl, rfl, c1'⟩)
    have past : ended s (heard s ack now).1 ack = ((heard s ack now).1.withReno fun r => { r with phase := .avoidance }).restoreCwnd := by
      unfold ended; rw [ite_eq_left ⟨c0, by rw [recoverEq, ← hu]; exact c1'⟩]
    let r2 : tcp.TcpReno := { r with phase := .CongestionAvoidance }
    let g2 : Gen := { toldGen g una srtt var rto with control := .Reno r2 }
    let b2 : Board := { b with ranges := q, again := 0#u64 }
    have tcp2 : ((heard s ack now).1.withReno fun r => { r with phase := .avoidance }) = { (arrivedAt s ack now).1 with tcp := senderOf g2 b2 tm } := by
      unfold BbrSpec.Sender.withReno
      rw [control, tc]
      dsimp only
      rw [e]
      dsimp only
      rw [← t.tcp]
      rfl
    have idle : (senderOf g2 b2 tm).mode = .ordinary := by
      by_contra x
      rcases (busy_iff _ _ _).mp x with y | y
      · cases y
      · have : una.val < r.recovery_high_sequence.val := y; omega
    have tells : Tells { flowOf g row with recovering := false } (senderOf g2 b2 tm) := by
      refine ⟨⟨_, rfl⟩, h.toCore.whole.stands.choose_spec.2.tcp.smss |> fun x => ?_, ?_, ?_⟩
      · show r.mss_bytes.val = g.mss_bytes.val
        have := h.rep.mss
        rw [reno] at this; exact this.symm
      · show r.cwnd_bytes.val = (windowIn g.control).val
        rw [reno]; rfl
      · rw [idle]; rfl
    have w2 : Whole st { flowOf g row with recovering := false } ps k.val row.end.val { (arrivedAt s ack now).1 with tcp := senderOf g2 b2 tm } :=
      w.tell rfl rfl rfl rfl tells
    have room2 : Room N v v { (arrivedAt s ack now).1 with tcp := senderOf g2 b2 tm } := by
      have rs : s.tcp.control.smss = r.mss_bytes.val := by rw [tc]; rfl
      have rw' : s.tcp.control.window = r.cwnd_bytes.val := by rw [tc]; rfl
      refine room.tell ?_ ?_
      · show r.mss_bytes.val = (arrivedAt s ack now).1.tcp.control.smss
        rw [arrivedAt_tcp, rs]
      · have := room.cwnd
        show r.cwnd_bytes.val ≤ N
        have eq : (arrivedAt s ack now).1.cwnd = s.tcp.control.window := by
          show (arrivedAt s ack now).1.tcp.control.window = _
          rw [arrivedAt_tcp]
        rwa [eq, rw'] at this
    obtain ⟨flow3, run, w3, room3, own⟩ := success (restore_cwnd_whole w2 room2)
    have poured := poured_tcp (s := { (arrivedAt s ack now).1 with tcp := senderOf g2 b2 tm }) (f := flow3) (r := r2) rfl (Poured.setCwnd _ _) (by
      obtain ⟨l, -, i⟩ := w3.stands
      exact i.tcp.cwnd)
    refine ⟨.Reno r2, b2, flow3, ?_, ?_, rfl⟩
    · refine (no _).trans ?_
      rw [ite_eq_right Bool.false_ne_true, ite_eq_left c1, reno]
      show Std.bind (ok (tcp.TcpCongestionControl.Reno r2)) _ = _
      rw [bind_ok, run, bind_ok]
    · rw [past, tcp2]
      refine ⟨mid_of (g := g2) (b := b2) (r := r2) rep rfl ?_ ?_ w3 (room3.counted (Nat.zero_le _) (Nat.zero_le _)) place h.last t.edge h.nxt h.high ?_ t.edges ?_ h.limited, room3⟩
      · rw [pour_reno (r := r2) rfl]
        exact poured
      · rw [own]
        unfold flowOf
        rw [bbr.Flow.mk.injEq]
        refine ⟨rfl, rfl, rfl, rfl, rfl, (decide_eq_false ?_).symm⟩
        exact fun x => absurd idle ((busy_iff _ _ tm).mpr x)
      · have := h.point; rw [r0] at this; exact this
      · intro p hp
        have : p ∈ (arrivedAt s ack now).1.packets := by
          have same' : ({ (arrivedAt s ack now).1 with tcp := senderOf g2 b2 tm } : Sender).restoreCwnd.packets = (arrivedAt s ack now).1.packets :=
            (idle_setCwnd _ _).2.2
          rwa [same'] at hp
        exact held p this

end BbrProof
