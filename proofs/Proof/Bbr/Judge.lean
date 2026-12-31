import Proof.Bbr.Settle

/-!
# The losses that an ACK finds, and the start of a recovery

`found_spec`: every packet in flight that `IsLost` covers is marked. `enter_spec`: the recovery starts.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf modeOf)
open SackSpec (isSacked isLost)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n v : ℕ} {s : Sender}

/-! ## Which packets are lost -/

theorem lost_end_loop_spec {una nxt : ℕ} {rs : List SackSpec.Range} (st : SackProof.Stands b una nxt rs) (last m : U64) (pos : 0 < m.val)
    (top : last.val = divUp nxt m.val) : ∀ (k : ℕ) (e : U64), last.val - e.val = k → e.val ≤ last.val →
    ∃ e', sack.bbr.lost_end_loop b last m e = ok e' ∧ e.val ≤ e'.val ∧ e'.val ≤ last.val ∧
      (∀ i, e.val ≤ i → i < e'.val → isLost m.val rs (i * m.val) = true) ∧ (e'.val < last.val → isLost m.val rs (e'.val * m.val) = false) := by
  intro k
  induction k with
  | zero =>
    intro e hk le
    have c : ¬ e < last := fun c => by have : e.val < last.val := c; omega
    exact ⟨e, by rw [sack.bbr.lost_end_loop.eq_def, ite_eq_right c], le_rfl, le, fun i _ _ => by omega, fun x => by omega⟩
  | succ k ih =>
    intro e hk le
    have c : e.val < last.val := by omega
    have below : e.val * m.val < nxt := (lt_divUp pos).mp (by rw [← top]; exact c)
    have word := st.word
    obtain ⟨x, r1, v1⟩ := mul64 (x := e) (y := m) (by scalar_tac)
    have r2 := SackProof.is_lost_spec st x m (by rw [v1]; exact below)
    rw [v1] at r2
    rw [sack.bbr.lost_end_loop.eq_def, ite_eq_left (show e < last from c), r1, bind_ok, r2, bind_ok]
    cases d : isLost m.val rs (e.val * m.val) with
    | false => exact ⟨e, by rw [ite_eq_right Bool.false_ne_true], le_rfl, le, fun i _ _ => by omega, fun _ => d⟩
    | true =>
      have big := u64_lt last
      obtain ⟨e1, r3, v3⟩ := add64 (x := e) (y := 1#u64) (by show _ + 1 < _; omega)
      have v3 : e1.val = e.val + 1 := v3
      obtain ⟨e', run, h1, h2, h3, h4⟩ := ih e1 (by omega) (by omega)
      refine ⟨e', by rw [ite_eq_left rfl, r3, bind_ok, run], by omega, h2, fun i l1 l2 => ?_, h4⟩
      by_cases same' : i = e.val
      · rw [same']; exact d
      · exact h3 i (by omega) l2

/-- `markLost` asks only about packets in flight. -/
theorem markLost_congr {q q' : BbrSpec.Packet → Bool} (now : ℕ) (same : ∀ p ∈ s.packets, (p.inFlight && q p) = (p.inFlight && q' p)) :
    s.markLost q now = s.markLost q' now ∧ victims s q = victims s q' := by
  have e1 : (s.packets.filter fun p => p.inFlight && q p) = s.packets.filter fun p => p.inFlight && q' p := List.filter_congr same
  have e2 : (s.packets.map fun p => if (p.inFlight && q p) then { p with isLost := true } else p) =
      s.packets.map fun p => if (p.inFlight && q' p) then { p with isLost := true } else p := List.map_congr_left fun p hp => by rw [same p hp]
  refine ⟨?_, e1⟩
  unfold BbrSpec.Sender.markLost
  dsimp only
  rw [e1, e2]

theorem handleLostPacket_packets (now : ℕ) (s : Sender) (q : BbrSpec.Packet) : (s.handleLostPacket now q).packets = s.packets := by
  have noted : ∀ s : Sender, s.noteLoss.packets = s.packets := by
    intro s; unfold BbrSpec.Sender.noteLoss BbrSpec.Sender.saveCwnd; dsimp only; split <;> rfl
  have high : ∀ (s : Sender) t x, (s.handleInflightTooHigh t x now).packets = s.packets := by
    intro s t x; unfold BbrSpec.Sender.handleInflightTooHigh; dsimp only; split <;> split <;> rfl
  unfold BbrSpec.Sender.handleLostPacket
  dsimp only
  split
  · rw [noted]
  · split
    · rw [high, noted]
    · rw [noted]

theorem markLost_packets (s : Sender) (q : BbrSpec.Packet → Bool) (now : ℕ) : (s.markLost q now).packets =
    s.packets.map fun p => if p.inFlight && q p then { p with isLost := true } else p := by
  unfold BbrSpec.Sender.markLost
  dsimp only
  suffices ∀ (l : List BbrSpec.Packet) (t : Sender), (l.foldl (BbrSpec.Sender.handleLostPacket now) t).packets = t.packets from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => intro t; rw [List.foldl_cons, ih, handleLostPacket_packets]

/-- Another state of BBR beside the same sender and the same scoreboard. -/
theorem Mid.state (h : Mid g b row flow tm n s) {st : bbr.Bbr} {ps : bbr.packets.Packets} {n' : ℕ} {s' : Sender} (tcp : s'.tcp = s.tcp)
    (whole : Whole st flow ps row.first.val row.end.val s') (room : Room n' 0 0 s')
    (held : ∀ p ∈ s'.packets, ∃ p0 ∈ s.packets, p0.start = p.start ∧ (p0.isDelivered = true → p.isDelivered = true)) :
    Mid g b { row with state := st, packets := ps } flow tm n' s' := by
  obtain ⟨c, f⟩ := h
  refine ⟨⟨c.rep, c.reno, tcp.trans c.tcp, ?_, room, c.first, c.last, c.una, c.nxt, c.high, c.point, c.ranges, ?_, c.limited⟩, f⟩
  · have : flowOf (pour g flow.cwnd) { row with state := st, packets := ps } = flow := f.symm
    rw [this]; exact whole
  · rw [tcp]
    intro p hp is
    obtain ⟨p0, h0, e, d⟩ := held p hp
    exact d (c.held p0 h0 (by rw [e]; exact is))

/-- **The packets that the scoreboard shows as lost are marked.** -/
theorem found_spec (h : Amid g b row flow tm n v s) (now : U64) (early : now.val ≤ lastTime) (budget : n + s.packets.length * (s.smss + 2) ≤ topBudget) :
    ∃ e st ps, sack.bbr.lost_end g b row = ok e ∧ bbr.Bbr.lose_below row.state flow row.packets row.first e now = ok (st, ps) ∧
      Amid g b { row with state := st, packets := ps } flow tm (n + s.packets.length * (s.smss + 2)) v (s.markLost (missing s) now.val) := by
  obtain ⟨mid, room⟩ := h
  have c := mid.core
  have m := c.smss
  obtain ⟨r, reno⟩ := c.record
  have poured := pour_reno reno flow.cwnd
  have f := mid.flow
  have m0 : (pour g flow.cwnd).mss_bytes = g.mss_bytes := by rw [poured]
  have m1 : flow.smss = g.mss_bytes := by rw [f, poured]; rfl
  rw [m0] at m
  have pos : 0 < g.mss_bytes.val := by have := room.least; omega
  have w := c.whole
  rw [← f] at w
  have stands := c.unpoured.stands
  have last := c.last
  rw [poured] at last
  have last : row.end.val = divUp g.next_sequence.val g.mss_bytes.val := last
  have sacked : s.tcp.sacked = SackProof.Ring.view b.ranges := by rw [c.tcp]; rfl
  have low : row.first.val ≤ row.end.val := by
    rw [last, c.first, poured]
    exact divUp_mono stands.le
  have x := max_word row.first row.state.examined
  have r1 : lift (core.cmp.impls.OrdU64.max row.first row.state.examined) = ok (core.cmp.impls.OrdU64.max row.first row.state.examined) := rfl
  obtain ⟨e, r2, h1, h2, h3, h4⟩ := lost_end_loop_spec stands row.end g.mss_bytes pos last _ (core.cmp.impls.OrdU64.max row.first row.state.examined) rfl
    (by rw [x]; exact Nat.max_le.mpr ⟨low, w.below⟩)
  rw [x] at h1 h3
  have count : row.end.val - row.first.val = s.packets.length := by rw [w.packets]; simp [window]
  let q : BbrSpec.Packet → Bool := fun p => !p.again && decide (p.start < e.val * g.mss_bytes.val)
  obtain ⟨⟨st, ps⟩, r3, w', room'⟩ := success (lose_below_spec w room (by rw [count, m1, ← m]; exact budget) row.first e now rfl h2 early q (by
    intro i _ _
    show (!_ && decide (i * flow.smss.val < e.val * g.mss_bytes.val)) = _
    rw [m1]
    congr 1
    exact decide_eq_decide.mpr (Nat.mul_lt_mul_right pos)))
  dsimp only at w' room'
  obtain ⟨same', less⟩ := markLost_congr (s := s) (q := missing s) (q' := q) now.val (by
    intro p hp
    rw [w.packets] at hp
    obtain ⟨i, l1, l2, rfl⟩ := mem_window hp
    cases d : (packetAt flow row.packets i).inFlight with
    | false => rfl
    | true =>
      rw [Bool.true_and, Bool.true_and]
      show (!_ && isLost s.smss s.tcp.sacked (i * flow.smss.val)) = (!_ && decide (i * flow.smss.val < e.val * g.mss_bytes.val))
      cases a : (packetAt flow row.packets i).again with
      | true => rfl
      | false =>
        rw [Bool.not_false, Bool.true_and, Bool.true_and, m1, m, sacked]
        have in' : row.state.examined.val ≤ i := by
          by_contra x
          have := w.examined i l1 l2 (by omega) d
          rw [a] at this; cases this
        by_cases y : i < e.val
        · rw [h3 i (Nat.max_le.mpr ⟨l1, in'⟩) y, decide_eq_true ((Nat.mul_lt_mul_right pos).mpr y)]
        · rw [decide_eq_false fun z => y ((Nat.mul_lt_mul_right pos).mp z)]
          have no := h4 (by omega)
          by_contra z
          have := SackSpec.lost_below (smss := g.mss_bytes.val) (SackProof.Ring.view b.ranges) (Nat.mul_le_mul_right g.mss_bytes.val (Nat.le_of_not_lt y)) (by simpa using z)
          rw [this] at no; cases no)
  rw [← same'] at w' room'
  have few : (victims s q).length ≤ s.packets.length := List.length_filter_le _ _
  have room' := room'.mono (m := n + s.packets.length * (s.smss + 2)) (by
    rw [m1, ← m]
    have := Nat.mul_le_mul_right (s.smss + 2) few
    omega)
  refine ⟨e, st, ps, by unfold sack.bbr.lost_end; rw [r1, bind_ok]; exact r2, r3, mid.state (markLost_tcp _ _ _) w' (room'.counted (Nat.zero_le _) (Nat.zero_le _)) ?_, room'⟩
  rw [markLost_packets]
  intro p hp
  obtain ⟨p0, h0, rfl⟩ := List.mem_map.mp hp
  refine ⟨p0, h0, ?_⟩
  split <;> exact ⟨rfl, id⟩

/-! ## A recovery starts -/

theorem pour_same (g : Gen) (w : U64) (b : Board) (tm : Option ℕ) : (senderOf (pour g w) b tm).mode = (senderOf g b tm).mode := by
  obtain ⟨p1, p2, -⟩ := pour_mode g w b tm
  have una : (pour g w).highest_ack = g.highest_ack := by unfold pour; rfl
  unfold SackSpec.Sender.mode senderOf
  dsimp only
  rw [p1, p2, una]

theorem first_hole (o : Option sack.Range) (una nxt : U64) : ∃ range : sack.Range, (∀ {β : Type} (F : sack.Range → Result β),
    Std.bind (match o with
      | none => ok ({ start := una, «end» := nxt } : sack.Range)
      | some hole1 => ok hole1) F = F range) ∧ (o.map SackProof.pair).getD (una.val, nxt.val) = (range.start.val, range.end.val) := by
  cases o <;> exact ⟨_, fun F => bind_ok _ _, rfl⟩

/-- **The relation of SACK at the start of a recovery.** -/
theorem rep_entered (rep : Rep g b tm) (lim : b.limited.val = 0) {r : tcp.TcpReno} (reno : g.control = .Reno r)
    (more : g.highest_ack.val < g.next_sequence.val) (j : U64) :
    Rep { g with control := .Reno { r with phase := .FastRecovery, recovery_high_sequence := g.next_sequence } }
      { b with again := 0#u64, high_rxt := g.highest_ack, rescue := j } tm := by
  have so := rep.sound
  have rec' : (senderOf { g with control := .Reno { r with phase := .FastRecovery, recovery_high_sequence := g.next_sequence } }
    { b with again := 0#u64, high_rxt := g.highest_ack, rescue := j } tm).mode = .recovery := SackSpec.Sender.mode_recovery.mpr rfl
  have ready := rep.ready
  rw [reno] at ready
  have mss := rep.mss
  rw [reno] at mss
  refine ⟨rep.good, ⟨so.una, so.nxt, so.board, ?_, ?_, fun _ => more, fun _ => so.una, fun x => by rw [rec'] at x; cases x⟩, ready, mss, rep.room, ?_⟩
  · show b.limited.val ≤ _; rw [lim]; exact Nat.zero_le _
  · have := so.smss
    rw [show (senderOf g b tm).smss = r.mss_bytes.val by show (controlOf g.control).smss = _; rw [reno]; rfl] at this
    exact this
  · rw [rec', ite_eq_right (by decide)]
    exact (SackSpec.bare_above le_rfl).symm

/-- `OnEnterFastRecovery`. -/
theorem enter_recovery (h : Amid g b row flow tm n v s) (more : g.highest_ack.val < g.next_sequence.val) : ∃ st g' b',
    bbr.Bbr.save_cwnd row.state flow = ok st ∧ sack.bbr.enter g b = ok (g', b') ∧ g' = { g with control := g'.control } ∧
      Amid g' b' { row with state := st } { flow with recovering := true } tm n v s.enterRecovery := by
  obtain ⟨mid, room⟩ := h
  have c := mid.core
  obtain ⟨r, reno⟩ := c.record
  have poured := pour_reno reno flow.cwnd
  have f := mid.flow
  have w := c.whole
  rw [← f] at w
  have rep := c.unpoured
  have stcp := c.tcp
  have m := c.smss
  rw [poured] at m
  have m : s.smss = g.mss_bytes.val := m
  obtain ⟨st, r1, w1, room1⟩ := success (save_cwnd_whole w room)
  -- the first segment
  obtain ⟨o, r2, hole⟩ := SackProof.unsacked_spec rep g.highest_ack
  have same' : core.cmp.impls.OrdU64.max g.highest_ack g.highest_ack = g.highest_ack := UScalar.eq_of_val_eq (by rw [max_word]; omega)
  rw [same'] at r2
  have bounds := SackSpec.Sender.first_bounds rep.sound more
  have t1 : (senderOf g b tm).una = g.highest_ack.val := rfl
  have t2 : (senderOf g b tm).nxt = g.next_sequence.val := rfl
  rw [t1, t2, ← hole] at bounds
  obtain ⟨range, r3, pair'⟩ := first_hole o g.highest_ack g.next_sequence
  rw [pair'] at bounds
  dsimp only at bounds
  obtain ⟨i, r4, v4⟩ := sub64 (x := range.end) (y := range.start) (by omega)
  have v5 := min_word g.mss_bytes i
  have big := u64_lt g.next_sequence
  obtain ⟨j, r6, v6⟩ := add64 (x := range.start) (y := core.cmp.impls.OrdU64.min g.mss_bytes i) (by rw [v5]; omega)
  have first : j.val = min (range.start.val + g.mss_bytes.val) range.end.val := by rw [v6, v5]; omega
  let r' : tcp.TcpReno := { r with phase := .FastRecovery, recovery_high_sequence := g.next_sequence }
  let g' : Gen := { g with control := .Reno r' }
  let b' : Board := { b with again := 0#u64, high_rxt := g.highest_ack, rescue := j }
  have zero : (0#u64 : U64).val = 0 := rfl
  have so := rep.sound
  have rec' : (senderOf g' b' tm).mode = .recovery := SackSpec.Sender.mode_recovery.mpr rfl
  have rep' : Rep g' b' tm := rep_entered rep (by rw [c.limited]) reno more _
  have flow' : ({ flow with recovering := true } : bbr.Flow) = ⟨row.seed, row.key, g.mss_bytes, g.total_bytes, flow.cwnd,
      decide ((controlOf g'.control).phase = .recovery ∨ g'.highest_ack.val < (controlOf g'.control).recover)⟩ := by
    have e : decide ((controlOf g'.control).phase = .recovery ∨ g'.highest_ack.val < (controlOf g'.control).recover) = true := decide_eq_true (.inl rfl)
    rw [e]
    conv_lhs => rw [f, poured]
    rfl
  have tc : s.tcp.control = .reno (TcpProof.renoOf { r with cwnd_bytes := flow.cwnd }) := by rw [stcp, poured]; rfl
  have shape : s.enterRecovery = { s.saveCwnd with tcp := senderOf (pour g' flow.cwnd) b' tm } := by
    have unsacked : (s.tcp.unsacked s.tcp.una).getD (s.tcp.una, s.tcp.nxt) = (range.start.val, range.end.val) := by
      rw [← pair', hole, stcp, poured]; rfl
    have s1 : s.saveCwnd.tcp = s.tcp := rfl
    unfold BbrSpec.Sender.enterRecovery BbrSpec.Sender.withReno
    dsimp only
    rw [s1, tc]
    dsimp only
    rw [unsacked]
    have up : (s.tcp.upTo (range.start.val, range.end.val)).2 = j.val := by
      rw [first, ← m]; rfl
    rw [up, stcp, poured, pour_reno (g := g') (r := r') rfl]
    rfl
  have rs : s.tcp.control.smss = r.mss_bytes.val := by rw [tc]; rfl
  have cw : s.tcp.control.window = flow.cwnd.val := by rw [tc]; rfl
  have p' := pour_reno (g := g') (r := r') rfl flow.cwnd
  have tells : Tells { flow with recovering := true } (senderOf (pour g' flow.cwnd) b' tm) := by
    refine ⟨⟨_, by rw [p']; rfl⟩, ?_, by rw [p']; rfl, ?_⟩
    · rw [p']
      show r.mss_bytes.val = flow.smss.val
      rw [← rs]
      show s.smss = _
      rw [m, f, poured]; rfl
    · rw [pour_same, rec']; rfl
  have w2 : Whole st { flow with recovering := true } row.packets row.first.val row.end.val s.enterRecovery := by
    rw [shape]; exact w1.tell rfl rfl rfl rfl tells
  have room2 : Room n v v s.enterRecovery := by
    rw [shape]
    refine room1.tell ?_ ?_
    · rw [p']; exact rs.symm
    · rw [p']
      have := room.cwnd
      show flow.cwnd.val ≤ n
      rw [← cw]; exact this
  refine ⟨st, g', b', r1, ?_, rfl, mid_of (g := g') (b := b') (r := r') rep' rfl (by rw [shape]) flow' w2 (room2.counted (Nat.zero_le _) (Nat.zero_le _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c.limited, room2⟩
  · unfold sack.bbr.enter
    rw [r2, bind_ok]
    have p1 : sack.bbr.set_phase g.control .FastRecovery = ok (.Reno { r with phase := .FastRecovery }) := by rw [reno]; rfl
    have p2 : tcp.TcpCongestionControl.set_recovery_high_sequence (.Reno { r with phase := .FastRecovery }) g.next_sequence = ok (.Reno r') := rfl
    refine (r3 _).trans ?_
    rw [p1, bind_ok, p2, bind_ok, r4, bind_ok]
    rw [show lift (core.cmp.impls.OrdU64.min g.mss_bytes i) = ok (core.cmp.impls.OrdU64.min g.mss_bytes i) from rfl, bind_ok, r6, bind_ok]
  · have := c.first; rw [poured] at this; exact this
  · have := c.last; rw [poured] at this; exact this
  · have := c.una; rw [poured] at this; exact this
  · have := c.nxt; rw [poured] at this; exact this
  · have := c.una; rw [poured] at this; exact this
  · have := c.nxt; rw [poured] at this; exact this
  · have := c.ranges; rw [poured] at this; exact this
  · rw [shape]
    have := c.held
    rw [stcp] at this
    exact this

/-- **A recovery starts, if the ACK reports new octets above SND.UNA, SND.UNA is lost, and there is no recovery.** -/
theorem enter_spec (h : Amid g b row flow tm n v s) (fresh : Bool) (more : fresh = true → g.highest_ack.val < g.next_sequence.val) (before : sack.Mode) :
    ∃ (g' : Gen) (b' : Board) (st : bbr.Bbr) (flow' : bbr.Flow), ((if fresh then do
          let b5 ← match before with
            | sack.Mode.Ordinary => ok false
            | sack.Mode.Recovery => ok true
            | sack.Mode.AfterTimeout => ok false
          if b5 then ok (g, b, row.state, flow)
          else do
            let m ← sack.mode g
            let b6 ← match m with
              | sack.Mode.Ordinary => ok true
              | sack.Mode.Recovery => ok false
              | sack.Mode.AfterTimeout => ok false
            if b6 then do
              let b7 ← sack.SackSender.is_lost b g.highest_ack flow.smss
              let (tg, ss, b8, b9) ← (if b7 then do
                  let b10 ← bbr.Bbr.save_cwnd row.state flow
                  let (sender2, board4) ← sack.bbr.enter g b
                  ok (sender2, board4, b10, true)
                else ok (g, b, row.state, flow.recovering) : Result (Gen × Board × bbr.Bbr × Bool))
              ok (tg, ss, b8, { flow with recovering := b9 })
            else ok (g, b, row.state, flow)
        else ok (g, b, row.state, flow)) : Result (Gen × Board × bbr.Bbr × bbr.Flow)) = ok (g', b', st, flow') ∧ g' = { g with control := g'.control } ∧
      Amid g' b' { row with state := st } flow' tm n v
        (if modeOf before ≠ .recovery ∧ s.tcp.mode = .ordinary ∧ fresh = true ∧ isLost s.smss s.tcp.sacked g.highest_ack.val then s.enterRecovery else s) := by
  have stay : ¬ (modeOf before ≠ .recovery ∧ s.tcp.mode = .ordinary ∧ fresh = true ∧ isLost s.smss s.tcp.sacked g.highest_ack.val) →
      Amid g b { row with state := row.state } flow tm n v (if modeOf before ≠ .recovery ∧ s.tcp.mode = .ordinary ∧ fresh = true ∧
        isLost s.smss s.tcp.sacked g.highest_ack.val then s.enterRecovery else s) := fun x => by rw [ite_eq_right x]; exact h
  cases fresh with
  | false => exact ⟨g, b, row.state, flow, by rw [ite_eq_right Bool.false_ne_true], rfl, stay fun x => by cases x.2.2.1⟩
  | true =>
    have more := more rfl
    have c := h.mid.core
    have stcp := c.tcp
    obtain ⟨r, reno⟩ := c.record
    have poured := pour_reno reno flow.cwnd
    have sm : flow.smss.val = s.smss := by rw [c.smss, h.mid.flow, poured]; rfl
    have sacked : s.tcp.sacked = SackProof.Ring.view b.ranges := by rw [stcp]; rfl
    have mode' : s.tcp.mode = (senderOf g b tm).mode := by rw [stcp, pour_same]
    obtain ⟨m, r1, v1⟩ := SackProof.mode_spec g b tm
    have r2 := SackProof.is_lost_spec c.unpoured.stands g.highest_ack flow.smss more
    rw [sm, ← sacked] at r2
    rw [ite_eq_left rfl]
    by_cases e0 : before = .Recovery
    · subst e0
      refine ⟨g, b, row.state, flow, ?_, rfl, stay fun x => x.1 rfl⟩
      show Std.bind (ok true) _ = _
      rw [bind_ok, ite_eq_left rfl]
    have no : modeOf before ≠ .recovery := by cases before <;> first | exact absurd rfl e0 | decide
    have first : ∀ {β : Type} (F : Bool → Result β), Std.bind (match before with
            | sack.Mode.Ordinary => ok false
            | sack.Mode.Recovery => ok true
            | sack.Mode.AfterTimeout => ok false) F = F false := by
      intro β F
      cases before
      · exact bind_ok _ _
      · exact absurd rfl e0
      · exact bind_ok _ _
    by_cases e1 : m = .Ordinary
    swap
    · refine ⟨g, b, row.state, flow, ?_, rfl, stay fun x => ?_⟩
      · refine (first _).trans ?_
        rw [ite_eq_right Bool.false_ne_true, r1, bind_ok]
        cases m
        · exact absurd rfl e1
        · show Std.bind (ok false) _ = _
          rw [bind_ok, ite_eq_right Bool.false_ne_true]
        · show Std.bind (ok false) _ = _
          rw [bind_ok, ite_eq_right Bool.false_ne_true]
      · have := x.2.1
        rw [mode', ← v1] at this
        cases m <;> first | exact e1 rfl | cases this
    subst e1
    have ord : s.tcp.mode = .ordinary := by rw [mode', ← v1]; rfl
    cases lost : isLost s.smss s.tcp.sacked g.highest_ack.val with
    | false =>
      refine ⟨g, b, row.state, flow, ?_, rfl, by rw [ite_eq_right fun x => by cases x.2.2.2]; exact h⟩
      refine (first _).trans ?_
      rw [ite_eq_right Bool.false_ne_true, r1, bind_ok]
      show Std.bind (ok true) _ = _
      rw [bind_ok, ite_eq_left rfl, r2, bind_ok, lost, ite_eq_right Bool.false_ne_true, bind_ok]
      rfl
    | true =>
      obtain ⟨st, g', b', r3, r4, frame, amid⟩ := enter_recovery h more
      refine ⟨g', b', st, { flow with recovering := true }, ?_, frame, by rw [ite_eq_left ⟨no, ord, rfl, rfl⟩]; exact amid⟩
      refine (first _).trans ?_
      rw [ite_eq_right Bool.false_ne_true, r1, bind_ok]
      show Std.bind (ok true) _ = _
      rw [bind_ok, ite_eq_left rfl, r2, bind_ok, lost, ite_eq_left rfl, r3, bind_ok, r4, bind_ok]
      simp only [uncurry_apply_pair, bind_ok]

end BbrProof
