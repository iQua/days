import Proof.Bbr.Judge
import Proof.Bbr.Begin
import Proof.Bbr.Poured

/-!
# An ACK

`on_ack_joined` says that `on_ack` of `executor/src/sack/bbr.rs` is that of [Spec](Spec.lean).
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf modeOf ackOf segmentOf timerAfter)
open SackSpec (Ack isLost)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n v : ℕ} {s : Sender}

/-- **The model, the pacing rate and the window.** -/
theorem updated_spec (h : Amid g b row flow tm n v s) (budget : n + 4 + v ≤ topBudget) {r : bbr.Sample} {rs : BbrSpec.Sample} (sm : Samples r rs)
    (room : SampleRoom n v (s.generateRateSample rs).2) (found now : U64) (small : found.val ≤ topBudget) (early : now.val ≤ lastTime) :
    ∃ st flow' r', bbr.Bbr.update_on_ack row.state flow r found now = ok (st, flow', r') ∧
      Mid g b { row with state := st } flow' tm (n + 4 + v) (s.updateOnAck rs found.val now.val) := by
  obtain ⟨mid, room0⟩ := h
  have c := mid.core
  obtain ⟨r0, reno⟩ := c.record
  have poured := pour_reno reno flow.cwnd
  have f := mid.flow
  have w := c.whole
  rw [← f] at w
  obtain ⟨⟨st, flow', r'⟩, run, w1, room1⟩ := success (update_on_ack_whole w room0 budget sm room found small now early)
  have own : Own flow flow' := update_on_ack_own run
  dsimp only at w1 room1
  have stcp := c.tcp
  have tc : s.tcp.control = .reno (TcpProof.renoOf { r0 with cwnd_bytes := flow.cwnd }) := by rw [stcp, poured]; rfl
  have tcp1 := poured_tcp (s := s) (f := flow') (r := { r0 with cwnd_bytes := flow.cwnd }) tc (poured_updateOnAck s rs now.val found.val) (by
    obtain ⟨l, -, i⟩ := w1.stands
    exact i.tcp.cwnd)
  have own' : flow'.smss = flow.smss ∧ flow'.total = flow.total := by
    unfold Own at own
    constructor <;> rw [own]
  have packets : (s.updateOnAck rs found.val now.val).packets = s.packets := by
    rw [w1.packets, w.packets, window_congr (f := flow) (f' := flow') own'.1 own'.2]
  refine ⟨st, flow', r', run, mid_of (r := r0) c.unpoured reno ?_ ?_ w1 room1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c.limited⟩
  · rw [tcp1, stcp, poured, pour_reno reno]; rfl
  · rw [own]
    conv_lhs => rw [f, poured]
    rw [reno]; rfl
  · have := c.first; rw [poured] at this; exact this
  · have := c.last; rw [poured] at this; exact this
  · have := c.una; rw [poured] at this; exact this
  · have := c.nxt; rw [poured] at this; exact this
  · have := c.high; rw [poured] at this; exact this
  · have := c.point; rw [poured] at this; rw [reno]; exact this
  · have := c.ranges; rw [poured] at this; exact this
  · rw [packets]
    have := c.held
    rw [stcp] at this
    exact this

theorem Amid.count (h : Amid g b row flow tm n v s) : row.end.val - row.first.val = s.packets.length := h.mid.core.count

theorem then_bind {α β : Type} {M : Result α} {F : α → Result β} {c : α} {X : Result β} (h : M = ok c) (h' : F c = X) : Std.bind M F = X := by
  rw [h, bind_ok, h']

theorem after_bind {α β γ : Type} {M : Result α} {K : α → Result β} {R : β → Result γ} {c : β} {X : Result γ} (h : Std.bind M K = ok c)
    (h' : R c = X) : (Std.bind M fun x => Std.bind (K x) R) = X := by
  have e := Aeneas.Std.bind_assoc_eq M K R
  exact e.symm.trans (then_bind h h')

/-- **An ACK.** -/
theorem on_ack_joined (h : Holds g b row tm n s) (ack : sack.SackAck) (good : Whole.Ack s (ackOf ack)) (now : U64)
    (fits : Within s n (ackCost s) now.val) (rate : RateOk s (ackOf ack) now.val)
    (pace : Paces ((judged s (ackOf ack) now.val).updateOnAck (heard s (ackOf ack) now.val).2 s.checkAppLimited.conn.inflight now.val) now.val)
    (out : alloc.vec.Vec sack.Segment) (empty : out.val = []) :
    ∃ a g' b' row' out', sack.bbr.on_ack g b row ack now out = ok (a, g', b', row', out') ∧
      Holds g' b' row' (timerAfter a (now.val + g'.rto_ns.val) tm) (n + ackCost s) (s.onAck (ackOf ack) now.val).1 ∧
      out'.val.map segmentOf = (s.onAck (ackOf ack) now.val).2 ∧
      g'.total_bytes = g.total_bytes ∧ g'.mss_bytes = g.mss_bytes ∧ g'.ack_size_bytes = g.ack_size_bytes ∧
      g' = { g with
        next_sequence := g'.next_sequence
        highest_ack := g'.highest_ack
        control := g'.control
        bytes_in_flight := g'.bytes_in_flight
        duplicate_acks := g'.duplicate_acks
        recovery_high_sequence := g'.recovery_high_sequence
        srtt_ns := g'.srtt_ns
        rtt_var_ns := g'.rtt_var_ns
        rto_ns := g'.rto_ns } ∧
      row' = { row with state := row'.state, first := row'.first, «end» := row'.end, packets := row'.packets } := by
  have space : out.val.length < Usize.max := by rw [empty]; simp; scalar_tac
  obtain ⟨early, few, budget⟩ := fits
  have c := h.toCore
  have m : s.smss = g.mss_bytes.val := c.smss
  have t1 : s.tcp.una = g.highest_ack.val := by rw [h.tcp]; rfl
  have t2 : s.tcp.nxt = g.next_sequence.val := by rw [h.tcp]; rfl
  unfold ackCost at budget
  have cost : s.packets.length * (3 * s.smss + 2) = s.packets.length * s.smss + s.packets.length * s.smss + s.packets.length * (s.smss + 2) := by ring
  -- SND.UNA and the RTT
  generalize hu : core.cmp.impls.OrdU64.max g.highest_ack (core.cmp.impls.OrdU64.min ack.edge g.next_sequence) = una
  have vu : una.val = edgeOf s (ackOf ack) := by rw [← hu, max_word, min_word]; unfold edgeOf; rw [t1, t2]; rfl
  generalize hr : core.cmp.impls.OrdU64.max (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) 1#u64 = rtt
  have vr : rtt.val = rttOf (ackOf ack) now.val := by rw [← hr, max_word, sat_sub]; rfl
  -- the packets
  obtain ⟨b0, sample0, row1, sample1, blocks, row2, sample2, b1, sample3, r1, r2, r3, r4, r5, r6, frame, inflight, small, samples, plain, newly, whole, room⟩ :=
    hear_spec h ack good now una rtt vu vr (by omega)
  obtain ⟨st2, ps2, rfl⟩ : ∃ st ps, row2 = { row with state := st, packets := ps } := ⟨_, _, frame⟩
  generalize hv : (arrivedAt s (ackOf ack) now.val).2.newlyAcked = v at newly room
  -- the TCP sender
  obtain ⟨srtt, var, rto, k, r7, place, shape⟩ := told_spec c (ackOf ack) now.val una rtt row.first vu vr rfl
  obtain ⟨fresh, board1, r8, flag, view, told⟩ := board_spec c ack good now.val una srtt var rto vu shape
  obtain ⟨before, r9, mode⟩ := SackProof.mode_spec g b tm
  rw [← h.tcp] at mode
  obtain ⟨recover, r10, point⟩ := SackProof.recover_spec g.control
  obtain ⟨c2, board2, flow2, r11, amid2, -⟩ := settle_spec h told vu view place (by rw [place]; exact whole) room mode point
  -- the losses
  have heq := heard_eq s (ackOf ack) now.val
  generalize ht : ended s (heard s (ackOf ack) now.val).1 (ackOf ack) = t at amid2
  have mt : t.smss = s.smss := by
    have := amid2.mid.core.smss
    rw [this, m]
    unfold pour; rfl
  have count : t.packets.length ≤ s.packets.length := by
    have c1 : row.end.val - k.val = t.packets.length := amid2.count
    have c2 := c.count
    have c3 : row.first.val ≤ k.val := by rw [place, c.first]; exact divUp_mono told.low
    omega
  have count' := Nat.mul_le_mul_right (s.smss + 2) count
  obtain ⟨e, st3, ps3, r12, r13, amid3⟩ := found_spec amid2 now early (by rw [mt]; omega)
  rw [mt] at amid3
  -- the start of a recovery
  obtain ⟨g4, board4, st4, flow4, r14, frame4, amid4⟩ := enter_spec amid3 fresh (by
    intro x
    show una.val < g.next_sequence.val
    rw [flag] at x
    unfold reports at x
    rw [decide_eq_true_eq] at x
    by_contra y
    have : sackedOf s (ackOf ack) = [] := by
      rw [← view]
      cases l : SackProof.Ring.view board1.ranges with
      | nil => rfl
      | cons z l' =>
        have w := told.within
        rw [l] at w
        have h1 := w.low z List.mem_cons_self
        have h2 := w.high z List.mem_cons_self
        have h3 := w.sep.2 z List.mem_cons_self
        omega
    rw [this] at x
    exact Nat.not_lt_zero _ x) before
  have judged' : (if modeOf before ≠ .recovery ∧ (t.markLost (missing t) now.val).tcp.mode = .ordinary ∧ fresh = true ∧
      isLost (t.markLost (missing t) now.val).smss (t.markLost (missing t) now.val).tcp.sacked una.val then (t.markLost (missing t) now.val).enterRecovery
      else t.markLost (missing t) now.val) = judged s (ackOf ack) now.val := by
    unfold judged entered
    dsimp only
    rw [ht, mode, flag, vu]
  have amid4 : Amid g4 board4 { row with state := st4, first := k, packets := ps3 } flow4 tm (n + v + t.packets.length * (s.smss + 2)) v
      (judged s (ackOf ack) now.val) := by rw [← judged']; exact amid4
  generalize hN : n + v + t.packets.length * (s.smss + 2) = N at amid4
  -- the model
  have rs2 : (heard s (ackOf ack) now.val).2 = (arrivedAt s (ackOf ack) now.val).2 := by rw [heq]
  have sr : SampleRoom N v ((judged s (ackOf ack) now.val).generateRateSample (arrivedAt s (ackOf ack) now.val).2).2 := by
    refine sample_room amid4.room hv plain (by unfold RateOk at rate; rw [rs2] at rate; exact rate) ?_
    intro x hx
    have : (arrivedAt s (ackOf ack) now.val).2.rtt = if (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).2.hasData then
      some (rttOf (ackOf ack) now.val) else none := rfl
    rw [this] at hx
    split at hx
    · injection hx with hx
      rw [← hx]
      unfold rttOf
      have : 1 ≤ lastTime := by unfold lastTime; decide
      omega
    · cases hx
  obtain ⟨st5, flow5, r', r15, mid5⟩ := updated_spec amid4 (by omega) samples sr b0.inflight now (by omega) early
  rw [inflight] at mid5
  rw [rs2] at pace
  generalize hs5 : (judged s (ackOf ack) now.val).updateOnAck (arrivedAt s (ackOf ack) now.val).2 s.checkAppLimited.conn.inflight now.val = s5 at mid5 pace
  have m5 : s5.smss = s.smss := by
    have := mid5.core.smss
    rw [this, m]
    unfold pour
    rw [frame4]; rfl
  have count5 : s5.packets.length = t.packets.length := by
    have c1 : row.end.val - k.val = s5.packets.length := mid5.core.count
    have c2 : row.end.val - k.val = t.packets.length := amid2.count
    omega
  -- the packet that leaves
  obtain ⟨g6, board6, row6, out6, r16, holds, list, still⟩ := act_spec mid5 (by unfold sendCost; rw [m5]; omega) now early (by rw [count5]; omega) pace out space
  rw [empty, List.map_nil, List.nil_append] at list
  obtain ⟨a, r17, timer⟩ := timer_after_spec holds (decide (g.highest_ack < una)) out6 now.val
  have rust : decide (g.highest_ack < una) = decide (s.tcp.una < edgeOf s (ackOf ack)) := decide_eq_decide.mpr (by rw [t1, ← vu]; exact Iff.rfl)
  have spec : s.onAck (ackOf ack) now.val = s5.finish now.val (decide (g.highest_ack < una)) := by rw [onAck_eq, rs2, hs5, rust]
  have gen6 := still.gen
  have row6' := still.row
  refine ⟨a, g6, board6, row6, out6, ?_, ?_, ?_, by rw [gen6, frame4]; rfl, by rw [gen6, frame4]; rfl, by rw [gen6, frame4]; rfl,
    by rw [gen6, frame4]; rfl, by rw [row6']⟩
  · unfold sack.bbr.on_ack
    have l1 : lift (core.cmp.impls.OrdU64.min ack.edge g.next_sequence) = ok (core.cmp.impls.OrdU64.min ack.edge g.next_sequence) := rfl
    have l2 : lift (core.cmp.impls.OrdU64.max g.highest_ack (core.cmp.impls.OrdU64.min ack.edge g.next_sequence)) = ok una := congrArg ok hu
    have l3 : lift (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) = ok (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) := rfl
    have l4 : lift (core.cmp.impls.OrdU64.max (core.num.U64.saturating_sub now ack.echoed_sent_time_ns) 1#u64) = ok rtt := congrArg ok hr
    rw [flow_of_eq g row h.reno, bind_ok, r1, bind_ok, r9, bind_ok, r10, bind_ok, l1, bind_ok, l2, bind_ok, r2, bind_ok, r3, bind_ok, uncurry_apply_pair,
      r4, bind_ok, r5, bind_ok, uncurry_apply_pair, l3, bind_ok, l4, bind_ok, r6, bind_ok, uncurry_apply_pair, r8, bind_ok, uncurry_apply_pair]
    refine then_bind r7 ?_
    refine after_bind r11 ?_
    refine then_bind r12 (then_bind r13 (then_bind r14 (then_bind r15 (then_bind r16 ?_))))
    show Std.bind (sack.bbr.timer_after g6 (decide (g.highest_ack < una)) (alloc.vec.Vec.deref out6)) _ = _
    rw [r17, bind_ok]
  · rw [spec]
    show Holds g6 board6 row6 _ _ { (s5.act now.val).1 with tcp := (s5.act now.val).1.tcp.setTimer now.val _ (s5.act now.val).2 }
    rw [list] at timer
    rw [timer]
    refine (holds.timer _).budget ?_
    unfold sendCost ackCost
    rw [m5]
    omega
  · rw [spec]; exact list

end BbrProof
