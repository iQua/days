import Proof.Bbr.Calls

/-!
# A packet leaves

`send` is `transmit` of the specification: the restart from idle, the clock of the pacer, the counters, and the record of the
packet in its place.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}

theorem next_send_after_spec (st : Stands b f l s) (size now : U64) (hnow : now.val ≤ lastTime)
    (fits : s.nextSendAfter size.val now.val < 18446744073709551616) :
    bbr.Bbr.next_send_after b size now ⦃ x => x.val = s.nextSendAfter size.val now.val ⦄ := by
  have time : now.val ≤ 4503599627370496 := by unfold lastTime at hnow; exact hnow
  have tick := tick_val
  have second := second_val
  obtain ⟨due, r1, v1⟩ := departure_eq b
  have e1 : s.due = due.val := by rw [v1]; unfold BbrSpec.Sender.due; rw [st.conn]; rfl
  have e2 : s.conn.nextSend = b.next_send.val := by rw [st.conn]; rfl
  have e3 : s.conn.pacingRate = b.pacing_rate.val := by rw [st.conn]; rfl
  obtain ⟨start, r2, v2⟩ := mul64 (x := now) (y := bbr.TICK) (by rw [tick]; omega)
  obtain ⟨unit, r3, v3⟩ := mul64 (x := bbr.SECOND) (y := bbr.TICK) (by rw [tick, second]; decide)
  have product : size.val * unit.val = size.val * BbrSpec.second * BbrSpec.tick := by
    rw [v3, second, tick, Nat.mul_assoc]; rfl
  have delay : BbrSpec.divUp (size.val * unit.val) b.pacing_rate.val < 18446744073709551616 := by
    unfold BbrSpec.Sender.nextSendAfter at fits
    rw [e3, ← product] at fits
    omega
  obtain ⟨wait, r4, v4⟩ := Protocols.success (mul_div_up_spec size unit b.pacing_rate delay)
  unfold bbr.Bbr.next_send_after
  unfold BbrSpec.Sender.nextSendAfter at fits ⊢
  rw [e1, e2, e3, ← product, ← v4] at fits ⊢
  have larger := max_word wait bbr.TICK
  rw [tick] at larger
  have unit_tick : BbrSpec.tick = 1024 := rfl
  rw [unit_tick] at fits ⊢
  rw [r1, bind_ok]
  by_cases late : due < now
  · have late' := (lt_word _ _).mp late
    rw [ite_eq_left late'] at fits ⊢
    rw [ite_eq_left late, r2, bind_ok, bind_ok, uncurry_apply_pair, r3, bind_ok, r4, bind_ok]
    simp only [lift, bind_ok]
    generalize core.cmp.impls.OrdU64.max wait bbr.TICK = m at larger ⊢
    obtain ⟨x, r5, v5⟩ := add64 (x := start) (y := m) (by rw [v2, larger, tick, Nat.max_comm]; exact fits)
    rw [r5, WP.spec_ok, v5, v2, larger, tick, Nat.max_comm]
  · have late' : ¬ due.val < now.val := fun e => late ((lt_word _ _).mpr e)
    rw [ite_eq_right late'] at fits ⊢
    rw [ite_eq_right late, bind_ok, uncurry_apply_pair, r3, bind_ok, r4, bind_ok]
    simp only [lift, bind_ok]
    generalize core.cmp.impls.OrdU64.max wait bbr.TICK = m at larger ⊢
    obtain ⟨x, r5, v5⟩ := add64 (x := b.next_send) (y := m) (by rw [larger, Nat.max_comm]; exact fits)
    rw [r5, WP.spec_ok, v5, larger, Nat.max_comm]

/-- A new record takes the place of the one with the same octets, or comes after all others. -/
theorem record_window (g g' : ℕ → BbrSpec.Packet) {index : ℕ} (smss : ℕ) (positive : 1 ≤ smss) (starts : ∀ i, (g i).start = i * smss)
    (starts' : (g' index).start = index * smss) (h : first ≤ index) (h' : index ≤ last)
    (same : ∀ j, first ≤ j → j < last → j ≠ index → g' j = g j) :
    BbrSpec.Sender.record (g' index) ((List.range' first (last - first)).map g) =
      (List.range' first (max last (index + 1) - first)).map g' := by
  have less : ∀ i j : ℕ, i * smss < j * smss ↔ i < j := fun i j => Nat.mul_lt_mul_right positive
  have low : ∀ m, first + m ≤ index → index ≤ first + m →
      ((List.range' first m).map g).filter (fun q => decide (q.start < (g' index).start)) = (List.range' first m).map g' := by
    intro m _ _
    rw [List.filter_eq_self.mpr]
    · refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range'_1] at hj
      exact (same j hj.1 (by omega) (by omega)).symm
    · intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range'_1] at hj
      rw [decide_eq_true_iff, starts, starts', less]; omega
  have none_high : ∀ m, first + m ≤ index → ((List.range' first m).map g).filter (fun q => decide ((g' index).start < q.start)) = [] := by
    intro m _
    rw [List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range'_1] at hj
    rw [decide_eq_true_iff, starts, starts', less]; omega
  unfold BbrSpec.Sender.record
  by_cases new : index = last
  · have e : max last (index + 1) - first = (last - first) + 1 := by omega
    rw [low _ (by omega) (by omega), none_high _ (by omega), e, List.range'_concat, List.map_append]
    have : first + 1 * (last - first) = index := by omega
    rw [this]; rfl
  · have e : max last (index + 1) = last := by omega
    have inside : index < last := by omega
    rw [e, split_range h inside]
    simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons]
    rw [low _ (by omega) (by omega), none_high _ (by omega)]
    have self1 : ¬ decide ((g index).start < (g' index).start) = true := by
      rw [decide_eq_true_iff, starts, starts']; omega
    have self2 : ¬ decide ((g' index).start < (g index).start) = true := by
      rw [decide_eq_true_iff, starts, starts']; omega
    have tail1 : ((List.range' (index + 1) (last - (index + 1))).map g).filter (fun q => decide (q.start < (g' index).start)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range'_1] at hj
      rw [decide_eq_true_iff, starts, starts', less]; omega
    have tail2 : ((List.range' (index + 1) (last - (index + 1))).map g).filter (fun q => decide ((g' index).start < q.start)) =
        (List.range' (index + 1) (last - (index + 1))).map g' := by
      rw [List.filter_eq_self.mpr]
      · refine List.map_congr_left fun j hj => ?_
        rw [List.mem_range'_1] at hj
        exact (same j (by omega) (by omega) (by omega)).symm
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        rw [List.mem_range'_1] at hj
        rw [decide_eq_true_iff, starts, starts', less]; omega
    rw [ite_eq_right self1, ite_eq_right self2, tail1, tail2, List.append_nil, List.nil_append]

/-- `transmit` after the restart from idle. -/
def leave (s : Sender) (t : SackSpec.Sender) (g : SackSpec.Segment) (now : ℕ) : Sender :=
  let c : Conn := { s.conn with nextSend := s.nextSendAfter g.size now }
  let c := if c.inflight = 0 then { c with firstSendTime := now, deliveredTime := now } else c
  let counted := s.packets.any fun p => decide (p.start = g.start) && p.inFlight
  let c := { c with inflight := if counted then c.inflight else c.inflight + g.size }
  let p : BbrSpec.Packet :=
    { start := g.start, stop := g.start + g.size, sendTime := now, firstSendTime := c.firstSendTime,
      deliveredTime := c.deliveredTime, delivered := c.delivered, lost := c.lost, txInFlight := c.inflight,
      appLimited := decide (c.appLimited ≠ 0), again := g.again }
  { s with tcp := { t with control := s.tcp.control }, packets := BbrSpec.Sender.record p s.packets, conn := c }

theorem transmit_eq (s : Sender) (t : SackSpec.Sender) (g : SackSpec.Segment) (now : ℕ) :
    s.transmit t g now = leave (s.handleRestartFromIdle now) t g now := rfl

theorem una_restart (s : Sender) (now : ℕ) : (s.handleRestartFromIdle now).tcp.una = s.tcp.una := by
  have window : ∀ (s : Sender) w, (s.setCwnd w).tcp.una = s.tcp.una := by
    intro s w; unfold BbrSpec.Sender.setCwnd BbrSpec.Sender.withReno; split <;> rfl
  have paced : ∀ (s : Sender) gain, (s.setPacingRateWithGain gain).tcp.una = s.tcp.una := by
    intro s gain; unfold BbrSpec.Sender.setPacingRateWithGain; dsimp only; split <;> rfl
  have left' : ∀ s : Sender, (s.exitProbeRtt now).tcp.una = s.tcp.una := by
    intro s; unfold BbrSpec.Sender.exitProbeRtt; dsimp only; split <;> rfl
  have done : ∀ s : Sender, (s.checkProbeRttDone now).tcp.una = s.tcp.una := by
    intro s
    unfold BbrSpec.Sender.checkProbeRttDone
    split
    · split
      · rw [left']; exact window _ _
      · rfl
    · rfl
  unfold BbrSpec.Sender.handleRestartFromIdle
  split
  · dsimp only
    split
    · exact paced _ _
    · split
      · exact done _
      · rfl
  · rfl

/-- **`send` is `transmit`.** `t` and `g` are what `next` of the specification has chosen: `g` is packet `index`, and it is sent
again exactly if it is below the end of the window. -/
theorem send_spec (w : Whole b f ps first last s) (h : Room n p a s) (hn : n + 1 + f.smss.val ≤ topBudget) (first' index now : U64)
    (hfirst : first'.val = first) (hi : first ≤ index.val) (hi' : index.val ≤ last) (again : Bool)
    (old : again = decide (index.val < last)) (inside : index.val * f.smss.val < f.total.val)
    (few : index.val + 1 - first ≤ 1073741823) (hnow : now.val ≤ lastTime) (t : SackSpec.Sender) (una : t.una = s.tcp.una)
    (g : SackSpec.Segment) (start : g.start = index.val * f.smss.val)
    (size : g.size = min f.smss.val (f.total.val - index.val * f.smss.val)) (same : g.again = again)
    (fits : (s.handleRestartFromIdle now.val).nextSendAfter g.size now.val < 18446744073709551616) :
    bbr.Bbr.send b f ps first' index again now ⦃ q =>
      Whole q.1 q.2.1 q.2.2 first (max last (index.val + 1)) (s.transmit t g now.val) ∧
      Room (n + 1 + f.smss.val) p a (s.transmit t g now.val) ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  have least := (small st h (by omega)).least
  have most := (small st h (by omega)).most
  obtain ⟨z, r1, v1, le1, _⟩ := packet_size_val (f := f) index inside w.records.total (view ps index.val)
  rw [packetOf_size, ← size] at v1
  unfold bbr.Bbr.send
  rw [r1, bind_ok, transmit_eq]
  refine WP.spec_bind (handle_restart_from_idle_spec st h (by omega) now) ?_
  rintro ⟨b1, f1⟩ st1
  rw [uncurry_apply_pair]
  dsimp only at st1
  have h1 := room_restartFromIdle h hnow
  have w1 := w.keep st good st1 rfl
  have una1 := una_restart s now.val
  rw [← una1] at una
  generalize s.handleRestartFromIdle now.val = s1 at st1 h1 w1 una fits ⊢
  have shape := st1.rest.trans st.rest.symm
  have smss : f1.smss = f.smss := congrArg Others.smss shape
  have total : f1.total = f.total := congrArg Others.total shape
  rw [← smss] at start size inside le1 least most
  rw [← total] at size inside
  have small1 := small st1 h1 (by omega)
  have budget := small1.budget
  have inflight1 := small1.inflight
  have hn1 : n + 1 + f1.smss.val ≤ 144115188075855872 := by rw [smss]; unfold topBudget at hn; exact hn
  rw [← v1] at fits
  obtain ⟨next, r2, v2⟩ := Protocols.success (next_send_after_spec st1 z now hnow fits)
  rw [r2, bind_ok]
  -- the clocks
  have clocks : ∃ x y : U64, (if b1.inflight = 0#u64 then ok (now, now) else ok (b1.delivered_time, b1.first_send_time) :
      Result (U64 × U64)) = ok (x, y) ∧
      (if s1.conn.inflight = 0 then { s1.conn with nextSend := next.val, firstSendTime := now.val, deliveredTime := now.val } else
        { s1.conn with nextSend := next.val } : Conn) =
        { s1.conn with nextSend := next.val, firstSendTime := y.val, deliveredTime := x.val } := by
    have e : (b1.inflight = 0#u64) = (s1.conn.inflight = 0) := by rw [eq_word, st1.conn]; rfl
    simp only [e]
    by_cases idle : s1.conn.inflight = 0
    · exact ⟨now, now, by rw [ite_eq_left idle], by rw [ite_eq_left idle]⟩
    · refine ⟨b1.delivered_time, b1.first_send_time, by rw [ite_eq_right idle], ?_⟩
      rw [ite_eq_right idle, st1.conn]; rfl
  obtain ⟨x, y, r3, v3⟩ := clocks
  rw [r3, bind_ok, uncurry_apply_pair]
  -- a slot for the packet
  obtain ⟨up, r4, v4⟩ := add64 (x := index) (y := 1#u64)
    (by have := w.records.total; rw [← total] at this
        have : index.val * 1 ≤ index.val * f1.smss.val := Nat.mul_le_mul_left _ least
        show _ + 1 < _; omega)
  have v4 : up.val = index.val + 1 := v4
  obtain ⟨count, r5, v5⟩ := sub64 (x := up) (y := first') (by omega)
  obtain ⟨ps1, r6, k, slots, enough, room, finds⟩ := reserve_eq w1.records.ring count (by omega) (by omega)
  rw [r4, bind_ok, r5, bind_ok, r6, bind_ok, get_eq slots, bind_ok]
  have finds' : first < last → packetAt f1 ps1 = packetAt f1 ps := by
    intro some'
    funext i
    unfold packetAt
    rcases finds with all | empty
    · rw [all]
    · omega
  -- the volume in flight
  have counted : (s1.packets.any fun p => decide (p.start = g.start) && p.inFlight) =
      (again && (packetAt f1 ps1 index.val).inFlight) := by
    rw [w1.packets, Bool.eq_iff_iff, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨q, member, found⟩
      obtain ⟨i, h1', h2', rfl⟩ := mem_window member
      rw [Bool.and_eq_true, decide_eq_true_iff, start] at found
      have : i = index.val := Nat.eq_of_mul_eq_mul_right (by omega) found.1
      subst this
      rw [finds' (by omega)]
      exact ⟨by rw [old]; exact decide_eq_true h2', found.2⟩
    · rintro ⟨yes, flying⟩
      rw [old, decide_eq_true_iff] at yes
      refine ⟨packetAt f1 ps index.val, List.mem_map.mpr ⟨index.val, by rw [List.mem_range'_1]; omega, rfl⟩, ?_⟩
      rw [finds' (by omega)] at flying
      rw [flying, Bool.and_true, decide_eq_true_iff, start]; rfl
  obtain ⟨sum, r7, v7⟩ := add64 (x := b1.inflight) (y := z) (by omega)
  have e1 : s1.conn.inflight = b1.inflight.val := by rw [st1.conn]; rfl
  have volume : ∃ u : U64, (if again then do
        let b ← bbr.packets.Packet.in_flight (view ps1 index.val)
        if b then ok b1.inflight else b1.inflight + z
      else b1.inflight + z) = ok u ∧
      u.val = if (again && (packetAt f1 ps1 index.val).inFlight) then s1.conn.inflight else s1.conn.inflight + g.size := by
    rw [r7, in_flight_eq f1 index.val, e1, ← v1, ← v7]
    rw [show packetAt f1 ps1 index.val = packetOf f1 index.val (view ps1 index.val) from rfl]
    cases again
    · exact ⟨sum, rfl, rfl⟩
    · cases (packetOf f1 index.val (view ps1 index.val)).inFlight
      · exact ⟨sum, by simp only [↓reduceIte, bind_ok, Bool.false_eq_true], rfl⟩
      · exact ⟨b1.inflight, by simp only [↓reduceIte, bind_ok], rfl⟩
  obtain ⟨u, r8, v8⟩ := volume
  -- the packets that wait
  have waited : ∃ v : U64, (if again then do
        let b ← bbr.packets.Packet.is_lost (view ps1 index.val)
        if b then do
          let b1' ← bbr.packets.Packet.is_delivered (view ps1 index.val)
          if b1' then ok b1.waiting else ok (core.num.U64.saturating_sub b1.waiting 1#u64)
        else ok b1.waiting
      else ok b1.waiting) = ok v ∧
      v.val + (if again then (waits (packetAt f1 ps index.val)).toNat else 0) = b1.waiting.val := by
    rw [is_lost_eq f1 index.val, is_delivered_eq f1 index.val]
    cases again
    · exact ⟨b1.waiting, rfl, rfl⟩
    · have yes : index.val < last := of_decide_eq_true old.symm
      have e2 : packetOf f1 index.val (view ps1 index.val) = packetAt f1 ps index.val := by
        rw [← finds' (by omega)]; rfl
      rw [e2]
      cases lost : (packetAt f1 ps index.val).isLost
      · refine ⟨b1.waiting, by simp only [↓reduceIte, bind_ok, Bool.false_eq_true], ?_⟩
        unfold waits; rw [lost]; rfl
      · cases gone : (packetAt f1 ps index.val).isDelivered
        · have waiting : waits (packetAt f1 ps index.val) = true := by unfold waits; rw [lost, gone]; rfl
          have positive := w1.records.some_waiting hi yes waiting
          refine ⟨core.num.U64.saturating_sub b1.waiting 1#u64, by simp only [↓reduceIte, bind_ok, Bool.false_eq_true], ?_⟩
          have one : (1#u64 : U64).val = 1 := rfl
          rw [waiting, sat_sub, one]
          show _ - 1 + 1 = _
          omega
        · refine ⟨b1.waiting, by simp only [↓reduceIte, bind_ok], ?_⟩
          unfold waits; rw [lost, gone]; rfl
  obtain ⟨v, r9, v9⟩ := waited
  -- the record
  have u_le : u.val ≤ n + 1 + f1.smss.val := by
    rw [v8, e1]; split <;> omega
  obtain ⟨word, r10, bits, limited, delivered, lost, sent⟩ := word_spec u (b1.app_limited != 0#u64) again (by omega)
  obtain ⟨ps2, r11, slots2, written⟩ := set_eq slots index
    { send_time := now, first_send_time := y, delivered_time := x, delivered := b1.delivered, lost := b1.lost, word := word }
  have new := show packetOf f1 index.val
      { send_time := now, first_send_time := y, delivered_time := x, delivered := b1.delivered, lost := b1.lost, word := word } = _ from rfl
  rw [r8, bind_ok, r9, bind_ok, r10, bind_ok, r11, bind_ok, WP.spec_ok]
  have room2 : max last (index.val + 1) - first ≤ 2 ^ k := by omega
  obtain ⟨here, others⟩ := written_at (f := f1) (last := max last (index.val + 1)) written slots room2 hi (by omega)
  have others : ∀ j, first ≤ j → j < last → j ≠ index.val → packetAt f1 ps2 j = packetAt f1 ps j := by
    intro j h1' h2' h3'
    rw [others j h1' (by omega) h3', finds' (by omega)]
  have quiet : waits (packetAt f1 ps2 index.val) = false := by
    rw [here]; unfold waits packetOf; dsimp only; rw [lost]; rfl
  have list : BbrSpec.Sender.record (packetAt f1 ps2 index.val) s1.packets = window f1 ps2 first (max last (index.val + 1)) := by
    rw [w1.packets]
    exact record_window (packetAt f1 ps) (packetAt f1 ps2) f1.smss.val least (fun _ => rfl) rfl hi hi' others
  have count2 : v.val = (window f1 ps2 first (max last (index.val + 1))).countP waits := by
    have before := w1.records.waiting
    by_cases end' : index.val = last
    · have no : again = false := by rw [old]; exact decide_eq_false (by omega)
      rw [no] at v9
      have e : max last (index.val + 1) - first = (last - first) + 1 := by omega
      have e' : first + 1 * (last - first) = index.val := by omega
      have front : (List.range' first (last - first)).map (packetAt f1 ps2) = window f1 ps first last := by
        refine List.map_congr_left fun j hj => ?_
        rw [List.mem_range'_1] at hj
        exact others j hj.1 (by omega) (by omega)
      unfold window
      rw [e, List.range'_concat, List.map_append, front, List.countP_append, e', List.map_cons, List.map_nil, List.countP_cons, quiet,
        ← before]
      simpa using v9
    · have yes : again = true := by rw [old]; exact decide_eq_true (by omega)
      rw [yes, ite_eq_left rfl] at v9
      have e : max last (index.val + 1) = last := by omega
      have change := count_change (g := packetAt f1 ps) (g' := packetAt f1 ps2) hi (by omega : index.val < last) others
      rw [quiet] at change
      rw [e]
      unfold window at before ⊢
      simp only [Bool.toNat_false, Nat.add_zero] at change
      omega
  -- the state of the specification
  have result : leave s1 t g now.val = { s1 with
      tcp := { t with control := s1.tcp.control }
      packets := window f1 ps2 first (max last (index.val + 1))
      conn := { s1.conn with
        nextSend := next.val, firstSendTime := y.val, deliveredTime := x.val, inflight := u.val } } := by
    unfold leave
    dsimp only
    rw [← v1, ← v2, v3]
    dsimp only
    rw [counted, v1, ← v8, ← list, here, new]
    have e2 : (b1.app_limited != 0#u64) = decide (s1.conn.appLimited ≠ 0) := by
      rw [st1.conn]
      have := eq_word b1.app_limited 0#u64
      by_cases zero : b1.app_limited = 0#u64
      · have : (connOf b1).appLimited = 0 := this.mp zero
        rw [this, zero]; rfl
      · have : ¬ (connOf b1).appLimited = 0 := fun e => zero (this.mpr e)
        rw [decide_eq_true this, bne_iff_ne]; exact zero
    have e3 : s1.conn.delivered = b1.delivered.val := by rw [st1.conn]; rfl
    have e4 : s1.conn.lost = b1.lost.val := by rw [st1.conn]; rfl
    unfold packetOf
    dsimp only
    rw [bits, limited, delivered, lost, sent, start, size, same, e2, e3, e4]
  have room3 := room_setInflight h1 f1.smss.val { s1.conn with
      nextSend := next.val, firstSendTime := y.val, deliveredTime := x.val, inflight := u.val } rfl
    (by show u.val ≤ _; rw [v8]; split <;> omega) rfl rfl
  rw [result]
  dsimp only
  refine ⟨⟨⟨{ l with rest := ⟨v, b1.examined, f1.smss, f1.total, window f1 ps2 first (max last (index.val + 1))⟩ }, good.rest _, ?_⟩,
    ⟨.inr ⟨k, slots2, room2⟩, count2, ?_, w1.records.total, by have := w1.records.few; omega⟩, rfl,
    Nat.le_trans w1.below (Nat.le_max_left _ _), ?_⟩, ?_⟩
  · obtain ⟨control, smss', cwnd', recovering⟩ := st1.tcp
    refine ⟨st1.seed, st1.key, ⟨control, smss', cwnd', ?_⟩, ?_, st1.model, st1.ring, st1.extra, rfl, st1.round, st1.full⟩
    · rw [← recovering]
      unfold SackSpec.Sender.mode
      dsimp only
      rw [una]
    · dsimp only
      rw [st1.conn]; rfl
  · intro i less
    by_cases e : i < last
    · exact w1.records.inside i e
    · have : i = index.val := by omega
      rw [this]; exact inside
  · intro i h1' h2' below flying
    by_cases e : i = index.val
    · subst e
      have yes : index.val < last := Nat.lt_of_lt_of_le below w1.below
      rw [here]
      show word.val.testBit 3 = true
      rw [sent, old]; exact decide_eq_true yes
    · have less : i < last := by omega
      rw [others i h1' less e] at flying ⊢
      exact w1.examined i h1' less below flying
  · rw [← smss]
    exact (room_tcp room3 { t with control := s1.tcp.control } rfl).packets _

end BbrProof
