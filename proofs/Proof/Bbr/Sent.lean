import Proof.Bbr.Act

/-!
# A packet leaves

`sent_spec` follows one packet from the choice of SACK into the record of BBR, and `act_spec` is the whole last part of a step.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open CardProof (ran same)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open SackSpec (Segment isSacked)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n : ℕ} {s : Sender}

/-- `Paces` is enough for the clock of the pacer. -/
theorem next_fits {t : SackSpec.Sender} {G : Segment} (pace : Paces s now) (e : s.next = some (t, G)) (room : s.room = true)
    (due : s.due ≤ now) (early : now ≤ lastTime) : (s.handleRestartFromIdle now).nextSendAfter G.size now < 18446744073709551616 := by
  have p := pace t G e room due
  have at' := (idle_restart s now).2.1
  unfold lastTime at early
  have old : s.conn.nextSend ≤ now * 1024 := (divUp_le (m := BbrSpec.tick) (by decide)).mp due
  unfold BbrSpec.Sender.nextSendAfter
  rw [at']
  have tick : BbrSpec.tick = 1024 := rfl
  rw [tick] at p ⊢
  split <;> omega

/-- **The chosen packet leaves**: SACK moves on, and BBR has the record of the packet. -/
theorem sent_spec (h : Mid g b row flow tm n s) (hn : n + sendCost s ≤ topBudget) (now : U64) (early : now.val ≤ lastTime)
    (few : s.packets.length + 1 ≤ 1073741823) (pace : Paces s now.val) (room : s.room = true) (due : s.due ≤ now.val)
    {x : sack.Segment} {g1 : Gen} {b1 : Board} (taken : sack.bbr.take_next g b = ok (some x, g1, b1)) :
    ∃ t G index size row1 flow1, s.next = some (t, G) ∧ bbr.whole_packet x.start x.size flow.smss = ok (index, size) ∧
      sack.bbr.note_sent row flow index x.again now = ok (row1, flow1) ∧ flow1.smss = flow.smss ∧
      index.val * flow.smss.val < 18446744073709551616 ∧ G = ⟨index.val * flow.smss.val, size.val, x.again⟩ ∧
      Mid g1 b1 row1 flow1 tm (n + sendCost s) (s.transmit t G now.val) ∧ Still g g1 row row1 := by
  obtain ⟨inner, same'⟩ := h
  obtain ⟨r, reno⟩ := inner.record
  have poured := pour_reno reno flow.cwnd
  have m : s.smss = flow.smss.val := by rw [inner.smss, same', poured]; rfl
  have total : flow.total = g.total_bytes := by rw [same', poured]; rfl
  have mss : flow.smss = g.mss_bytes := by rw [same', poured]; rfl
  have least := inner.room.least
  have w := inner.whole
  rw [← same'] at w
  -- SACK's choice, with the window of BBR
  have rep := inner.unpoured
  obtain ⟨o, g', b', run, e, rep1, -⟩ := take_next_spec rep
  rw [taken] at run
  injection same run with e1 e2
  injection e2 with e2 e3
  subst e1 e2 e3
  obtain ⟨y, frame⟩ : ∃ y, g1 = { g with next_sequence := y } := take_next_frame taken
  have choice : pick s.tcp = some (senderOf (pour g1 flow.cwnd) b1 tm, segmentOf x) := by
    rw [inner.pick_eq, e, frame]
    rfl
  obtain ⟨i, P⟩ := picked inner.sound inner.aligned choice
  have m' : s.tcp.smss = flow.smss.val := m
  have t' : s.tcp.total = flow.total.val := by rw [inner.tcp, total]; rfl
  have next : s.next = some (senderOf (pour g1 flow.cwnd) b1 tm, wholeOf s.smss (segmentOf x)) := by rw [next_eq, choice]; rfl
  have whole := P.whole
  obtain ⟨step, -, low, high, inside, last, free, ⟨nxt', high'⟩, a, c, d, shape⟩ := P
  rw [m', t'] at whole inside
  rw [m'] at low high last free
  have small : flow.total.val ≤ 4503599627370496 := w.records.total
  have stop : (x.start.val + x.size.val - 1) / flow.smss.val = i := by
    have := congrArg Segment.start whole
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have size1 := step.size
  have below : x.start.val + x.size.val < 18446744073709551616 := by
    have := congrArg Segment.size whole
    have : x.start.val + x.size.val - (x.start.val + x.size.val - 1) / flow.smss.val * flow.smss.val = min flow.smss.val (flow.total.val - i * flow.smss.val) := this
    rw [stop] at this
    omega
  obtain ⟨⟨index, size⟩, r1, v1, v2⟩ := success (whole_packet_spec x.start x.size flow.smss size1 (by omega) below)
  dsimp only at v1 v2
  rw [stop] at v1 v2
  have again : x.again = decide (i < divUp s.tcp.nxt flow.smss.val) := congrArg Segment.again whole
  have G : wholeOf s.smss (segmentOf x) = ⟨index.val * flow.smss.val, size.val, x.again⟩ := by
    rw [m, v1, v2]
    show wholeOf flow.smss.val (segmentOf x) = _
    unfold wholeOf segmentOf
    dsimp only
    rw [stop]
  have first : row.first.val = divUp s.tcp.una flow.smss.val := by rw [inner.first, inner.tcp, mss]; rfl
  have end' : row.end.val = divUp s.tcp.nxt flow.smss.val := by rw [inner.last, inner.tcp, mss]; rfl
  have low' : row.first.val ≤ i := by rw [first]; exact (divUp_le (by omega)).mpr low
  have count : row.end.val - row.first.val = s.packets.length := by rw [w.packets]; simp [window]
  have cost : sendCost s = 1 + flow.smss.val := by unfold sendCost; omega
  rw [cost] at hn
  have una1 : (senderOf (pour g1 flow.cwnd) b1 tm).una = s.tcp.una := step.una
  have fits := next_fits pace next room due early
  rw [G] at next fits
  have sizes : size.val = min flow.smss.val (flow.total.val - i * flow.smss.val) := by
    have := congrArg Segment.size whole
    have : x.start.val + x.size.val - (x.start.val + x.size.val - 1) / flow.smss.val * flow.smss.val = _ := this
    rw [stop] at this
    rw [v2]; exact this
  obtain ⟨⟨state, flow1, ps⟩, r2, w1, room1⟩ := success (send_spec w inner.room (by omega) row.first index now rfl (by omega) (by omega) x.again
    (by rw [again, v1, end']) (by rw [v1]; exact inside) (by omega) early (senderOf (pour g1 flow.cwnd) b1 tm) una1
    ⟨index.val * flow.smss.val, size.val, x.again⟩ rfl (by dsimp only; rw [v1, sizes]) rfl fits)
  have own : Own flow flow1 := send_own r2
  dsimp only at w1 room1
  obtain ⟨up, r3, v3⟩ := add64 (x := index) (y := 1#u64) (by
    have : i * 1 ≤ i * flow.smss.val := Nat.mul_le_mul_left _ (by omega)
    show _ + 1 < _; omega)
  have v3 : up.val = index.val + 1 := v3
  refine ⟨_, _, index, size, { row with state, «end» := core.cmp.impls.OrdU64.max row.end up, packets := ps }, flow1, next, r1, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · unfold sack.bbr.note_sent
    simp only [r2, bind_ok, uncurry_apply_pair, r3, lift]
  · rw [own]
  · rw [v1]; omega
  · -- the relation
    obtain ⟨p1, p2, p3⟩ := pour_mode g flow1.cwnd b tm
    have reno1 : g1.control = .Reno r := by rw [frame]; exact reno
    have poured1 := pour_reno reno1 flow1.cwnd
    have tcp1 : (s.transmit (senderOf (pour g1 flow.cwnd) b1 tm) ⟨index.val * flow.smss.val, size.val, x.again⟩ now.val).tcp =
        senderOf (pour g1 flow1.cwnd) b1 tm := by
      obtain ⟨w', control⟩ := (idle_restart s now.val).1 { TcpProof.renoOf r with cwnd := flow.cwnd.val } (by
        rw [inner.tcp, poured]; rfl)
      obtain ⟨l, -, st⟩ := w1.stands
      have window := st.tcp.cwnd
      have shape' : (s.transmit (senderOf (pour g1 flow.cwnd) b1 tm) ⟨index.val * flow.smss.val, size.val, x.again⟩ now.val).tcp =
          { senderOf (pour g1 flow.cwnd) b1 tm with control := (s.handleRestartFromIdle now.val).tcp.control } := rfl
      rw [shape', control] at window ⊢
      have window : w' = flow1.cwnd.val := window
      rw [window, poured1]
      rfl
    have packets1 : (s.transmit (senderOf (pour g1 flow.cwnd) b1 tm) ⟨index.val * flow.smss.val, size.val, x.again⟩ now.val).packets =
        BbrSpec.Sender.record _ s.packets := congrArg (BbrSpec.Sender.record _) (idle_restart s now.val).2.2
    have flow_eq : flow1 = flowOf (pour g1 flow1.cwnd) { row with state, «end» := core.cmp.impls.OrdU64.max row.end up, packets := ps } := by
      rw [own, same', poured, poured1, frame]
      rfl
    have rep' : Rep (pour g1 flow1.cwnd) b1 tm := by
      rw [poured1]
      refine Rep.window rep1 ?_ ?_ ?_ ?_
      · rw [reno1]; rfl
      · rw [reno1]; rfl
      · rw [reno1]; rfl
      · have := rep1.ready
        rw [reno1] at this; exact this
    have sacked : SackProof.Ring.view b1.ranges = s.tcp.sacked := step.sacked
    refine ⟨⟨rep', ⟨_, by rw [poured1]⟩, tcp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, flow_eq⟩
    · rw [← flow_eq]
      dsimp only
      rw [max_word, v3]; exact w1
    · rw [cost, ← Nat.add_assoc]; exact room1
    · have := inner.first
      rw [poured1, frame]
      rw [poured] at this; exact this
    · show (core.cmp.impls.OrdU64.max row.end up).val = _
      rw [max_word, v3, v1, end']
      have : divUp (senderOf (pour g1 flow.cwnd) b1 tm).nxt flow.smss.val = max (divUp s.tcp.nxt flow.smss.val) (i + 1) := last
      rw [← this, mss, poured1, pour_reno reno1 flow.cwnd, frame]
      rfl
    · have := inner.una
      rw [poured1, frame]
      rw [poured] at this; exact this
    · have := nxt'
      rw [m', t', mss, total] at this
      rw [poured1, frame]
      rw [pour_reno reno1 flow.cwnd, frame] at this; exact this
    · have := high'
      rw [m', t', mss, total] at this
      rw [poured1, frame]; exact this
    · have := inner.point
      rw [poured1, frame]
      rw [poured] at this; exact this
    · have := inner.ranges
      rw [show SackProof.Ring.view b.ranges = s.tcp.sacked by rw [inner.tcp]; rfl] at this
      rw [sacked, poured1, frame]
      rw [poured] at this; exact this
    · intro p hp found
      have found : isSacked s.tcp.sacked p.start := by
        rw [tcp1] at found
        obtain ⟨q, hq, inside⟩ := found
        exact ⟨q, by rw [← sacked]; exact hq, inside⟩
      rw [packets1] at hp
      unfold BbrSpec.Sender.record at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inner.held p (List.mem_of_mem_filter hp) found
      rcases List.mem_cons.mp hp with rfl | hp
      · exfalso
        apply free
        have found : isSacked s.tcp.sacked (index.val * flow.smss.val) := found
        rw [v1] at found; exact found
      · exact inner.held p (List.mem_of_mem_filter hp) found
    · have : b1.limited.val = b.limited.val := by
        have := congrArg SackSpec.Sender.limited shape
        have : b1.limited.val = s.tcp.limited := this
        rw [this, inner.tcp]; rfl
      rw [this]; exact inner.limited
  · rw [frame]
    exact ⟨rfl, rfl⟩

/-- **The last part of each step**: one packet leaves if there is one, the window has room and its time has come. -/
theorem act_spec (h : Mid g b row flow tm n s) (hn : n + sendCost s ≤ topBudget) (now : U64) (early : now.val ≤ lastTime)
    (few : s.packets.length + 1 ≤ 1073741823) (pace : Paces s now.val) (out : alloc.vec.Vec sack.Segment) (space : out.val.length < Usize.max) :
    ∃ g' b' row' out', sack.bbr.act g b row flow now out = ok (g', b', row', out') ∧ Holds g' b' row' tm (n + sendCost s) (s.act now.val).1 ∧
      out'.val.map segmentOf = out.val.map segmentOf ++ (s.act now.val).2 ∧ Still g g' row row' := by
  have inner := h.core
  have w := inner.whole
  rw [← h.flow] at w
  obtain ⟨l, good, st⟩ := w.stands
  have free := has_room_eq st (small st inner.room (by omega))
  obtain ⟨due, r1, v1⟩ := success (departure_spec st)
  -- nothing leaves
  have rest : ¬ (s.room = true ∧ s.due ≤ now.val ∧ s.next.isSome) → (s.act now.val) = (filled s, []) := by
    intro no
    unfold BbrSpec.Sender.act filled
    cases e : s.next with
    | none => rfl
    | some x =>
      obtain ⟨t, G⟩ := x
      dsimp only
      rw [ite_eq_right (show ¬ (s.room = true ∧ s.due ≤ now.val) from fun c => no ⟨c.1, c.2, by rw [e]; rfl⟩)]
  have quiet : (s.act now.val) = (filled s, []) → ∃ g' row', sack.bbr.leave g row flow = ok (g', row') ∧
      Holds g' b row' tm (n + sendCost s) (s.act now.val).1 ∧
      out.val.map segmentOf = out.val.map segmentOf ++ (s.act now.val).2 ∧ Still g g' row row' := by
    intro e
    obtain ⟨g', row', run, holds, still⟩ := leave_spec h (by omega)
    refine ⟨g', row', run, ?_, by rw [e]; simp, still⟩
    rw [e]
    exact holds.budget (by omega)
  unfold sack.bbr.act
  rw [free, bind_ok]
  by_cases c1 : s.room = true
  swap
  · obtain ⟨g', row', run, facts⟩ := quiet (rest fun c => c1 c.1)
    exact ⟨g', b, row', out, by rw [ite_eq_right c1, bind_ok]; simp only [uncurry_apply_pair, run, bind_ok], facts⟩
  rw [ite_eq_left c1, r1, bind_ok]
  by_cases c2 : s.due ≤ now.val
  swap
  · obtain ⟨g', row', run, facts⟩ := quiet (rest fun c => c2 c.2.1)
    have : ¬ due ≤ now := by rw [le_word, v1]; exact c2
    exact ⟨g', b, row', out, by rw [ite_eq_right this, bind_ok]; simp only [uncurry_apply_pair, run, bind_ok], facts⟩
  have go : due ≤ now := by rw [le_word, v1]; exact c2
  rw [ite_eq_left go]
  obtain ⟨o, g1, b1, r2, e, -, none'⟩ := take_next_spec (inner.unpoured)
  rw [r2, bind_ok]
  simp only [uncurry_apply_pair]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := none' rfl
    have nothing : s.next = none := by
      rw [next_eq, inner.pick_eq, e]; rfl
    obtain ⟨g', row', run, facts⟩ := quiet (rest fun c => by rw [nothing] at c; cases c.2.2)
    exact ⟨g', b1, row', out, by simp only [bind_ok, uncurry_apply_pair, run], facts⟩
  | some x =>
    obtain ⟨t, G, index, size, row1, flow1, next, r3, r4, smss, product, rfl, mid, still⟩ := sent_spec h hn now early few pace c1 c2 r2
    obtain ⟨start, r5, v5⟩ := mul64 (x := index) (y := flow1.smss) (by rw [smss]; exact product)
    obtain ⟨out2, r6, v6⟩ := success (alloc.vec.Vec.push_spec out { x with start := start, size := size } space)
    obtain ⟨g', row', run, holds, still'⟩ := leave_spec mid (by omega)
    have done : s.act now.val = (filled (s.transmit t ⟨index.val * flow.smss.val, size.val, x.again⟩ now.val), [⟨index.val * flow.smss.val, size.val, x.again⟩]) := by
      unfold BbrSpec.Sender.act filled
      rw [next]
      dsimp only
      rw [ite_eq_left (show s.room = true ∧ s.due ≤ now.val from ⟨c1, c2⟩)]
    refine ⟨g', b1, row', out2, by simp only [bind_ok, uncurry_apply_pair, r3, r4, r5, r6, run], ?_, ?_, still.trans still'⟩
    · rw [done]; exact holds
    · rw [done, v6, List.map_append]
      congr 1
      unfold segmentOf
      simp only [List.map_cons, List.map_nil, v5, smss]

end BbrProof
