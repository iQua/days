import Proof.Bbr.Deliver

/-!
# `deliver`, and the packets that leave the window
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}
  {r : bbr.Sample} {rs : Sample}

/-- The step of the fold in `onAck`. -/
def sampled (now : ℕ) (x : Conn × Sample) (q : BbrSpec.Packet) : Conn × Sample := BbrSpec.Sender.updateRateSample x.1 x.2 now q

theorem sampled_room (h : Room n p a s) (newly : rs.newlyAcked = p) (now : ℕ) (q : BbrSpec.Packet) :
    Room (n + q.size) (p + q.size) (a + q.size) { s with conn := (sampled now (s.conn, rs) q).1 } ∧
      (sampled now (s.conn, rs) q).2.newlyAcked = p + q.size := by
  have inflight : (if q.inFlight then s.conn.inflight - q.size else s.conn.inflight) ≤ s.conn.inflight := by
    split
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
  unfold sampled BbrSpec.Sender.updateRateSample
  dsimp only
  split
  · exact ⟨room_delivered h _ _ rfl inflight rfl rfl, by dsimp only; rw [newly]⟩
  · exact ⟨room_delivered h _ _ rfl inflight rfl rfl, by dsimp only; rw [newly]⟩

theorem Records.some_waiting (r : Records ps b f first last) {i : ℕ} (h : first ≤ i) (h' : i < last)
    (yes : waits (packetAt f ps i) = true) : 1 ≤ b.waiting.val := by
  rw [r.waiting]
  refine List.countP_pos_iff.mpr ⟨packetAt f ps i, ?_, yes⟩
  exact List.mem_map.mpr ⟨i, by rw [List.mem_range'_1]; omega, rfl⟩

/-- What one call of `deliver` reaches: `out` is the fold of the specification over the packets that arrive. -/
structure Arrived (b : bbr.Bbr) (f : bbr.Flow) (l : Kept) (ps : bbr.packets.Packets) (first last : ℕ) (s : Sender) (n p a : ℕ)
    (from' «end» most : ℕ) (q : bbr.Bbr × bbr.packets.Packets × bbr.Sample) (out : Conn × Sample) : Prop where
  stands : Stands q.1 f { l with rest := ⟨q.1.waiting, b.examined, f.smss, f.total, s.packets⟩ } { s with conn := out.1 }
  sample : Fresh q.2.2 out.2
  records : Records q.2.1 q.1 f first last
  marks : ∀ j, first ≤ j → j < last → packetAt f q.2.1 j =
    if from' ≤ j ∧ j < «end» then { packetAt f ps j with isDelivered := true } else packetAt f ps j
  room : ∃ v ≤ most, out.2.newlyAcked = p + v ∧ Room (n + v) (p + v) (a + v) { s with conn := out.1 }

theorem deliver_loop_spec («end» now : U64) (hend : «end».val ≤ last) :
    ∀ (m : ℕ) (b : bbr.Bbr) (l : Kept) (s : Sender) (ps : bbr.packets.Packets) (r : bbr.Sample) (rs : Sample) (n p a : ℕ) (index : U64),
      m = «end».val - index.val → first ≤ index.val → Stands b f l s → Room n p a s → n + m * f.smss.val ≤ topBudget →
      Records ps b f first last → Fresh r rs → rs.newlyAcked = p →
      bbr.Bbr.deliver_loop b f ps r «end» now index ⦃ q => Arrived b f l ps first last s n p a index.val «end».val (m * f.smss.val) q
        ((((List.range' index.val m).map (packetAt f ps)).filter (fun p => !p.isDelivered)).foldl (sampled now.val) (s.conn, rs)) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro b l s ps r rs n p a index hm hi st h hn rec fr newly
    rw [bbr.Bbr.deliver_loop.eq_def, ite_eq_right (fun e => by have := (lt_word _ _).mp e; omega), WP.spec_ok]
    exact ⟨st.same_rest, fr, rec, fun j _ _ => by rw [ite_eq_right (by omega)], 0, Nat.zero_le _, newly, h⟩
  | succ m ih =>
    intro b l s ps r rs n p a index hm hi st h hn rec fr newly
    have hi' : index.val < last := by omega
    obtain ⟨k, slots, room⟩ := rec.slots hi hi'
    have word := u64_lt «end»
    obtain ⟨i, r1, v1⟩ := add64 (x := index) (y := 1#u64) (by show _ + 1 < _; omega)
    have v1 : i.val = index.val + 1 := v1
    have budget : n + f.smss.val + m * f.smss.val = n + (m + 1) * f.smss.val := by rw [Nat.succ_mul]; omega
    have w := small st h (by omega)
    have counted := w.acked
    have delivered := w.delivered
    have whole := w.budget
    have most := w.most
    obtain ⟨size, r2, v2, le, inside⟩ := packet_size_eq rec index hi' (view ps index.val)
    have total := rec.total
    obtain ⟨x, r3, v3⟩ := mul64 (x := index) (y := f.smss) (by omega)
    obtain ⟨stop, r4, v4⟩ := add64 (x := x) (y := size) (by omega)
    have hstop : stop.val = (packetAt f ps index.val).stop := by
      rw [v4, v3, v2, packetOf_size]; rfl
    rw [bbr.Bbr.deliver_loop.eq_def, ite_eq_left ((lt_word _ _).mpr (by omega)), get_eq slots, bind_ok, is_delivered_eq f index.val, bind_ok]
    generalize hout : (if (packetAt f ps index.val).isDelivered then (s.conn, rs) else
      sampled now.val (s.conn, rs) (packetAt f ps index.val)) = out1
    have one : (if (packetOf f index.val (view ps index.val)).isDelivered then ok (b, f, ps, r) else do
          let packets2 ← bbr.packets.Packets.set_delivered ps index
          let b1 ← bbr.packets.Packet.is_lost (view ps index.val)
          let self2 ← if b1 then do
              let i ← lift (core.num.U64.saturating_sub b.waiting 1#u64)
              ok { b with waiting := i }
            else ok b
          let size ← bbr.packet_size f index
          let i ← index * f.smss
          let stop ← i + size
          let (self3, sample2) ← bbr.Bbr.update_rate_sample self2 r (view ps index.val) stop size now
          ok (self3, f, packets2, sample2)) ⦃ q => q.2.1 = f ∧
        Arrived b f l ps first last s n p a index.val (index.val + 1) f.smss.val (q.1, q.2.2) out1 ⦄ := by
      by_cases old : (packetOf f index.val (view ps index.val)).isDelivered = true
      · have old' : (packetAt f ps index.val).isDelivered = true := old
        rw [ite_eq_left old, WP.spec_ok, ← hout, ite_eq_left old']
        refine ⟨rfl, st.same_rest, fr, rec, fun j _ _ => ?_, 0, Nat.zero_le _, newly, h⟩
        split
        · have : j = index.val := by omega
          rw [this]
          have : ∀ q : BbrSpec.Packet, q.isDelivered = true → q = { q with isDelivered := true } := by
            intro q hq; rw [← hq]
          exact this _ old'
        · rfl
      · have old' : ¬ (packetAt f ps index.val).isDelivered = true := old
        rw [ite_eq_right old, ← hout, ite_eq_right old']
        obtain ⟨q, r5, slots', written⟩ := set_delivered_eq slots index
        have waited : ∃ b1 : bbr.Bbr, ((if (packetOf f index.val (view ps index.val)).isLost then do
              let i ← lift (core.num.U64.saturating_sub b.waiting 1#u64)
              ok { b with waiting := i }
            else ok b) : Result bbr.Bbr) = ok b1 ∧ b1 = { b with waiting := b1.waiting } ∧
            b1.waiting.val + (waits (packetAt f ps index.val)).toNat = b.waiting.val := by
          have open' : (packetAt f ps index.val).isDelivered = false := by simpa using old'
          by_cases lost : (packetOf f index.val (view ps index.val)).isLost = true
          · have yes : waits (packetAt f ps index.val) = true := by
              unfold waits; rw [open']
              have : (packetAt f ps index.val).isLost = true := lost
              rw [this]; rfl
            have positive := rec.some_waiting hi hi' yes
            rw [ite_eq_left lost]
            refine ⟨{ b with waiting := core.num.U64.saturating_sub b.waiting 1#u64 }, by simp only [lift, bind_ok], rfl, ?_⟩
            have one : (1#u64 : U64).val = 1 := rfl
            rw [yes]
            show (core.num.U64.saturating_sub b.waiting 1#u64).val + 1 = _
            rw [sat_sub, one]; omega
          · have no : waits (packetAt f ps index.val) = false := by
              unfold waits
              have : (packetAt f ps index.val).isLost = false := Bool.eq_false_of_not_eq_true lost
              rw [this]; rfl
            rw [ite_eq_right lost]
            exact ⟨b, rfl, rfl, by rw [no]; rfl⟩
        obtain ⟨b1, r6, shape, count⟩ := waited
        have st1 : Stands b1 f { l with rest := ⟨b1.waiting, b.examined, f.smss, f.total, s.packets⟩ } s := by rw [shape]; exact st.waiting _
        have same : b1.delivered = b.delivered := by rw [shape]
        have newly' : r.newly_acked.val = p := by
          have : rs.newlyAcked = r.newly_acked.val := fr.newlyAcked
          omega
        rw [r5, bind_ok, is_lost_eq f index.val, bind_ok, r6, bind_ok, r2, bind_ok, r3, bind_ok, r4, bind_ok]
        refine WP.spec_bind (update_rate_sample_spec st1 fr index.val (view ps index.val) stop size now hstop v2
          (by omega) (by rw [same]; omega)) ?_
        rintro ⟨b2, r2'⟩ ⟨st2, fr2⟩
        rw [uncurry_apply_pair, WP.spec_ok]
        dsimp only at st2 fr2
        have waiting : b2.waiting = b1.waiting := congrArg Others.waiting st2.rest
        obtain ⟨here, other⟩ := written_at (f := f) written slots room hi hi'
        rw [packetOf_delivered] at here
        obtain ⟨room1, newly1⟩ := sampled_room h newly now.val (packetAt f ps index.val)
        have size_eq : (packetAt f ps index.val).size = size.val := v2.symm
        refine ⟨rfl, ?_, fr2, ?_, ?_, size.val, le, ?_, ?_⟩
        · show Stands b2 f { l with rest := ⟨b2.waiting, b.examined, f.smss, f.total, s.packets⟩ } _
          rw [waiting]; exact st2
        · refine rec.write slots room slots' written hi hi' ?_
          rw [packetOf_delivered, waiting, count]
          have : waits { packetOf f index.val (view ps index.val) with isDelivered := true } = false := by
            unfold waits; simp
          rw [this]; rfl
        · intro j h1 h2
          by_cases e : j = index.val
          · rw [ite_eq_left (by omega), e]; exact here
          · rw [ite_eq_right (by omega)]; exact other j h1 h2 e
        · rw [newly1, size_eq]
        · rw [← size_eq]; exact room1
    refine WP.spec_bind one ?_
    rintro ⟨b1, f1, ps1, r1'⟩ ⟨same, st1, fr1, rec1, marks1, v, lev, newly1, h1⟩
    dsimp only at same st1 fr1 rec1 marks1
    subst same
    rw [uncurry_apply_pair, uncurry_apply_pair, uncurry_apply_pair, r1, bind_ok]
    refine WP.spec_mono (ih b1 _ _ ps1 r1' _ _ _ _ i (by omega) (by omega) st1 h1 (by omega) rec1 fr1 newly1) ?_
    rintro ⟨b2, ps2, r2'⟩ ⟨st2, fr2, rec2, marks2, v', lev', newly2, h2⟩
    dsimp only at st2 fr2 rec2 marks2
    have examined : b1.examined = b.examined := congrArg Others.examined st1.rest
    have tail : (List.range' i.val m).map (packetAt f1 ps1) = (List.range' (index.val + 1) m).map (packetAt f1 ps) := by
      rw [v1]
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range'_1] at hj
      rw [marks1 j (by omega) (by omega), ite_eq_right (by omega)]
    have fold : (((List.range' index.val (m + 1)).map (packetAt f1 ps)).filter (fun p => !p.isDelivered)).foldl
        (sampled now.val) (s.conn, rs) = (((List.range' i.val m).map (packetAt f1 ps1)).filter (fun p => !p.isDelivered)).foldl
        (sampled now.val) out1 := by
      rw [tail, List.range'_succ, List.map_cons, List.filter_cons, ← hout]
      cases (packetAt f1 ps index.val).isDelivered <;> rfl
    rw [fold]
    refine ⟨by rw [← examined]; exact st2, fr2, rec2, fun j h1 h2 => ?_, v + v', ?_, ?_, ?_⟩
    · show packetAt f1 ps2 j = _
      rw [marks2 j h1 h2, marks1 j h1 h2, v1]
      by_cases e : j = index.val
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      · by_cases yes : index.val + 1 ≤ j ∧ j < «end».val
        · rw [ite_eq_left yes, ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right yes, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [Nat.succ_mul]; omega
    · rw [← Nat.add_assoc]; exact newly2
    · rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h2

/-- **The packets `first'..end` arrive.** `arrived` is the predicate of `onAck` for them; the fold and the list are those of
`onAck`. -/
theorem deliver_spec (w : Whole b f ps first last s) (h : Room n p a s) (hn : n + (last - first) * f.smss.val ≤ topBudget)
    (fr : Fresh r rs) (newly : rs.newlyAcked = p) (first' «end» now : U64) (hfirst : first ≤ first'.val) (hend : «end».val ≤ last)
    (arrived : BbrSpec.Packet → Bool)
    (covers : ∀ i, first ≤ i → i < last → arrived (packetAt f ps i) =
      (!(packetAt f ps i).isDelivered && decide (first'.val ≤ i ∧ i < «end».val))) :
    bbr.Bbr.deliver b f ps r first' «end» now ⦃ q =>
      let out := (s.packets.filter arrived).foldl (sampled now.val) (s.conn, rs)
      let s' : Sender := { s with
        conn := out.1, packets := s.packets.map fun p => if arrived p then { p with isDelivered := true } else p }
      Whole q.1 f q.2.1 first last s' ∧ Fresh q.2.2 out.2 ∧
      ∃ v ≤ (last - first) * f.smss.val, out.2.newlyAcked = p + v ∧ Room (n + v) (p + v) (a + v) s' ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  have few : («end».val - first'.val) * f.smss.val ≤ (last - first) * f.smss.val := Nat.mul_le_mul_right _ (by omega)
  have list : s.packets.filter arrived =
      ((List.range' first'.val («end».val - first'.val)).map (packetAt f ps)).filter (fun p => !p.isDelivered) := by
    rw [w.packets]
    by_cases empty : «end».val ≤ first'.val
    · have : «end».val - first'.val = 0 := by omega
      rw [this, List.range'_zero, List.map_nil, List.filter_nil, List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_window hx
      rw [covers i h1 h2, decide_eq_false (by omega), Bool.and_false]; simp
    · rw [filter_window (from' := first'.val) (to' := «end».val) hfirst (by omega) hend
        (fun i h1 h2 out => by rw [covers i h1 h2, decide_eq_false (by omega), Bool.and_false])]
      refine List.filter_congr fun x hx => ?_
      obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range'_1] at inside
      rw [covers i (by omega) (by omega), decide_eq_true (by omega), Bool.and_true]
  refine WP.spec_mono (deliver_loop_spec «end» now hend _ b l s ps r rs n p a first' rfl hfirst st h (by omega) w.records fr newly) ?_
  rintro ⟨b1, ps1, r1⟩ ⟨st1, fr1, rec1, marks, v, le, newly1, h1⟩
  dsimp only at st1 fr1 rec1 marks
  rw [list]
  have after : s.packets.map (fun p => if arrived p then { p with isDelivered := true } else p) = window f ps1 first last := by
    rw [w.packets]
    unfold window
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    have h2 : i < last := by omega
    show (if arrived (packetAt f ps i) = true then _ else _) = _
    rw [marks i hi.1 h2, covers i hi.1 h2]
    by_cases inside : first'.val ≤ i ∧ i < «end».val
    · rw [ite_eq_left inside, decide_eq_true inside, Bool.and_true]
      cases e : (packetAt f ps i).isDelivered
      · rfl
      · rw [Bool.not_true, ite_eq_right (by decide), ← e]
    · rw [ite_eq_right inside, decide_eq_false inside, Bool.and_false, ite_eq_right (by decide)]
  rw [after]
  refine ⟨⟨⟨_, good.rest _, st1.packets _⟩, rec1, rfl,
    by rw [show b1.examined = b.examined from congrArg Others.examined st1.rest]; exact w.below, ?_⟩, fr1, v, by omega, newly1, h1.packets _⟩
  have examined : b1.examined = b.examined := congrArg Others.examined st1.rest
  intro i h1 h2 below flying
  dsimp only at below
  rw [examined] at below
  rw [marks i h1 h2] at flying ⊢
  by_cases inside : first'.val ≤ i ∧ i < «end».val
  · rw [ite_eq_left inside] at flying
    unfold BbrSpec.Packet.inFlight at flying
    simp at flying
  · rw [ite_eq_right inside] at flying ⊢
    exact w.examined i h1 h2 below flying

/-- `sample_rtt` between two calls. -/
theorem sample_rtt_whole (w : Whole b f ps first last s) (fr : Fresh r rs) (rtt : U64) :
    bbr.Bbr.sample_rtt b r rtt ⦃ q =>
      Whole q.1 f ps first last { s with conn.minRtt := if rs.hasData then min s.conn.minRtt rtt.val else s.conn.minRtt } ∧
      Samples q.2 { rs with rtt := if rs.hasData then some rtt.val else none } ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  refine WP.spec_mono (sample_rtt_spec st fr rtt) fun q hq => ?_
  have rest := hq.1.rest.trans st.rest.symm
  refine ⟨⟨⟨l, good, hq.1⟩, w.records.congr (congrArg Others.waiting rest), w.packets,
    by rw [show q.1.examined = b.examined from congrArg Others.examined rest]; exact w.below, ?_⟩, hq.2⟩
  rw [show q.1.examined = b.examined from congrArg Others.examined rest]
  exact w.examined

/-- SND.UNA moves to packet `k`: the packets below it have arrived and leave the list. The store does not change. -/
theorem Whole.advance (w : Whole b f ps first last s) {k una : ℕ} (hk : first ≤ k) (hk' : k ≤ last)
    (gone : ∀ i, first ≤ i → i < k → (packetAt f ps i).isDelivered = true)
    (edge : ∀ i, first ≤ i → i < last → (una < (packetAt f ps i).stop ↔ k ≤ i)) :
    Whole b f ps k last { s with packets := s.packets.filter fun p => decide (una < p.stop) } := by
  obtain ⟨l, good, st⟩ := w.stands
  have kept : (window f ps first last).filter (fun p => decide (una < p.stop)) = window f ps k last := by
    rw [filter_window (from' := k) (to' := last) hk hk' (Nat.le_refl _)
      (fun i h1 h2 out => decide_eq_false (by rw [edge i h1 h2]; omega))]
    refine List.filter_eq_self.mpr fun x hx => ?_
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at inside
    exact decide_eq_true ((edge i (by omega) (by omega)).mpr inside.1)
  have count : (window f ps first last).countP waits = (window f ps k last).countP waits := by
    have waiting : ∀ i, first ≤ i → i < last → (i < k ∨ last ≤ i) → waits (packetAt f ps i) = false := by
      intro i h1 h2 out
      unfold waits
      rw [gone i h1 (by omega)]; simp
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, filter_window hk hk' (Nat.le_refl _) waiting]
    rfl
  have ring : Ring ps k last := by
    rcases w.records.ring with ⟨zero, empty⟩ | ⟨j, slots, room⟩
    · exact .inl ⟨zero, by omega⟩
    · exact .inr ⟨j, slots, by omega⟩
  refine ⟨⟨_, good.rest _, st.packets _⟩, ⟨ring, ?_, w.records.inside, w.records.total, by have := w.records.few; omega⟩, ?_, w.below, ?_⟩
  · rw [← count]; exact w.records.waiting
  · show s.packets.filter _ = _
    rw [w.packets, kept]
  · exact fun i h1 => w.examined i (by omega)

end BbrProof
