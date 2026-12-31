import Proof.Bbr.Reported
import Proof.Bbr.Expire

/-!
# The first part of an ACK

`hear_spec`: the packets that an ACK acknowledges or reports arrive, the RTT is sampled, and the packets below SND.UNA leave the list.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf blocksOf ackOf)
open SackSpec (Ack isSacked beyond mark update)
open BbrSpec (Sender Sample divUp)

/-! ## The scoreboard after the blocks -/

theorem beyond_octets (una : ℕ) (rs : List SackSpec.Range) (x : ℕ) : isSacked (beyond una rs) x ↔ una ≤ x ∧ isSacked rs x := by
  unfold isSacked beyond
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, h⟩, rfl⟩, h1, h2⟩
    dsimp only at h1 h2
    exact ⟨by omega, r, hr, by omega, h2⟩
  · rintro ⟨h, r, hr, h1, h2⟩
    exact ⟨_, ⟨r, ⟨hr, by omega⟩, rfl⟩, by dsimp only; omega, h2⟩

theorem update_octets (una nxt : ℕ) (rs blocks : List SackSpec.Range) (x : ℕ) :
    isSacked (update una nxt rs blocks) x ↔ (una ≤ x ∧ isSacked rs x) ∨ (una ≤ x ∧ x < nxt ∧ isSacked blocks x) := by
  have key : ∀ (blocks rs : List SackSpec.Range), isSacked (blocks.foldl (SackSpec.markPart una nxt) rs) x ↔
      isSacked rs x ∨ (una ≤ x ∧ x < nxt ∧ isSacked blocks x) := by
    intro blocks
    induction blocks with
    | nil =>
      intro rs
      rw [List.foldl_nil]
      exact ⟨.inl, fun h => h.elim id fun h => by obtain ⟨-, -, _, h, -⟩ := h; cases h⟩
    | cons c blocks ih =>
      intro rs
      rw [List.foldl_cons, ih]
      have all : isSacked (c :: blocks) x ↔ (c.1 ≤ x ∧ x < c.2) ∨ isSacked blocks x := by
        unfold isSacked; simp only [List.mem_cons, exists_eq_or_imp]
      rw [all]
      unfold SackSpec.markPart
      split
      · rw [SackSpec.mark_octets]
        dsimp only
        constructor
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr ⟨by omega, by omega, .inl (by omega)⟩
          · exact .inr ⟨h.1, h.2.1, .inr h.2.2⟩
        · rintro (h | ⟨h1, h2, h | h⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr (by omega))
          · exact .inr ⟨h1, h2, h⟩
      · constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr ⟨h.1, h.2.1, .inr h.2.2⟩
        · rintro (h | ⟨h1, h2, h | h⟩)
          · exact .inl h
          · omega
          · exact .inr ⟨h1, h2, h⟩
  rw [SackSpec.update_eq, key, beyond_octets]

/-- What holds of the ends of all ranges holds after the blocks too. -/
theorem update_ends {P : ℕ → Prop} {una nxt : ℕ} (hu : P una) (hn : P nxt) {rs blocks : List SackSpec.Range} (h1 : ∀ r ∈ rs, P r.1 ∧ P r.2)
    (h2 : ∀ r ∈ blocks, P r.1 ∧ P r.2) : ∀ r ∈ update una nxt rs blocks, P r.1 ∧ P r.2 := by
  have most : ∀ {x y}, P x → P y → P (max x y) := fun {x y} hx hy => by
    rcases Nat.le_total x y with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  have least : ∀ {x y}, P x → P y → P (min x y) := fun {x y} hx hy => by
    rcases Nat.le_total x y with h | h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  have key : ∀ (blocks rs : List SackSpec.Range), (∀ r ∈ rs, P r.1 ∧ P r.2) → (∀ r ∈ blocks, P r.1 ∧ P r.2) →
      ∀ r ∈ blocks.foldl (SackSpec.markPart una nxt) rs, P r.1 ∧ P r.2 := by
    intro blocks
    induction blocks with
    | nil => intro rs h _; exact h
    | cons c blocks ih =>
      intro rs h h'
      rw [List.foldl_cons]
      refine ih _ ?_ fun r hr => h' r (List.mem_cons_of_mem _ hr)
      obtain ⟨c1, c2⟩ := h' c List.mem_cons_self
      unfold SackSpec.markPart
      split
      swap
      · exact h
      intro r hr
      unfold mark at hr
      obtain ⟨j1, j2, -⟩ := SackSpec.joined_ends (max c.1 una) (min c.2 nxt) rs
      rcases List.mem_append.mp hr with hr | hr
      · exact h r (List.mem_filter.mp hr).1
      rcases List.mem_cons.mp hr with rfl | hr
      · constructor
        · rcases j1 with e | ⟨q, hq, -, e⟩
          · rw [e]; exact most c1 hu
          · rw [e]; exact (h q hq).1
        · rcases j2 with e | ⟨q, hq, -, e⟩
          · rw [e]; exact least c2 hn
          · rw [e]; exact (h q hq).2
      · exact h r (List.mem_filter.mp hr).1
  rw [SackSpec.update_eq]
  refine key blocks _ ?_ h2
  intro r hr
  unfold beyond at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have := h1 q (List.mem_filter.mp hq).1
  exact ⟨most this.1 hu, this.2⟩

/-! ## A packet arrives whole -/

theorem whole_below {m t x k : ℕ} (e : Edge m t x) (le : x ≤ t) (pos : 0 < m) (inside : k * m < t) :
    k * m + min m (t - k * m) ≤ x ↔ k * m < x := by
  constructor
  · intro h; omega
  · intro h
    have := e.next le h
    omega

theorem arrives_eq {s : Sender} {ack : Ack} {m t k : ℕ} {p : BbrSpec.Packet} (start : p.start = k * m) (stop : p.stop = k * m + min m (t - k * m))
    (inside : k * m < t) (pos : 0 < m) (una : Edge m t (edgeOf s ack)) (le : edgeOf s ack ≤ s.tcp.nxt) (le' : s.tcp.nxt ≤ t)
    (high : ∀ r ∈ sackedOf s ack, r.2 ≤ s.tcp.nxt) (edges : ∀ r ∈ sackedOf s ack, Edge m t r.1 ∧ Edge m t r.2)
    (held : isSacked s.tcp.sacked p.start → p.isDelivered = true) {c : sack.SackBlocks} (sorted : Sorted (edgeOf s ack) s.tcp.nxt ack.blocks c) :
    arrives s ack p = (!p.isDelivered && decide (p.start < edgeOf s ack ∨ isSacked (blocksOf c) p.start)) := by
  unfold arrives
  cases d : p.isDelivered with
  | true => rfl
  | false =>
    rw [Bool.not_false, Bool.true_and, Bool.true_and]
    have e1 : p.stop ≤ edgeOf s ack ↔ p.start < edgeOf s ack := by rw [start, stop]; exact whole_below una (le.trans le') pos inside
    have e2 : (∃ r ∈ sackedOf s ack, r.1 ≤ p.start ∧ p.stop ≤ r.2) ↔ isSacked (sackedOf s ack) p.start := by
      unfold isSacked
      refine exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => ?_
      rw [start, stop]; exact whole_below (edges r hr).2 ((high r hr).trans le') pos inside
    have e3 : isSacked (sackedOf s ack) p.start ↔ isSacked (blocksOf c) p.start := by
      unfold sackedOf
      rw [update_octets, sorted.octets]
      constructor
      · rintro (h | h)
        · have := held h.2; rw [d] at this; cases this
        · exact h
      · exact .inr
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rw [e1, ← e3, ← e2]

/-! ## The first part -/

/-- The RTT of an ACK. -/
def rttOf (ack : Ack) (now : ℕ) : ℕ := max (now - ack.echo) 1

/-- What the packets see of the first part. The scoreboard and the TCP sender come later. -/
def arrivedAt (s : Sender) (ack : Ack) (now : ℕ) : Sender × Sample :=
  let t := after s.checkAppLimited (arrives s.checkAppLimited ack) now
  ({ t.1 with
      conn := { t.1.conn with minRtt := if t.2.hasData then min t.1.conn.minRtt (rttOf ack now) else t.1.conn.minRtt }
      packets := t.1.packets.filter fun p => decide (edgeOf s.checkAppLimited ack < p.stop) },
    { t.2 with rtt := if t.2.hasData then some (rttOf ack now) else none })

/-- The TCP sender after the first part. -/
def toldTcp (s : Sender) (ack : Ack) (now : ℕ) : SackSpec.Sender :=
  let advanced := decide (s.tcp.una < edgeOf s ack)
  let est := if advanced then s.tcp.est.sample (rttOf ack now) else s.tcp.est
  { s.tcp with una := edgeOf s ack, sacked := sackedOf s ack, est, rto := if advanced then est.rto else s.tcp.rto }

theorem heard_eq (s : Sender) (ack : Ack) (now : ℕ) :
    heard s ack now = ({ (arrivedAt s ack now).1 with tcp := toldTcp s ack now }, (arrivedAt s ack now).2) := by
  have e := (checkAppLimited_tcp s).1
  have e1 : edgeOf s.checkAppLimited ack = edgeOf s ack := by unfold edgeOf; rw [e]
  have e2 : sackedOf s.checkAppLimited ack = sackedOf s ack := by unfold sackedOf; rw [e1, e]
  unfold heard arrivedAt toldTcp rttOf
  simp only [e1, e2, e]
  rfl

theorem arrivedAt_tcp (s : Sender) (ack : Ack) (now : ℕ) : (arrivedAt s ack now).1.tcp = s.tcp := (checkAppLimited_tcp s).1

variable {g : Gen} {b : Board} {row : Row} {tm : Option ℕ} {n : ℕ} {s : Sender}

/-- The records are those of the specification, with their numbers. -/
theorem Core.packet (h : Core g b row tm n s) {p : BbrSpec.Packet} (hp : p ∈ s.packets) : ∃ k, row.first.val ≤ k ∧ k < row.end.val ∧
    p.start = k * g.mss_bytes.val ∧ p.stop = k * g.mss_bytes.val + min g.mss_bytes.val (g.total_bytes.val - k * g.mss_bytes.val) ∧
    k * g.mss_bytes.val < g.total_bytes.val ∧ g.highest_ack.val ≤ p.start ∧ p = packetAt (flowOf g row) row.packets k := by
  have w := h.whole
  rw [w.packets] at hp
  obtain ⟨k, h1, h2, e⟩ := mem_window hp
  have pos : 0 < g.mss_bytes.val := by have := h.room.least; have := h.smss; omega
  have in' : k * g.mss_bytes.val < g.total_bytes.val := w.records.inside k h2
  refine ⟨k, h1, h2, by rw [e]; rfl, by rw [e]; rfl, in', ?_, e⟩
  rw [e]
  show g.highest_ack.val ≤ k * g.mss_bytes.val
  exact (divUp_le pos).mp (by rw [← h.first]; exact h1)

theorem Core.sorted (h : Core g b row tm n s) : s.packets.Pairwise fun p q => p.start < q.start := by
  have pos : 0 < g.mss_bytes.val := by have := h.room.least; have := h.smss; omega
  rw [h.whole.packets]
  unfold window
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range'
  intro i j lt
  exact Nat.mul_lt_mul_of_pos_right lt pos

theorem sample_zero : ∃ r : bbr.Sample, bbr.Sample.Insts.CoreDefaultDefault.default = ok r ∧ Fresh r {} := by
  refine ⟨_, ?_, fresh_empty _ rfl⟩
  unfold bbr.Sample.Insts.CoreDefaultDefault.default
  rw [show core.default.DefaultBool.default = ok false from rfl, bind_ok]
  rfl

/-- **The packets arrive.** -/
theorem hear_spec (h : Holds g b row tm n s) (ack : sack.SackAck) (good : Whole.Ack s (ackOf ack)) (now una rtt : U64)
    (hu : una.val = edgeOf s (ackOf ack)) (hr : rtt.val = rttOf (ackOf ack) now.val) (budget : n + 2 * (s.packets.length * s.smss) ≤ topBudget) :
    ∃ b0 sample0 row1 sample1 blocks row2 sample2 b1 sample3,
      bbr.Bbr.check_if_application_limited row.state (flowOf g row) (g.total_bytes <= g.next_sequence) = ok b0 ∧
      bbr.Sample.Insts.CoreDefaultDefault.default = ok sample0 ∧
      sack.bbr.deliver { row with state := b0 } (flowOf g row) sample0 g.highest_ack una now = ok (row1, sample1) ∧
      sack.bbr.ascending ack.blocks una g.next_sequence = ok blocks ∧
      sack.bbr.deliver_reported row1 (flowOf g row) b blocks sample1 now = ok (row2, sample2) ∧
      bbr.Bbr.sample_rtt row2.state sample2 rtt = ok (b1, sample3) ∧
      row2 = { row with state := row2.state, packets := row2.packets } ∧
      b0.inflight.val = s.checkAppLimited.conn.inflight ∧ b0.inflight.val ≤ n ∧
      Samples sample3 (arrivedAt s (ackOf ack) now.val).2 ∧ Plain (arrivedAt s (ackOf ack) now.val).2 ∧
      (arrivedAt s (ackOf ack) now.val).2.newlyAcked ≤ s.packets.length * s.smss ∧
      Whole b1 (flowOf g row) row2.packets (divUp una.val g.mss_bytes.val) row.end.val (arrivedAt s (ackOf ack) now.val).1 ∧
      Room (n + (arrivedAt s (ackOf ack) now.val).2.newlyAcked) (arrivedAt s (ackOf ack) now.val).2.newlyAcked
        (arrivedAt s (ackOf ack) now.val).2.newlyAcked (arrivedAt s (ackOf ack) now.val).1 := by
  have m := h.toCore.smss
  have least := h.room.least
  have pos : 0 < g.mss_bytes.val := by omega
  have sound := h.toCore.sound
  have tcp := h.tcp
  have t1 : s.tcp.una = g.highest_ack.val := by rw [tcp]; rfl
  have t2 : s.tcp.nxt = g.next_sequence.val := by rw [tcp]; rfl
  have t3 : s.tcp.total = g.total_bytes.val := by rw [tcp]; rfl
  have t4 : s.tcp.sacked = SackProof.Ring.view b.ranges := by rw [tcp]; rfl
  have le1 : g.highest_ack.val ≤ g.next_sequence.val := by rw [← t1, ← t2]; exact sound.una
  have le2 : g.next_sequence.val ≤ g.total_bytes.val := by rw [← t2, ← t3]; exact sound.nxt
  obtain ⟨e1, e2⟩ := checkAppLimited_tcp s
  have ea : edgeOf s.checkAppLimited (ackOf ack) = una.val := by rw [hu]; unfold edgeOf; rw [e1]
  have low : g.highest_ack.val ≤ una.val := by rw [hu]; unfold edgeOf; omega
  have high : una.val ≤ g.next_sequence.val := by rw [hu]; unfold edgeOf; omega
  -- the boundaries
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
  have es : sackedOf s.checkAppLimited (ackOf ack) = update una.val g.next_sequence.val s.tcp.sacked (ackOf ack).blocks := by
    unfold sackedOf; rw [ea, e1, t2]
  have edges : ∀ r ∈ sackedOf s.checkAppLimited (ackOf ack), Edge g.mss_bytes.val g.total_bytes.val r.1 ∧ Edge g.mss_bytes.val g.total_bytes.val r.2 := by
    rw [es, t4]
    refine update_ends edge h.nxt h.ranges fun r hr => ?_
    have := good.blocks r hr
    rwa [m, t3] at this
  have within : SackSpec.Within una.val g.next_sequence.val (sackedOf s.checkAppLimited (ackOf ack)) := by
    rw [es]
    have := sound.board
    rw [t2] at this
    exact SackSpec.update_within this _
  obtain ⟨c, r4, sorted⟩ := ascending_spec ack.blocks una g.next_sequence
  -- the deliveries
  obtain ⟨b0, r1, w1, h1⟩ := success (check_if_application_limited_whole h.whole h.room (by omega) (g.total_bytes ≤ g.next_sequence) (by rw [tcp]; rfl))
  obtain ⟨sample0, r2, empty⟩ := sample_zero
  have m1 : (flowOf g row).smss.val = g.mss_bytes.val := rfl
  have scene : Scene s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) (flowOf g row) row.first.val row.end.val n now.val := by
    refine ⟨by rw [e2]; exact h.toCore.sorted, ?_, by rw [e2]; exact h.toCore.count, pos, by rw [e2, m1, ← m]; exact budget⟩
    rw [e2]
    intro p hp
    obtain ⟨k, -, -, h1, h2, -⟩ := h.toCore.packet hp
    unfold BbrSpec.Packet.size
    rw [h1, h2, m1]; omega
  have means : ∀ p ∈ s.checkAppLimited.packets, arrives s.checkAppLimited (ackOf ack) p =
      (!p.isDelivered && decide (p.start < una.val ∨ isSacked (blocksOf c) p.start)) := by
    rw [e2]
    intro p hp
    obtain ⟨k, -, -, h1, h2, h3, -⟩ := h.toCore.packet hp
    have := arrives_eq (s := s.checkAppLimited) (ack := ackOf ack) (c := c) h1 h2 h3 pos (by rw [ea]; exact edge) (by rw [ea, e1, t2]; exact high)
      (by rw [e1, t2]; exact le2) (by rw [e1, t2]; exact within.high) edges (by rw [e1]; exact h.held p hp) (by rw [ea, e1, t2]; exact sorted)
    rwa [ea] at this
  obtain ⟨row1, sample1, row2, sample2, r3, r5, w2, fresh, room2, frame⟩ := reported_spec (row := { row with state := b0 }) (sample := sample0) scene h.rep.good
    (by have := sound.board.sep; rwa [t4] at this) (by rw [e2, ← t4]; exact h.held) sorted low high (by rw [h.first]; rfl) (by rw [h.last]; rfl)
    (by
      rw [e2]; intro p hp
      obtain ⟨_, -, -, -, -, -, le, -⟩ := h.toCore.packet hp
      exact le) means w1 h1 empty
  obtain ⟨⟨b1, sample3⟩, r6, w3, samples⟩ := success (sample_rtt_whole w2 fresh rtt)
  dsimp only at w3 samples
  have w4 := Whole.advance (k := divUp una.val g.mss_bytes.val) (una := una.val) w3 (by rw [h.first]; exact divUp_mono low) (by rw [h.last]; exact divUp_mono high)
    (by
      intro i h1 h2
      have mem : packetAt (flowOf g row) row2.packets i ∈ (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1.packets := by
        rw [w2.packets]
        exact List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by
          have : divUp una.val g.mss_bytes.val ≤ row.end.val := by rw [h.last]; exact divUp_mono high
          omega⟩, rfl⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.mp mem
      by_cases c : arrives s.checkAppLimited (ackOf ack) p = true
      · rw [ite_eq_left c] at e; rw [← e]
      · rw [ite_eq_right c] at e
        have start : p.start < una.val := by rw [e]; exact (lt_divUp pos).mp h2
        rw [means p hp, decide_eq_true (Or.inl start), Bool.and_true] at c
        rw [← e]; simpa using c)
    (by
      intro i h1 h2
      have in' : i * g.mss_bytes.val < g.total_bytes.val := h.whole.records.inside i h2
      have := whole_below edge (high.trans le2) pos in'
      show una.val < i * g.mss_bytes.val + min g.mss_bytes.val (g.total_bytes.val - i * g.mss_bytes.val) ↔ _
      rw [divUp_le pos]; omega)
  have conn : b0.inflight.val = s.checkAppLimited.conn.inflight := by
    obtain ⟨l, -, st⟩ := w1.stands
    rw [st.conn]; rfl
  have shape : arrivedAt s (ackOf ack) now.val =
      ({ (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1 with
        conn := { (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1.conn with
          minRtt := if (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).2.hasData then
            min (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1.conn.minRtt rtt.val
            else (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1.conn.minRtt }
        packets := (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).1.packets.filter fun p => decide (una.val < p.stop) },
      { (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).2 with
        rtt := if (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).2.hasData then some rtt.val else none }) := by
    unfold arrivedAt
    rw [ea, hr]
  have newly := after_newly (s := s.checkAppLimited) scene.sizes (arrives s.checkAppLimited (ackOf ack)) now.val
  rw [e2, m1, ← m] at newly
  have plain : Plain (after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val).2 := by
    refine plain_fold _ _ _ (fun x hx => ?_) ⟨Nat.zero_le _, rfl, rfl⟩
    have := (List.mem_filter.mp hx).1
    rw [e2, h.whole.packets] at this
    exact window_small x this
  generalize after s.checkAppLimited (arrives s.checkAppLimited (ackOf ack)) now.val = t at *
  refine ⟨b0, sample0, row1, sample1, c, row2, sample2, b1, sample3, r1, r2, r3, r4, r5, r6, frame, conn, by rw [conn]; exact h1.inflight, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]; exact samples
  · rw [shape]; exact plain
  · rw [shape]; exact newly
  · rw [shape]; exact w4
  · rw [shape]
    cases room2
    constructor <;> assumption

end BbrProof
