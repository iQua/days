import Proof.Bbr.Blocks
import Proof.Bbr.Arrive

/-!
# The packets that an ACK reports

`deliver_reported` of `executor/src/sack/bbr.rs` goes through the sorted blocks and through the holes of the old scoreboard in each block.
It delivers the packets in ascending order, and each at most once. `reported_spec` says that the result is the fold of `onAck` over the
packets that arrive.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep blocksOf pair)
open SackProof.Ring (Good)
open SackSpec (isSacked Separate)
open BbrSpec (Sender Sample Conn divUp)

/-! ## The next hole in a block -/

/-- What `hole_from` says of the octets from `start` to `stop`: those below the first number are on the scoreboard, those between the two are
not. `stop` need not be the end of the window. -/
structure Hole (rs : List SackSpec.Range) (start stop : ℕ) (h : ℕ × ℕ) : Prop where
  low : start ≤ h.1
  middle : h.1 ≤ h.2
  high : h.2 ≤ stop
  more : start < h.2
  known : ∀ z, start ≤ z → z < h.1 → isSacked rs z
  new : ∀ z, h.1 ≤ z → z < h.2 → ¬ isSacked rs z

/-- The hole within the block, as `deliver_reported` cuts it. -/
def cut (stop : U64) : Option sack.Range → U64 × U64
  | none => (stop, stop)
  | some h => (core.cmp.impls.OrdU64.min h.start stop, core.cmp.impls.OrdU64.min h.end stop)

theorem hole_spec {b : Board} (good : Good b.ranges) (sep : Separate (SackProof.Ring.view b.ranges)) (start stop : U64) (lt : start.val < stop.val) :
    ∃ o, sack.SackSender.hole_from b start stop = ok o ∧
      Hole (SackProof.Ring.view b.ranges) start.val stop.val ((cut stop o).1.val, (cut stop o).2.val) := by
  have one : (1#u64 : U64).val = 1 := rfl
  have c : ¬ stop ≤ start := fun x => by have : stop.val ≤ start.val := x; omega
  obtain ⟨t, ht, tv⟩ := add64 (x := start) (y := 1#u64) (by have := u64_lt stop; omega)
  obtain ⟨k, A, B, hk, hv, kv, left, right⟩ := SackProof.Ring.first_ending_at_spec good t (SackProof.ends_of_separate sep)
  have len : b.ranges.len.val = A.length + B.length := by rw [← SackProof.Ring.view_length, hv]; simp
  rw [hv] at sep ⊢
  obtain ⟨-, sepB, -⟩ := SackSpec.Separate.append sep
  have old : ∀ z, start.val ≤ z → (isSacked (A ++ B) z ↔ isSacked B z) := by
    intro z hz
    unfold isSacked
    constructor
    · rintro ⟨r, hr, h⟩
      rcases List.mem_append.mp hr with hr | hr
      · have := left r hr; omega
      · exact ⟨r, hr, h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, List.mem_append_right _ hr, h⟩
  have finish : ∀ {h : ℕ × ℕ}, Hole B start.val stop.val h → Hole (A ++ B) start.val stop.val h := fun h =>
    ⟨h.low, h.middle, h.high, h.more, fun z h1 h2 => (old z h1).mpr (h.known z h1 h2), fun z h1 h2 => by
      rw [old z (h.low.trans h1)]; exact h.new z h1 h2⟩
  suffices ∃ o, sack.SackSender.hole_from b start stop = ok o ∧ Hole B start.val stop.val ((cut stop o).1.val, (cut stop o).2.val) by
    obtain ⟨o, run, h⟩ := this
    exact ⟨o, run, finish h⟩
  simp only [sack.SackSender.hole_from, c, ↓reduceIte, ht, hk, sack.ring.RangeRing.impl.len, bind_ok]
  cases B with
  | nil =>
    have c1 : ¬ k < b.ranges.len := by simp at len; scalar_tac
    refine ⟨some ⟨start, stop⟩, ?_, ?_⟩
    · simp only [c1, ↓reduceIte, bind_ok]
      change (do let e ← (if k < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k; ok r.start) else ok stop)
                 if start < e then ok (some (⟨start, e⟩ : sack.Range)) else ok none) = _
      simp only [c1, ↓reduceIte, bind_tc_ok, show start < stop from lt]
    · unfold cut
      dsimp only
      rw [min_word, min_word]
      refine ⟨by omega, by omega, by omega, by omega, fun z h1 h2 => by omega, ?_⟩
      rintro z - - ⟨r, hr, -⟩; cases hr
  | cons r D =>
    have c1 : k < b.ranges.len := by simp at len; scalar_tac
    obtain ⟨x, hx, xv⟩ := SackProof.Ring.get_at good hv k kv
    have x1 : x.start.val = r.1 := by rw [← xv]; rfl
    have x2 : x.end.val = r.2 := by rw [← xv]; rfl
    have r2 := right r List.mem_cons_self
    have later : ∀ q ∈ D, r.2 < q.1 := (List.pairwise_cons.mp sepB.1).1
    by_cases c2 : x.start ≤ start
    · have c2' : r.1 ≤ start.val := by rw [← x1]; exact c2
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have k1v' : k1.val = k.val + 1 := by scalar_tac
      simp only [c1, ↓reduceIte, hx, bind_ok, c2, hk1]
      cases D with
      | nil =>
        have c3 : ¬ k1 < b.ranges.len := by simp at len; scalar_tac
        have free : ∀ z, r.2 ≤ z → ¬ isSacked [r] z := by
          rintro z hz ⟨q, hq, h⟩
          rw [List.mem_singleton.mp hq] at h; omega
        by_cases c4 : x.end < stop
        · have c4' : r.2 < stop.val := by rw [← x2]; exact c4
          refine ⟨some ⟨x.end, stop⟩, ?_, ?_⟩
          · change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok stop)
                       if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
            simp only [c3, ↓reduceIte, bind_tc_ok, c4]
          · unfold cut
            dsimp only
            rw [min_word, min_word, x2]
            exact ⟨by omega, by omega, by omega, by omega, fun z h1 h2 => ⟨r, List.mem_cons_self, by omega, by omega⟩, fun z h1 _ => free z (by omega)⟩
        · have c4' : ¬ r.2 < stop.val := by rw [← x2]; exact c4
          refine ⟨none, ?_, ?_⟩
          · change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok stop)
                       if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
            simp only [c3, ↓reduceIte, bind_tc_ok, c4]
          · unfold cut
            dsimp only
            exact ⟨by omega, by omega, by omega, by omega, fun z h1 h2 => ⟨r, List.mem_cons_self, by omega, by omega⟩, fun z h1 _ => by omega⟩
      | cons q D =>
        have c3 : k1 < b.ranges.len := by simp at len; scalar_tac
        obtain ⟨y, hy, yv⟩ := SackProof.Ring.get_at (A := A ++ [r]) (b := q) (B := D) good (by rw [hv]; simp) k1 (by simp; omega)
        have y1 : y.start.val = q.1 := by rw [← yv]; rfl
        have gap := later q List.mem_cons_self
        have next : ∀ p ∈ D, q.2 < p.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp sepB.1).2).1
        have size := sepB.2 q (by simp)
        have c4 : x.end < y.start := by show x.end.val < y.start.val; omega
        refine ⟨some ⟨x.end, y.start⟩, ?_, ?_⟩
        · change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok stop)
                     if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
          simp only [c3, ↓reduceIte, hy, bind_tc_ok, c4]
        · unfold cut
          dsimp only
          rw [min_word, min_word, x2, y1]
          refine ⟨by omega, by omega, by omega, by omega, fun z h1 h2 => ⟨r, List.mem_cons_self, by omega, by omega⟩, ?_⟩
          rintro z h1 h2 ⟨p, hp, h⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · have := next p hp; omega
    · have c2' : start.val < r.1 := by rw [← x1]; exact Nat.lt_of_not_le c2
      have c4 : start < x.start := by show start.val < x.start.val; omega
      have size := sepB.2 r List.mem_cons_self
      refine ⟨some ⟨start, x.start⟩, ?_, ?_⟩
      · simp only [c1, ↓reduceIte, hx, bind_ok, c2]
        change (do let e ← (if k < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k; ok r.start) else ok stop)
                   if start < e then ok (some (⟨start, e⟩ : sack.Range)) else ok none) = _
        simp only [c1, ↓reduceIte, hx, bind_tc_ok, c4]
      · unfold cut
        dsimp only
        rw [min_word, min_word, x1]
        refine ⟨by omega, by omega, by omega, by omega, fun z h1 h2 => by omega, ?_⟩
        rintro z h1 h2 ⟨p, hp, h⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · have := later p hp; omega

/-! ## Packets arrive in ascending order -/

/-- The packets that `q` names have arrived at `now`: `UpdateRateSample` for each of them, and the mark in the list. -/
def after (s : Sender) (q : BbrSpec.Packet → Bool) (now : ℕ) : Sender × Sample :=
  let out := (s.packets.filter q).foldl (sampled now) (s.conn, {})
  ({ s with conn := out.1, packets := s.packets.map fun p => if q p then { p with isDelivered := true } else p }, out.2)

theorem after_congr {s : Sender} {q q' : BbrSpec.Packet → Bool} (now : ℕ) (same : ∀ p ∈ s.packets, q p = q' p) : after s q now = after s q' now := by
  have e : (s.packets.map fun p => if q p then { p with isDelivered := true } else p) =
      s.packets.map fun p => if q' p then { p with isDelivered := true } else p := List.map_congr_left fun p hp => by rw [same p hp]
  unfold after
  rw [List.filter_congr same, e]

theorem after_none {s : Sender} {q : BbrSpec.Packet → Bool} (now : ℕ) (none' : ∀ p ∈ s.packets, q p = false) : after s q now = (s, {}) := by
  unfold after
  rw [List.filter_eq_nil_iff.mpr (fun p hp => by rw [none' p hp]; exact Bool.false_ne_true)]
  have : (s.packets.map fun p => if q p then { p with isDelivered := true } else p) = s.packets := by
    conv_rhs => rw [← List.map_id s.packets]
    exact List.map_congr_left fun p hp => by rw [none' p hp]; rfl
  rw [this]; rfl

theorem filter_parts {A B : BbrSpec.Packet → Bool} {x : ℕ} : ∀ {l : List BbrSpec.Packet}, l.Pairwise (fun p q => p.start < q.start) →
    (∀ p ∈ l, A p = true → p.start < x) → (∀ p ∈ l, B p = true → x ≤ p.start) → l.filter (fun p => A p || B p) = l.filter A ++ l.filter B := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p l ih =>
    intro sorted low high
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    have ih := ih rest (fun q hq => low q (List.mem_cons_of_mem _ hq)) (fun q hq => high q (List.mem_cons_of_mem _ hq))
    by_cases a : A p = true
    · have b : B p = false := by
        have h1 := low p List.mem_cons_self a
        have h2 := high p List.mem_cons_self
        cases e : B p with
        | false => rfl
        | true => have := h2 e; omega
      simp only [List.filter_cons, a, b, Bool.true_or, ↓reduceIte, Bool.false_eq_true, ih, List.cons_append]
    · have a : A p = false := by simpa using a
      by_cases b : B p = true
      · have h2 := high p List.mem_cons_self b
        have none' : l.filter A = [] := List.filter_eq_nil_iff.mpr fun q hq c => by
          have := low q (List.mem_cons_of_mem _ hq) c
          have := first q hq
          omega
        simp only [List.filter_cons, a, b, Bool.false_or, ↓reduceIte, Bool.false_eq_true, ih, none', List.nil_append]
      · have b : B p = false := by simpa using b
        simp only [List.filter_cons, a, b, Bool.false_or, ↓reduceIte, Bool.false_eq_true, ih]

/-- First the packets of `A`, then those of `B`, which begin later: together those of `C`. -/
theorem after_step {s : Sender} {A B C : BbrSpec.Packet → Bool} {x now : ℕ} (sorted : s.packets.Pairwise fun p q => p.start < q.start)
    (low : ∀ p ∈ s.packets, A p = true → p.start < x) (high : ∀ p ∈ s.packets, B p = true → x ≤ p.start)
    (once : ∀ p : BbrSpec.Packet, B { p with isDelivered := true } = false) (both : ∀ p ∈ s.packets, C p = (A p || B p)) :
    let t := after s A now
    let out := (t.1.packets.filter B).foldl (sampled now) (t.1.conn, t.2)
    (({ t.1 with conn := out.1, packets := t.1.packets.map fun p => if B p then { p with isDelivered := true } else p } : Sender), out.2) = after s C now := by
  dsimp only
  have apart : ∀ p ∈ s.packets, A p = true → B p = false := by
    intro p hp a
    cases e : B p with
    | false => rfl
    | true => have := low p hp a; have := high p hp e; omega
  let m : BbrSpec.Packet → BbrSpec.Packet := fun p => if A p then { p with isDelivered := true } else p
  have found : (after s A now).1.packets.filter B = s.packets.filter B := by
    show (s.packets.map m).filter B = _
    rw [List.filter_map]
    have e : s.packets.filter (B ∘ m) = s.packets.filter B := List.filter_congr fun p hp => by
      show B (m p) = B p
      by_cases a : A p = true
      · rw [apart p hp a]
        show B (if A p then _ else _) = false
        rw [ite_eq_left a]; exact once p
      · show B (if A p then _ else _) = _
        rw [ite_eq_right a]
    rw [e]
    conv_rhs => rw [← List.map_id (s.packets.filter B)]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hp, b⟩ := List.mem_filter.mp hp
    show (if A p then _ else _) = p
    rw [ite_eq_right fun a => by rw [apart p hp a] at b; cases b]
  rw [found]
  unfold after
  rw [List.filter_congr both, filter_parts sorted low high, List.foldl_append]
  dsimp only
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun p hp => ?_
  show (if B (m p) then { m p with isDelivered := true } else m p) = _
  rw [both p hp]
  by_cases a : A p = true
  · have e : m p = { p with isDelivered := true } := ite_eq_left a
    rw [e, once p, a]; rfl
  · have e : m p = p := ite_eq_right a
    rw [e, show A p = false by simpa using a, Bool.false_or]

/-- The packets of `q` that begin below `x`. -/
def below (q : BbrSpec.Packet → Bool) (x : ℕ) (p : BbrSpec.Packet) : Bool := q p && decide (p.start < x)

theorem newly_fold (now : ℕ) : ∀ (l : List BbrSpec.Packet) (c : Conn) (rs : Sample),
    (l.foldl (sampled now) (c, rs)).2.newlyAcked = rs.newlyAcked + (l.map BbrSpec.Packet.size).sum := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p l ih =>
    intro c rs
    rw [List.foldl_cons]
    have one : (sampled now (c, rs) p).2.newlyAcked = rs.newlyAcked + p.size := by
      unfold sampled BbrSpec.Sender.updateRateSample
      dsimp only
      split <;> rfl
    rw [ih, one, List.map_cons, List.sum_cons]; omega

theorem sizes_le {m : ℕ} : ∀ (l : List BbrSpec.Packet), (∀ p ∈ l, p.size ≤ m) → (l.map BbrSpec.Packet.size).sum ≤ l.length * m := by
  intro l
  induction l with
  | nil => intros; exact Nat.zero_le _
  | cons p l ih =>
    intro h
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := h p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- The octets that arrive are at most those in the window. -/
theorem after_newly {s : Sender} {m : ℕ} (sizes : ∀ p ∈ s.packets, p.size ≤ m) (q : BbrSpec.Packet → Bool) (now : ℕ) :
    (after s q now).2.newlyAcked ≤ s.packets.length * m := by
  show ((s.packets.filter q).foldl (sampled now) (s.conn, {})).2.newlyAcked ≤ _
  rw [newly_fold]
  refine Nat.le_trans (Nat.add_le_add_left (sizes_le _ fun p hp => sizes p (List.mem_filter.mp hp).1) _) ?_
  rw [show ({} : Sample).newlyAcked = 0 from rfl, Nat.zero_add]
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

/-! ## The state in the middle of an ACK -/

/-- What does not change during the deliveries of an ACK. -/
structure Scene (s : Sender) (q : BbrSpec.Packet → Bool) (f : bbr.Flow) (first last n now : ℕ) : Prop where
  sorted : s.packets.Pairwise fun p q => p.start < q.start
  sizes : ∀ p ∈ s.packets, p.size ≤ f.smss.val
  count : last - first = s.packets.length
  least : 1 ≤ f.smss.val
  budget : n + 2 * (s.packets.length * f.smss.val) ≤ topBudget

/-- **All packets of `q` that begin below `x` have arrived.** -/
structure Upto (s : Sender) (q : BbrSpec.Packet → Bool) (f : bbr.Flow) (first last n now x : ℕ) (row : Row) (sample : bbr.Sample) : Prop where
  whole : Whole row.state f row.packets first last (after s (below q x) now).1
  fresh : Fresh sample (after s (below q x) now).2
  room : Room (n + (after s (below q x) now).2.newlyAcked) (after s (below q x) now).2.newlyAcked (after s (below q x) now).2.newlyAcked
    (after s (below q x) now).1

variable {s : Sender} {q : BbrSpec.Packet → Bool} {f : bbr.Flow} {first last n x : ℕ} {row : Row} {sample : bbr.Sample} {now : U64}

theorem ceil_run (y m : U64) (pos : 1 ≤ m.val) : ∃ z, core.num.U64.div_ceil y m = ok z ∧ z.val = divUp y.val m.val := by
  obtain ⟨z, run, value⟩ := success (core.num.U64.div_ceil.spec y m (by omega))
  exact ⟨z, run, value⟩

/-- **One call of `deliver`.** -/
theorem deliver_range (sc : Scene s q f first last n now.val) (u : Upto s q f first last n now.val x row sample) (start stop : U64)
    (h1 : x ≤ start.val) (low : first ≤ divUp start.val f.smss.val) (high : divUp stop.val f.smss.val ≤ last)
    (skip : ∀ p ∈ s.packets, x ≤ p.start → p.start < start.val → q p = false)
    (take : ∀ p ∈ s.packets, start.val ≤ p.start → p.start < stop.val → q p = !p.isDelivered) (h2 : start.val ≤ stop.val) :
    ∃ row' sample', sack.bbr.deliver row f sample start stop now = ok (row', sample') ∧
      Upto s q f first last n now.val stop.val row' sample' ∧ row' = { row with state := row'.state, packets := row'.packets } := by
  obtain ⟨from', r1, v1⟩ := ceil_run start f.smss sc.least
  obtain ⟨to', r2, v2⟩ := ceil_run stop f.smss sc.least
  have newly := after_newly sc.sizes (below q x) now.val
  have budget := sc.budget
  let B : BbrSpec.Packet → Bool := fun p => !p.isDelivered && decide (start.val ≤ p.start ∧ p.start < stop.val)
  obtain ⟨⟨st, ps, sample'⟩, r3, whole, fresh, v, -, value, room⟩ := success (deliver_spec u.whole u.room (by rw [sc.count]; omega) u.fresh rfl
    from' to' now (by rw [v1]; exact low) (by rw [v2]; exact high) B (by
      intro i _ _
      show (!(packetAt f row.packets i).isDelivered && decide (start.val ≤ i * f.smss.val ∧ i * f.smss.val < stop.val)) = _
      congr 1
      refine decide_eq_decide.mpr (and_congr ?_ ?_)
      · rw [v1]; exact (divUp_le sc.least).symm
      · rw [v2]; exact (lt_divUp sc.least).symm))
  dsimp only at whole fresh value room
  have step := after_step (s := s) (A := below q x) (B := B) (C := below q stop.val) (x := start.val) (now := now.val) sc.sorted
    (fun p _ a => by
      unfold below at a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      omega)
    (fun p _ b => by
      have b : (!p.isDelivered && decide (start.val ≤ p.start ∧ p.start < stop.val)) = true := b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at b
      exact b.2.1)
    (fun p => rfl)
    (fun p hp => by
      unfold below
      show _ = (_ || (!p.isDelivered && decide (start.val ≤ p.start ∧ p.start < stop.val)))
      by_cases c1 : p.start < x
      · rw [decide_eq_true (show p.start < stop.val by omega), decide_eq_true c1, decide_eq_false (show ¬ (start.val ≤ p.start ∧ p.start < stop.val) by omega)]
        simp
      by_cases c2 : p.start < start.val
      · rw [skip p hp (by omega) c2, decide_eq_false (show ¬ (start.val ≤ p.start ∧ p.start < stop.val) by omega)]
        simp
      by_cases c3 : p.start < stop.val
      · rw [take p hp (by omega) c3, decide_eq_true c3, decide_eq_false c1, decide_eq_true (show start.val ≤ p.start ∧ p.start < stop.val by omega)]
        simp
      · rw [decide_eq_false c3, decide_eq_false c1, decide_eq_false (show ¬ (start.val ≤ p.start ∧ p.start < stop.val) by omega)]
        simp)
  dsimp only at step
  have e1 := congrArg Prod.fst step
  have e2 := congrArg Prod.snd step
  dsimp only at e1 e2
  refine ⟨{ row with state := st, packets := ps }, sample', ?_, ⟨?_, ?_, ?_⟩, rfl⟩
  · unfold sack.bbr.deliver
    simp only [r1, bind_ok, r2, r3, uncurry_apply_pair]
  · rw [← e1]; exact whole
  · rw [← e2]; exact fresh
  · rw [e2] at value
    rw [← e1, value, ← Nat.add_assoc]; exact room

/-! ## The two loops -/

/-- The packets of one block. `known`: what the old scoreboard has is delivered. -/
theorem block_spec (sc : Scene s q f first last n now.val) {b : Board} (good : Good b.ranges) (sep : Separate (SackProof.Ring.view b.ranges))
    (known : ∀ p ∈ s.packets, isSacked (SackProof.Ring.view b.ranges) p.start → p.isDelivered = true)
    (quiet : ∀ p ∈ s.packets, p.isDelivered = true → q p = false) (stop : U64) (high : divUp stop.val f.smss.val ≤ last) :
    ∀ (m : ℕ) («from» : U64) (row : Row) (sample : bbr.Sample), stop.val - from.val ≤ m → Upto s q f first last n now.val from.val row sample →
      first ≤ divUp from.val f.smss.val → (∀ p ∈ s.packets, from.val ≤ p.start → p.start < stop.val → q p = !p.isDelivered) →
      ∃ (row' : Row) (sample' : bbr.Sample) (from' : U64), sack.bbr.deliver_reported_loop0_loop0 row f b sample now «from» stop = ok (row', sample', from') ∧
        from'.val = max from.val stop.val ∧ Upto s q f first last n now.val from'.val row' sample' ∧
        row' = { row with state := row'.state, packets := row'.packets } := by
  intro m
  induction m with
  | zero =>
    intro «from» row sample hm u _ _
    have c : ¬ «from» < stop := fun c => by have : from.val < stop.val := c; omega
    exact ⟨row, sample, «from», by rw [sack.bbr.deliver_reported_loop0_loop0.eq_def, ite_eq_right c], by omega, u, rfl⟩
  | succ m ih =>
    intro «from» row sample hm u low take
    rw [sack.bbr.deliver_reported_loop0_loop0.eq_def]
    by_cases c : «from» < stop
    swap
    · have c' : ¬ from.val < stop.val := c
      exact ⟨row, sample, «from», by rw [ite_eq_right c], by omega, u, rfl⟩
    have c' : from.val < stop.val := c
    obtain ⟨o, r1, hole⟩ := hole_spec good sep «from» stop c'
    have a1 := hole.low
    have a2 := hole.middle
    have a3 := hole.high
    have a4 := hole.more
    dsimp only at a1 a2 a3 a4
    obtain ⟨row1, sample1, r3, u1, frame1⟩ := deliver_range sc u (cut stop o).1 (cut stop o).2 a1
      (low.trans (divUp_mono a1)) ((divUp_mono a3).trans high)
      (fun p hp h1 h2 => quiet p hp (known p hp (hole.known _ h1 h2)))
      (fun p hp h1 h2 => take p hp (by omega) (by omega)) a2
    obtain ⟨row2, sample2, from2, r4, place, u2, frame2⟩ := ih (cut stop o).2 row1 sample1 (by omega) u1
      (low.trans (divUp_mono (by omega))) (fun p hp h1 h2 => take p hp (by omega) h2)
    refine ⟨row2, sample2, from2, ?_, by omega, u2, by rw [frame2, frame1]⟩
    rw [ite_eq_left c, r1, bind_ok]
    have rest : Std.bind (sack.bbr.deliver row f sample (cut stop o).1 (cut stop o).2 now)
        (fun r => sack.bbr.deliver_reported_loop0_loop0 r.1 f b r.2 now (cut stop o).2 stop) = ok (row2, sample2, from2) := by
      rw [r3, bind_ok]; exact r4
    clear hole r1 r3 r4 a1 a2 a3 a4 u1 u2
    cases o with
    | none => simp only [bind_ok]; exact rest
    | some h => simp only [lift, bind_ok]; exact rest

theorem next_place (i : Usize) (few : i.val < 4) : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, run, value⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; scalar_tac))
  exact ⟨j, run, value⟩

/-- **All packets that the blocks report**, from SND.UNA on. -/
theorem blocks_spec (sc : Scene s q f first last n now.val) {b : Board} (good : Good b.ranges) (sep : Separate (SackProof.Ring.view b.ranges))
    (known : ∀ p ∈ s.packets, isSacked (SackProof.Ring.view b.ranges) p.start → p.isDelivered = true) {bs : List SackSpec.Range}
    {blocks : sack.SackBlocks} {una nxt : ℕ} (sorted : Sorted una nxt bs blocks) (low : first ≤ divUp una f.smss.val) (high : divUp nxt f.smss.val ≤ last)
    (means : ∀ p ∈ s.packets, q p = (!p.isDelivered && decide (p.start < una ∨ isSacked (blocksOf blocks) p.start))) :
    ∀ (m : ℕ) (i : Usize) («from» : U64) (row : Row) (sample : bbr.Sample), 4 - i.val = m →
      Upto s q f first last n now.val (max from.val una) row sample →
      (∀ y ∈ (held blocks).take i.val, y.end.val ≤ max from.val una) →
      ∃ (row' : Row) (sample' : bbr.Sample) (x : ℕ), sack.bbr.deliver_reported_loop0 row f b blocks sample now «from» i = ok (row', sample') ∧
        una ≤ x ∧ (∀ y ∈ held blocks, y.end.val ≤ x) ∧ Upto s q f first last n now.val x row' sample' ∧
        row' = { row with state := row'.state, packets := row'.packets } := by
  have len := four blocks.ranges
  have max' : sack.MAX_BLOCKS.val = 4 := by simp only [sack.MAX_BLOCKS]; rfl
  have quiet : ∀ p ∈ s.packets, p.isDelivered = true → q p = false := fun p hp d => by rw [means p hp, d]; rfl
  have size : (held blocks).length = blocks.count.val := by unfold held; rw [List.length_take]; have := sorted.few; omega
  have few := sorted.few
  have done : ∀ (i : Usize) («from» : U64) (row : Row) (sample : bbr.Sample), blocks.count.val ≤ i.val →
      Upto s q f first last n now.val (max from.val una) row sample → (∀ y ∈ (held blocks).take i.val, y.end.val ≤ max from.val una) →
      ∃ x, una ≤ x ∧ (∀ y ∈ held blocks, y.end.val ≤ x) ∧ Upto s q f first last n now.val x row sample := by
    intro i «from» row sample all u passed
    rw [List.take_of_length_le (by omega)] at passed
    exact ⟨_, le_max_right _ _, passed, u⟩
  intro m
  induction m with
  | zero =>
    intro i «from» row sample hm u passed
    obtain ⟨x, h1, h2, h3⟩ := done i «from» row sample (by omega) u passed
    refine ⟨row, sample, x, ?_, h1, h2, h3, rfl⟩
    rw [sack.bbr.deliver_reported_loop0.eq_def]
    have c : ¬ i < blocks.count := fun c => by have : i.val < blocks.count.val := c; omega
    rw [ite_eq_right c]
  | succ m ih =>
    intro i «from» row sample hm u passed
    rw [sack.bbr.deliver_reported_loop0.eq_def]
    by_cases c1 : i < blocks.count
    swap
    · obtain ⟨x, h1, h2, h3⟩ := done i «from» row sample (Nat.le_of_not_lt c1) u passed
      exact ⟨row, sample, x, by rw [ite_eq_right c1], h1, h2, h3, rfl⟩
    have c1' : i.val < blocks.count.val := c1
    have c2 : i < sack.MAX_BLOCKS := by show i.val < sack.MAX_BLOCKS.val; omega
    have step := next_place i (by omega)
    obtain ⟨y, r1, v1⟩ := success (Array.index_usize_spec blocks.ranges i (by show i.val < blocks.ranges.val.length; omega))
    have at' : (held blocks)[i.val]? = some y := by
      unfold held
      rw [List.getElem?_take_of_lt c1', List.getElem?_eq_getElem (by omega), v1]
    have mem : y ∈ held blocks := List.mem_of_getElem? at'
    have split' : held blocks = (held blocks).take i.val ++ y :: (held blocks).drop (i.val + 1) := by
      have lt : i.val < (held blocks).length := by omega
      have : (held blocks)[i.val] = y := by rw [List.getElem?_eq_getElem lt] at at'; exact Option.some.inj at'
      rw [← this, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
    obtain ⟨in1, in2, in3⟩ := sorted.inside y mem
    have from1 : (core.cmp.impls.OrdU64.max «from» y.start).val = max from.val y.start.val := max_word _ _
    have later : ∀ z ∈ (held blocks).drop (i.val + 1), y.start.val ≤ z.start.val := by
      have := sorted.order
      rw [split'] at this
      exact (List.pairwise_cons.mp (List.pairwise_append.mp this).2.1).1
    -- between the last block and this one nothing arrives
    have u' : Upto s q f first last n now.val (max from.val y.start.val) row sample := by
      have same' : ∀ p ∈ s.packets, below q (max from.val una) p = below q (max from.val y.start.val) p := by
        intro p hp
        unfold below
        by_cases c : p.start < max from.val una
        · rw [decide_eq_true c, decide_eq_true (show p.start < max from.val y.start.val by omega)]
        by_cases d : p.start < max from.val y.start.val
        · have no : q p = false := by
            rw [means p hp]
            have : ¬ (p.start < una ∨ isSacked (blocksOf blocks) p.start) := by
              rintro (h | h)
              · omega
              · rw [blocksOf_held] at h
                obtain ⟨_, hw, h⟩ := h
                obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
                have h : z.start.val ≤ p.start ∧ p.start < z.end.val := h
                rw [split'] at hz
                rcases List.mem_append.mp hz with hz | hz
                · have := passed z hz; omega
                rcases List.mem_cons.mp hz with rfl | hz
                · omega
                · have := later z hz; omega
            rw [decide_eq_false this, Bool.and_false]
          rw [no]; rfl
        · rw [decide_eq_false c, decide_eq_false d]
      have e := after_congr now.val same'
      obtain ⟨h1, h2, h3⟩ := u
      rw [e] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨row1, sample1, from2, r2, place, u1, frame1⟩ := block_spec sc good sep known quiet y.end ((divUp_mono in3).trans high) _
      (core.cmp.impls.OrdU64.max «from» y.start) row sample le_rfl (by rw [from1]; exact u') (low.trans (divUp_mono (by rw [from1]; omega)))
      (fun p hp h1 h2 => by
        rw [from1] at h1
        have : isSacked (blocksOf blocks) p.start := by
          rw [blocksOf_held]
          exact ⟨_, List.mem_map.mpr ⟨y, mem, rfl⟩, show y.start.val ≤ p.start by omega, h2⟩
        rw [means p hp, decide_eq_true (Or.inr this), Bool.and_true])
    rw [from1] at place
    obtain ⟨j, r3, v3⟩ := step
    have top : max from2.val una = from2.val := by omega
    obtain ⟨row2, sample2, x, r4, h1, h2, h3, frame2⟩ := ih j from2 row1 sample1 (by omega) (by rw [top]; exact u1) (by
      intro z hz
      rw [v3, List.take_add_one, at'] at hz
      rcases List.mem_append.mp hz with hz | hz
      · have := passed z hz; omega
      · have hz : z = y := List.mem_singleton.mp hz
        rw [hz]; omega)
    refine ⟨row2, sample2, x, ?_, h1, h2, h3, by rw [frame2, frame1]⟩
    rw [ite_eq_left c1, ite_eq_left c2, r1, bind_ok]
    simp only [lift, bind_ok, r2, uncurry_apply_pair, uncurry, r3]
    exact r4

/-- **The packets of an ACK arrive**: first those that it acknowledges, then those that it reports. `q` names them. -/
theorem reported_spec (sc : Scene s q f first last n now.val) {b : Board} (good : Good b.ranges) (sep : Separate (SackProof.Ring.view b.ranges))
    (known : ∀ p ∈ s.packets, isSacked (SackProof.Ring.view b.ranges) p.start → p.isDelivered = true) {bs : List SackSpec.Range}
    {blocks : sack.SackBlocks} {old una nxt : U64} (sorted : Sorted una.val nxt.val bs blocks) (le : old.val ≤ una.val) (le' : una.val ≤ nxt.val)
    (low : first = divUp old.val f.smss.val) (high : last = divUp nxt.val f.smss.val) (above : ∀ p ∈ s.packets, old.val ≤ p.start)
    (means : ∀ p ∈ s.packets, q p = (!p.isDelivered && decide (p.start < una.val ∨ isSacked (blocksOf blocks) p.start)))
    (w : Whole row.state f row.packets first last s) (h : Room n 0 0 s) (empty : Fresh sample {}) :
    ∃ row1 sample1 row' sample', sack.bbr.deliver row f sample old una now = ok (row1, sample1) ∧
      sack.bbr.deliver_reported row1 f b blocks sample1 now = ok (row', sample') ∧
      Whole row'.state f row'.packets first last (after s q now.val).1 ∧ Fresh sample' (after s q now.val).2 ∧
      Room (n + (after s q now.val).2.newlyAcked) (after s q now.val).2.newlyAcked (after s q now.val).2.newlyAcked (after s q now.val).1 ∧
      row' = { row with state := row'.state, packets := row'.packets } := by
  have start : Upto s q f first last n now.val old.val row sample := by
    have none' : after s (below q old.val) now.val = (s, {}) := after_none _ fun p hp => by
      unfold below
      rw [decide_eq_false (show ¬ p.start < old.val from Nat.not_lt.mpr (above p hp)), Bool.and_false]
    exact ⟨by rw [none']; exact w, by rw [none']; exact empty, by rw [none']; exact h⟩
  obtain ⟨row1, sample1, r1, u1, frame1⟩ := deliver_range sc start old una le_rfl (by rw [low]) (by rw [high]; exact divUp_mono le')
    (fun p _ h1 h2 => by omega) (fun p hp _ h2 => by rw [means p hp, decide_eq_true (Or.inl h2), Bool.and_true]) le
  have zero : (0#u64 : U64).val = 0 := rfl
  have at0 : max (0#u64 : U64).val una.val = una.val := by rw [zero]; omega
  obtain ⟨row2, sample2, x, r2, h1, h2, u2, frame2⟩ := blocks_spec sc good sep known sorted (by rw [low]; exact divUp_mono le) (by rw [high]) means _ 0#usize 0#u64
    row1 sample1 rfl (by rw [at0]; exact u1) (by intro y hy; cases hy)
  have e : after s (below q x) now.val = after s q now.val := after_congr _ fun p hp => by
    unfold below
    by_cases c : p.start < x
    · rw [decide_eq_true c, Bool.and_true]
    · have no : q p = false := by
        rw [means p hp]
        have : ¬ (p.start < una.val ∨ isSacked (blocksOf blocks) p.start) := by
          rintro (h | h)
          · omega
          · rw [blocksOf_held] at h
            obtain ⟨_, hw, h⟩ := h
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
            have := h2 z hz
            have h : z.start.val ≤ p.start ∧ p.start < z.end.val := h
            omega
        rw [decide_eq_false this, Bool.and_false]
      rw [no]; rfl
  obtain ⟨p1, p2, p3⟩ := u2
  rw [e] at p1 p2 p3
  exact ⟨row1, sample1, row2, sample2, r1, r2, p1, p2, p3, by rw [frame2, frame1]⟩

end BbrProof
