import Proof.Sack.Score

/-!
# The receiver in Rust

* `receiver_new_spec`: a new receiver.
* `receive_spec`: `SackReceiver::receive` is `Receiver.receive`. `recent` is `held`, and `sorted` has the same blocks in
  ascending order.
* `blocks_spec`, `option_bytes_spec`: the blocks and the bytes of the option.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec

/-- The receiver of the specification that the two rings hold. No segment ends beyond `total`. -/
structure Holds (r : sack.SackReceiver) (frontier total : ℕ) (s : Receiver) : Prop where
  sorted : Ring.Good r.sorted
  recent : Ring.Good r.recent
  view : Ring.view r.recent = s.held
  perm : (Ring.view r.sorted).Perm s.held
  within : Within 0 total (Ring.view r.sorted)
  edge : frontier = s.frontier
  room : total + 5 ≤ Usize.max

/-- A new receiver is `Receiver.initial`. -/
theorem receiver_new_spec (total : ℕ) (room : total + 5 ≤ Usize.max) :
    ∃ r, sack.SackReceiver.new = ok r ∧ Holds r 0 total .initial := by
  obtain ⟨q, hq, good, empty⟩ : ∃ q, sack.ring.RangeRing.new = ok q ∧ Ring.Good q ∧ Ring.view q = [] :=
    ⟨_, rfl, ⟨.inr ⟨rfl, rfl⟩, le_rfl⟩, rfl⟩
  refine ⟨⟨q, q⟩, by simp only [sack.SackReceiver.new, hq, bind_ok], good, good, empty, ?_, ?_, rfl, room⟩
  · rw [empty]; exact .refl _
  · rw [empty]; exact .nil _ _

/-! ## Taking blocks out of `recent` -/

/-- Each block begins at another octet. -/
def Distinct (rs : List Range) : Prop := rs.Pairwise fun r q => r.1 ≠ q.1

theorem Distinct.nodup {rs : List Range} (d : Distinct rs) : rs.Nodup := d.imp fun h e => h (by rw [e])

theorem Distinct.at {rs : List Range} (d : Distinct rs) {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length) (e : rs[i].1 = rs[j].1) : i = j := by
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact absurd e (List.pairwise_iff_getElem.mp d i j hi hj l)
  · exact l
  · exact absurd e.symm (List.pairwise_iff_getElem.mp d j i hj hi l)

theorem position_loop_spec {r : sack.ring.RangeRing} (g : Ring.Good r) (d : Distinct (Ring.view r)) (start : U64) {k : ℕ}
    (hk : k < (Ring.view r).length) (e : (Ring.view r)[k].1 = start.val) :
    ∀ (n : ℕ) (front back : Usize), back.val - front.val ≤ n → front.val ≤ k → k < back.val → back.val ≤ (Ring.view r).length →
      ∃ p, sack.position_loop r start front back = ok p ∧ p.val = k := by
  intro n
  induction n with
  | zero => intro f b h1 h2 h3 _; omega
  | succ n ih =>
    intro front back h1 h2 h3 h4
    have one : (1#usize).val = 1 := rfl
    have lt : front < back := show front.val < back.val by omega
    have hit : ∀ (i : Usize) (x : sack.Range), (hi : i.val < (Ring.view r).length) → pair x = (Ring.view r)[i.val] → (x.start = start ↔ i.val = k) := by
      intro i x hi hx
      have xs : x.start.val = (Ring.view r)[i.val].1 := congrArg Prod.fst hx
      constructor
      · intro h; exact d.at hi hk (by rw [← xs, h, e])
      · intro h; subst h; exact UScalar.eq_of_val_eq (by rw [xs, e])
    obtain ⟨x, hx, xv⟩ := Ring.get_view g front (by omega)
    rw [sack.position_loop.eq_def]
    simp only [lt, ↓reduceIte, hx, bind_ok]
    by_cases c : x.start = start
    · exact ⟨front, by simp only [c, ↓reduceIte], (hit front x _ xv).mp c⟩
    have c' : front.val ≠ k := fun h => c ((hit front x _ xv).mpr h)
    obtain ⟨b, hb, bv⟩ := success (Usize.sub_spec (x := back) (y := 1#usize) (by omega))
    obtain ⟨y, hy, yv⟩ := Ring.get_view g b (by omega)
    simp only [c, ↓reduceIte, hb, hy, bind_ok]
    by_cases c2 : y.start = start
    · exact ⟨b, by simp only [c2, ↓reduceIte], (hit b y _ yv).mp c2⟩
    have c2' : b.val ≠ k := fun h => c2 ((hit b y _ yv).mpr h)
    obtain ⟨f, hf, fv⟩ := success (Usize.add_spec (x := front) (y := 1#usize) (by scalar_tac))
    obtain ⟨p, hp, pv⟩ := ih f b (by omega) (by omega) (by omega) (by omega)
    exact ⟨p, by simp only [c2, ↓reduceIte, hf, bind_ok, hp], pv⟩

/-- One block leaves, and the others keep their order. -/
theorem take_out {r : sack.ring.RangeRing} (g : Ring.Good r) (d : Distinct (Ring.view r)) {x : sack.Range} (mem : pair x ∈ Ring.view r) :
    ∃ p q, sack.position r x.start = ok p ∧ sack.ring.RangeRing.remove r p 1#usize = ok q ∧ Ring.Good q ∧
      Ring.view q = (Ring.view r).filter fun h => decide (h ≠ pair x) := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem mem
  have zero : (0#usize).val = 0 := rfl
  have one : (1#usize).val = 1 := rfl
  have len := Ring.view_length r
  obtain ⟨p, hp, pv⟩ := position_loop_spec g d x.start hk (by rw [e]; rfl) _ 0#usize r.len le_rfl (by omega) (by omega) (by omega)
  obtain ⟨q, hq, gq, qv⟩ := Ring.remove_spec g p 1#usize (by omega)
  refine ⟨p, q, by simp only [sack.position, sack.ring.RangeRing.impl.len, bind_ok, hp], hq, gq, ?_⟩
  rw [qv, pv, one, ← List.eraseIdx_eq_take_drop_succ, ← d.nodup.erase_getElem k hk, d.nodup.erase_eq_filter, e]
  apply List.filter_congr
  intro h _
  by_cases c : h = pair x <;> simp [c]

theorem join_loop_spec {r : sack.ring.RangeRing} (g : Ring.Good r) (next : Usize) {C : List Range} :
    ∀ (M A : List Range) (i : Usize) {t : sack.ring.RangeRing}, Ring.view r = A ++ M ++ C → i.val = A.length → next.val = A.length + M.length →
      Ring.Good t → Distinct (Ring.view t) → M.Nodup → (∀ m ∈ M, m ∈ Ring.view t) →
      ∃ q, sack.SackReceiver.join_loop r t next i = ok q ∧ Ring.Good q ∧ Ring.view q = (Ring.view t).filter fun h => decide (h ∉ M)
  | [], A, i, t, _, hi, hn, gt, _, _, _ => by
    have no : ¬ i < next := fun h => by have : i.val < next.val := h; simp at hn; omega
    exact ⟨t, by rw [sack.SackReceiver.join_loop.eq_def]; simp only [no, ↓reduceIte], gt, by simp⟩
  | m :: M, A, i, t, hv, hi, hn, gt, d, nd, mem => by
    have one : (1#usize).val = 1 := rfl
    simp only [List.length_cons] at hn
    have lt : i < next := show i.val < next.val by omega
    obtain ⟨x, hx, xv⟩ := Ring.get_at (A := A) (B := M ++ C) (b := m) g (by rw [hv]; simp) i hi
    obtain ⟨p, q, hp, hq, gq, qv⟩ := take_out gt d (x := x) (by rw [xv]; exact mem m List.mem_cons_self)
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have nd' := List.nodup_cons.mp nd
    obtain ⟨u, hu, gu, uv⟩ := join_loop_spec (C := C) g next M (A ++ [m]) j (t := q) (by rw [hv]; simp) (by simp; omega) (by simp; omega) gq
      (by rw [qv]; exact d.filter _) nd'.2 (fun y hy => by
        rw [qv, List.mem_filter]
        exact ⟨mem y (List.mem_cons_of_mem _ hy), by rw [xv]; simp; rintro rfl; exact nd'.1 hy⟩)
    refine ⟨u, by rw [sack.SackReceiver.join_loop.eq_def]; simp only [lt, ↓reduceIte, hx, hp, hq, hj, bind_ok, hu], gu, ?_⟩
    rw [uv, qv, List.filter_filter, xv]
    apply List.filter_congr
    intro h _
    by_cases c1 : h = m <;> by_cases c2 : h ∈ M <;> simp [c1, c2]

/-! ## A segment arrives -/

theorem gaps_zero (stop : ℕ) : ∀ (M : List Range) (a : ℕ), gaps 0 stop a M = 0
  | [], _ => by simp [gaps]
  | r :: rs, a => by simp [gaps, gaps_zero stop rs]

theorem distinct_of_separate {rs : List Range} (s : Separate rs) : Distinct rs := by
  refine s.1.imp_of_mem fun {r q} hr _ lt => ?_
  have := s.2 r hr; omega

/-- The order in which ranges are joined does not matter. -/
theorem joined_perm {rs qs : List Range} (p : rs.Perm qs) (s e : ℕ) : joined s e rs = joined s e qs := by
  unfold joined
  refine (p.filter _).foldl_eq' (fun x _ y _ z => ?_) _
  simp only [Prod.mk.injEq]
  constructor <;> omega

/-- The ranges that a segment touches are the ones in the middle. -/
theorem touched_middle {A M C : List Range} {s e : ℕ} (left : ∀ a ∈ A, a.2 < s) (near : ∀ m ∈ M, m.1 ≤ e ∧ s ≤ m.2)
    (far : ∀ c ∈ C, e < c.1) : (A ++ M ++ C).filter (touches s e) = M ∧ (A ++ M ++ C).filter (fun x => !touches s e x) = A ++ C := by
  have a : ∀ x ∈ A, touches s e x = false := fun x hx => by have := left x hx; simp [touches]; omega
  have m : ∀ x ∈ M, touches s e x = true := fun x hx => by have := near x hx; simp [touches]; omega
  have c : ∀ x ∈ C, touches s e x = false := fun x hx => by have := far x hx; simp [touches]; omega
  constructor
  · rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx => by simp [a x hx]),
      List.filter_eq_self.mpr m, List.filter_eq_nil_iff.mpr (fun x hx => by simp [c x hx])]
    simp
  · rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (fun x hx => by simp [a x hx]),
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [m x hx]), List.filter_eq_self.mpr (fun x hx => by simp [c x hx])]
    simp

theorem join_spec {r : sack.SackReceiver} {f : U64} {total : ℕ} {s : Receiver} (h : Holds r f.val total s) (start stop : U64)
    (pos : start.val < stop.val) (new : f.val < stop.val) (le : stop.val ≤ total) :
    ∃ r' f', sack.SackReceiver.join r f start stop = ok (r', f') ∧ Holds r' f'.val total (s.receive start.val stop.val) := by
  have sep := h.within.sep
  have ends := ends_of_separate sep
  obtain ⟨k, A, B, hk, hv, kv, left, right⟩ := Ring.first_ending_at_spec h.sorted start ends
  have sepB := (Separate.append (hv ▸ sep)).2.1
  obtain ⟨M, C, rfl, near, far⟩ := split_first (fun r => decide (r.1 ≤ stop.val)) B
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at near far
  have hv' : Ring.view r.sorted = A ++ M ++ C := by rw [hv, List.append_assoc]
  have sepMC := Separate.append sepB
  have farAll : ∀ c ∈ C, stop.val < c.1 := by
    intro c hc
    cases C with
    | nil => simp at hc
    | cons d C =>
      have := far d rfl
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := (List.pairwise_cons.mp sepMC.2.1.1).1 c hc
        have := sepMC.2.1.2 d List.mem_cons_self
        omega
  have nearAll : ∀ m ∈ M, m.1 ≤ stop.val ∧ start.val ≤ m.2 := fun m hm => ⟨near m hm, right m (List.mem_append_left _ hm)⟩
  -- the blocks that the segment touches are `M`
  have which : ∀ x ∈ Ring.view r.sorted, (touches start.val stop.val x = true ↔ x ∈ M) := by
    intro x hx
    simp only [touches, decide_eq_true_eq]
    constructor
    · intro t
      rw [hv'] at hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · have := left x hx; omega
      · exact hx
      · have := farAll x hx; omega
    · exact fun hm => nearAll x hm
  obtain ⟨t, ht, tn, tj, -⟩ := Ring.absorb_spec h.sorted k start stop 0#u64 hv' kv near (fun c hc => by have := far c hc; omega)
    (by rw [show (0#u64).val = 0 from rfl, gaps_zero]; exact Nat.zero_le _)
  have ms := mark_split (s := start.val) (e := stop.val) (hv' ▸ sep) pos left nearAll farAll
  obtain ⟨mid, out⟩ := touched_middle left nearAll farAll
  have all : joined start.val stop.val (Ring.view r.sorted) = M.foldl Ring.join (start.val, stop.val) := by
    unfold joined; rw [hv', mid]; rfl
  have tj' : pair t.joined = joined start.val stop.val s.held := by rw [tj, ← all, joined_perm h.perm]
  -- `recent` without them
  have dist : Distinct (Ring.view r.recent) := by
    rw [h.view]
    exact (h.perm.pairwise_iff (R := fun a b : Range => a.1 ≠ b.1) (fun x => x.symm)).mp (distinct_of_separate sep)
  obtain ⟨u, hu, gu, uv⟩ := join_loop_spec h.sorted t.next M A k hv' kv tn h.recent dist (distinct_of_separate sepMC.1).nodup (fun m hm => by
    rw [h.view, ← h.perm.mem_iff, hv']; simp [hm])
  have others : Ring.view u = s.held.filter fun x => !touches start.val stop.val x := by
    rw [uv, h.view]
    apply List.filter_congr
    intro x hx
    have := which x (h.perm.mem_iff.mpr hx)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← this]; simp
  have rest : (A ++ C).Perm (Ring.view u) := by
    rw [others, ← out, ← hv']; exact h.perm.filter _
  have edge := h.edge
  have go : ¬ (stop.val ≤ start.val ∨ stop.val ≤ s.frontier) := by omega
  have len : (Ring.view r.sorted).length = A.length + M.length + C.length := by rw [hv']; simp; omega
  have few := h.within.length (Nat.zero_le _)
  have room := h.room
  have rl := Ring.view_length r.sorted
  unfold Receiver.receive
  rw [ite_eq_right go]
  simp only
  by_cases c : start ≤ f
  · have c' : start.val ≤ s.frontier := edge ▸ (show start.val ≤ f.val from c)
    obtain ⟨i, hi, iv⟩ := success (Usize.sub_spec (x := t.next) (y := k) (by omega))
    obtain ⟨q, hq, gq, qv⟩ := Ring.remove_spec h.sorted k i (by omega)
    have qv : Ring.view q = A ++ C := by
      rw [qv, hv', kv, show A.length + i.val = (A ++ M).length by simp; omega, List.drop_left, List.append_assoc, List.take_left]
    refine ⟨⟨q, u⟩, t.joined.end, by simp only [sack.SackReceiver.join, hk, ht, hu, hi, hq, bind_ok, c, ↓reduceIte], ?_⟩
    rw [ite_eq_left c']
    refine ⟨gq, gu, others, by rw [qv, ← others]; exact rest, ?_, congrArg Prod.snd tj', room⟩
    rw [qv]
    have sub : (A ++ C).Sublist (Ring.view r.sorted) := by rw [hv', List.append_assoc]; exact List.Sublist.append_left (List.sublist_append_right _ _) _
    exact ⟨⟨sep.1.sublist sub, fun x hx => sep.2 x (sub.subset hx)⟩, fun _ _ => Nat.zero_le _, fun x hx => h.within.high x (sub.subset hx)⟩
  · have c' : ¬ start.val ≤ s.frontier := edge ▸ (show ¬ start.val ≤ f.val from c)
    obtain ⟨q, hq, gq, qv⟩ := Ring.replace_spec h.sorted k t.next t.joined hv' kv tn (by omega)
    have ul : (Ring.view u).length ≤ (Ring.view r.sorted).length := by
      rw [← rest.length_eq, len]; simp
    obtain ⟨v, hv2, gv, vv⟩ := Ring.insert_spec gu 0#usize t.joined (Nat.zero_le _) (by rw [← Ring.view_length]; omega)
    refine ⟨⟨q, v⟩, f, by simp only [sack.SackReceiver.join, hk, ht, hu, hq, hv2, bind_ok, c, ↓reduceIte], ?_⟩
    rw [ite_eq_right c']
    have vv : Ring.view v = pair t.joined :: Ring.view u := by rw [vv]; simp
    refine ⟨gq, gv, by rw [vv, tj', others], ?_, ?_, edge, room⟩
    · rw [qv, ← tj', ← others]
      exact List.perm_middle.trans (rest.cons _)
    · have : Ring.view q = mark (Ring.view r.sorted) (start.val, stop.val) := by
        rw [qv, hv', ms, tj]; rfl
      rw [this]
      exact mark_within h.within (Nat.zero_le _) pos le

/-- **`SackReceiver::receive` is `Receiver.receive`.** -/
theorem receive_spec {r : sack.SackReceiver} {f : U64} {total : ℕ} {s : Receiver} (h : Holds r f.val total s) (start stop : U64)
    (le : stop.val ≤ total) :
    ∃ r' f', sack.SackReceiver.receive r f start stop = ok (r', f') ∧ Holds r' f'.val total (s.receive start.val stop.val) := by
  have edge := h.edge
  by_cases c1 : stop ≤ start
  · have c1' : stop.val ≤ start.val := c1
    exact ⟨r, f, by simp only [sack.SackReceiver.receive, c1, ↓reduceIte], by unfold Receiver.receive; rw [ite_eq_left (.inl c1')]; exact h⟩
  by_cases c2 : stop ≤ f
  · have c2' : stop.val ≤ s.frontier := edge ▸ (show stop.val ≤ f.val from c2)
    exact ⟨r, f, by simp only [sack.SackReceiver.receive, c1, c2, ↓reduceIte], by unfold Receiver.receive; rw [ite_eq_left (.inr c2')]; exact h⟩
  have c1' : ¬ stop.val ≤ start.val := c1
  have c2' : ¬ stop.val ≤ f.val := c2
  obtain ⟨r', f', run, h'⟩ := join_spec h start stop (by omega) (by omega) le
  by_cases c3 : r.sorted.len = 0#usize ∧ start ≤ f
  · obtain ⟨c3, c4⟩ := c3
    have c4' : start.val ≤ s.frontier := edge ▸ (show start.val ≤ f.val from c4)
    have none' : Ring.view r.sorted = [] := List.length_eq_zero_iff.mp (by rw [Ring.view_length, c3]; rfl)
    have held : s.held = [] := by have := h.perm; rw [none'] at this; exact this.nil_eq.symm
    refine ⟨r, stop, by simp only [sack.SackReceiver.receive, c1, c2, ↓reduceIte, sack.ring.RangeRing.is_empty, bind_ok, c3, decide_true, c4], ?_⟩
    have e : s.receive start.val stop.val = ⟨stop.val, []⟩ := by
      unfold Receiver.receive
      rw [ite_eq_right (by omega), held]
      simp [joined, c4']
    rw [e]
    exact ⟨h.sorted, h.recent, by rw [h.view, held], by rw [none'], h.within, rfl, h.room⟩
  · refine ⟨r', f', ?_, h'⟩
    simp only [sack.SackReceiver.receive, c1, c2, ↓reduceIte, sack.ring.RangeRing.is_empty, bind_ok]
    by_cases c4 : r.sorted.len = 0#usize
    · have c5 : ¬ start ≤ f := fun x => c3 ⟨c4, x⟩
      simp only [c4, decide_true, ↓reduceIte, c5, run]
    · simp only [c4, decide_false, Bool.false_eq_true, ↓reduceIte, run]

/-! ## The option -/

theorem option_bytes_spec (n : U64) (le : n.val ≤ maxBlocks) : ∃ w, sack.option_bytes n = ok w ∧ w.val = optionBytes n.val := by
  have four : maxBlocks = 4 := rfl
  have e : (8#u64).val = 8 := rfl
  have f : (4#u64).val = 4 := rfl
  by_cases c : n = 0#u64
  · exact ⟨0#u64, by simp only [sack.option_bytes, c, ↓reduceIte], by rw [c]; rfl⟩
  · have c' : n.val ≠ 0 := fun h => c (UScalar.eq_of_val_eq (by rw [h]; rfl))
    obtain ⟨i, hi, iv⟩ := success (U64.mul_spec (x := 8#u64) (y := n) (by scalar_tac))
    obtain ⟨w, hw, wv⟩ := success (U64.add_spec (x := i) (y := 4#u64) (by scalar_tac))
    refine ⟨w, by simp only [sack.option_bytes, c, ↓reduceIte, hi, bind_ok, hw], ?_⟩
    simp only [optionBytes, c', ↓reduceIte]
    scalar_tac

theorem blocks_loop_spec {r : sack.SackReceiver} (g : Ring.Good r.recent) : ∀ (n : ℕ) (b : sack.SackBlocks), 4 - b.count.val ≤ n → b.count.val ≤ 4 →
    blocksOf b = (Ring.view r.recent).take b.count.val → b.count.val ≤ (Ring.view r.recent).length →
    ∃ c a, sack.SackReceiver.blocks_loop r b = ok (c, a) ∧ c.val = min 4 (Ring.view r.recent).length ∧
      blocksOf ⟨c, a⟩ = (Ring.view r.recent).take 4 := by
  have four : sack.MAX_BLOCKS.val = 4 := by simp only [sack.MAX_BLOCKS]; rfl
  have one : (1#usize).val = 1 := rfl
  have len := Ring.view_length r.recent
  have done : ∀ (b : sack.SackBlocks), blocksOf b = (Ring.view r.recent).take b.count.val → b.count.val = min 4 (Ring.view r.recent).length →
      blocksOf ⟨b.count, b.ranges⟩ = (Ring.view r.recent).take 4 := by
    intro b h e
    refine h.trans ?_
    rw [e, List.take_eq_take_iff]; omega
  intro n
  induction n with
  | zero =>
    intro b h1 h2 h3 h4
    have no : ¬ b.count < sack.MAX_BLOCKS := fun h => by have : b.count.val < sack.MAX_BLOCKS.val := h; omega
    exact ⟨_, _, by rw [sack.SackReceiver.blocks_loop.eq_def]; simp only [no, ↓reduceIte], by omega, done b h3 (by omega)⟩
  | succ n ih =>
    intro b h1 h2 h3 h4
    rw [sack.SackReceiver.blocks_loop.eq_def]
    by_cases c : b.count < sack.MAX_BLOCKS
    swap
    · have c' : ¬ b.count.val < sack.MAX_BLOCKS.val := c
      exact ⟨_, _, by simp only [c, ↓reduceIte], by omega, done b h3 (by omega)⟩
    have c' : b.count.val < sack.MAX_BLOCKS.val := c
    by_cases d : b.count < r.recent.len
    swap
    · have d' : ¬ b.count.val < r.recent.len.val := d
      exact ⟨_, _, by simp only [c, ↓reduceIte, sack.ring.RangeRing.impl.len, bind_ok, d], by omega, done b h3 (by omega)⟩
    have d' : b.count.val < r.recent.len.val := d
    obtain ⟨x, hx, xv⟩ := Ring.get_view g b.count (by omega)
    obtain ⟨a, ha, av⟩ := success (Array.update_spec b.ranges b.count x (by have := b.ranges.property; scalar_tac))
    obtain ⟨i, hi, iv⟩ := success (Usize.add_spec (x := b.count) (y := 1#usize) (by scalar_tac))
    have al : b.ranges.val.length = 4 := by have := b.ranges.property; simp
    have next : blocksOf ⟨i, a⟩ = (Ring.view r.recent).take i.val := by
      rw [iv, one, List.take_succ_eq_append_getElem (by omega), ← h3, ← xv]
      show (a.val.take i.val).map pair = _
      rw [av, iv, one, blocksOf]
      simp only [Array.set_val_eq]
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.take_set_of_le]
    obtain ⟨c2, a2, run, e1, e2⟩ := ih ⟨i, a⟩ (by simp only; omega) (by simp only; omega) next (by simp only; omega)
    exact ⟨c2, a2, by simp only [c, ↓reduceIte, sack.ring.RangeRing.impl.len, bind_ok, d, hx, ha, hi, run], e1, e2⟩

/-- **The blocks of the option.** -/
theorem blocks_spec {r : sack.SackReceiver} {f total : ℕ} {s : Receiver} (h : Holds r f total s) :
    ∃ b, sack.SackReceiver.blocks r = ok b ∧ blocksOf b = s.blocks ∧ b.count.val = s.blocks.length := by
  obtain ⟨d, hd, d0⟩ : ∃ d, sack.SackBlocks.Insts.CoreDefaultDefault.default = ok d ∧ d.count = 0#usize :=
    by
    refine ⟨⟨0#usize, Array.repeat 4#usize ⟨0#u64, 0#u64⟩⟩, ?_, rfl⟩
    simp only [sack.SackBlocks.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
      sack.Range.Insts.CoreDefaultDefault.default, bind_tc_ok]
    rw [bind_ok]
    rfl
  have zero : d.count.val = 0 := by rw [d0]; rfl
  obtain ⟨c, a, run, e1, e2⟩ := blocks_loop_spec h.recent 4 d (by omega) (by omega) (by simp [blocksOf, zero]) (by omega)
  have four : maxBlocks = 4 := rfl
  refine ⟨⟨c, a⟩, by simp only [sack.SackReceiver.blocks, hd, run, bind_ok]; rfl, by rw [e2, h.view]; rfl, ?_⟩
  show c.val = (s.held.take maxBlocks).length
  rw [e1, h.view, List.length_take, four]

end SackProof
