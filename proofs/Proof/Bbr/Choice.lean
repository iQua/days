import Proof.Bbr.Edges
import Proof.Sack.Keep
import Proof.Bbr.Spec

/-!
# Which packet leaves next

SACK chooses a segment (`pick`), and BBR sends the whole packet that ends where the segment ends. As everything that the sender
remembers lies on the boundaries of packets, the packet has a number `i`: a new one is the first beyond SND.NXT, and one that is sent again lies below.
-/

namespace BbrProof

open SackSpec (Segment Range holes isSacked isLost)
open SackSpec.Sender (Step)
open BbrSpec (Sender divUp)

/-- The choice of SACK in each mode. -/
def pick (t : SackSpec.Sender) : Option (SackSpec.Sender × Segment) :=
  match t.mode with
  | .recovery => t.nextSeg
  | .afterTimeout => t.nextHole
  | .ordinary => t.sendNew

/-- The packet that ends with a segment. -/
def wholeOf (m : ℕ) (g : Segment) : Segment :=
  ⟨(g.start + g.size - 1) / m * m, g.start + g.size - (g.start + g.size - 1) / m * m, g.again⟩

theorem next_eq (s : Sender) : s.next = (pick s.tcp).map fun x => (x.1, wholeOf s.smss x.2) := by
  unfold BbrSpec.Sender.next pick wholeOf
  rfl

/-- Everything lies on boundaries. -/
structure Aligned (t : SackSpec.Sender) : Prop where
  una : Edge t.smss t.total t.una
  nxt : Edge t.smss t.total t.nxt
  high : Edge t.smss t.total t.highRxt
  point : Edge t.smss t.total t.control.recover
  ranges : ∀ r ∈ t.sacked, Edge t.smss t.total r.1 ∧ Edge t.smss t.total r.2

/-- What is known of the packet `i`, whose choice makes `t'` of `t`. -/
structure Picked (t t' : SackSpec.Sender) (g : Segment) (i : ℕ) : Prop where
  step : Step t t' g
  whole : wholeOf t.smss g = ⟨i * t.smss, min t.smss (t.total - i * t.smss), decide (i < divUp t.nxt t.smss)⟩
  low : t.una ≤ i * t.smss
  high : i ≤ divUp t.nxt t.smss
  inside : i * t.smss < t.total
  last : divUp t'.nxt t.smss = max (divUp t.nxt t.smss) (i + 1)
  free : ¬ isSacked t.sacked (i * t.smss)
  edges : Edge t.smss t.total t'.nxt ∧ Edge t.smss t.total t'.highRxt
  same : ∃ a b c, t' = { t with nxt := a, highRxt := b, rescue := c }

variable {t t' : SackSpec.Sender} {g : Segment}

theorem holes_edges {P : ℕ → Prop} {nxt : ℕ} (last : P nxt) : ∀ {rs : List Range} {a : ℕ}, P a → (∀ r ∈ rs, P r.1 ∧ P r.2) →
    ∀ h ∈ holes nxt a rs, P h.1 ∧ P h.2
  | [], a, first, _, h, hh => by
    unfold holes at hh
    split_ifs at hh
    · rw [List.mem_singleton.mp hh]; exact ⟨first, last⟩
    · simp at hh
  | r :: rs, a, first, inner, h, hh => by
    have here := inner r List.mem_cons_self
    have rest := fun h hh => holes_edges last here.2 (fun q hq => inner q (List.mem_cons_of_mem _ hq)) h hh
    unfold holes at hh
    split_ifs at hh
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨first, here.1⟩
      · exact rest h hh
    · exact rest h hh

theorem unsacked_edges (al : Aligned t) {start : ℕ} {r : Range} (from' : Edge t.smss t.total start) (e : t.unsacked start = some r) :
    Edge t.smss t.total r.1 ∧ Edge t.smss t.total r.2 := by
  unfold SackSpec.Sender.unsacked at e
  obtain ⟨h, found, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨e1, e2⟩ := holes_edges al.nxt al.una al.ranges h (List.mem_of_find?_eq_some found)
  refine ⟨?_, e2⟩
  show Edge _ _ (max h.1 start)
  rcases Nat.le_total h.1 start with c | c
  · rw [Nat.max_eq_right c]; exact from'
  · rw [Nat.max_eq_left c]; exact e1

theorem wholeOf_eq {m total i : ℕ} (pos : 0 < m) (inside : i * m < total) (g : Segment) (stop : g.start + g.size = min (i * m + m) total) :
    wholeOf m g = ⟨i * m, min m (total - i * m), g.again⟩ := by
  unfold wholeOf
  rw [stop, index_of pos inside]
  congr 1
  omega

/-- **New data.** -/
theorem picked_new (sound : t.Sound) (al : Aligned t) (e : t.sendNew = some (t', g)) : ∃ i, Picked t t' g i := by
  obtain ⟨step, rfl, rfl⟩ := SackSpec.Sender.sendNew_step sound e
  have pos := sound.smss
  have more : t.nxt < t.total := by
    unfold SackSpec.Sender.sendNew at e
    split at e
    · assumption
    · cases e
  obtain ⟨i, start⟩ := al.nxt.start more
  have here : divUp t.nxt t.smss = i := by rw [start, divUp_mul pos]
  refine ⟨i, step, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, al.high⟩, _, _, _, rfl⟩
  · rw [wholeOf_eq (total := t.total) (i := i) pos (by omega) _ (by dsimp only; rw [← start]; omega), here]
    simp
  · rw [← start]; exact sound.una
  · omega
  · omega
  · show divUp (min (t.nxt + t.smss) t.total) t.smss = _
    rw [here, start, divUp_stop pos (by omega)]; omega
  · rintro ⟨r, hr, low, high⟩
    have := sound.board.high r hr
    omega
  · show Edge _ _ (min (t.nxt + t.smss) t.total)
    rw [start]; exact Edge.stop

/-- **A hole.** -/
theorem picked_hole (sound : t.Sound) (al : Aligned t) (h : Range) (low : t.una ≤ h.1) (pos' : h.1 < h.2) (high : h.2 ≤ t.nxt)
    (e1 : Edge t.smss t.total h.1) (e2 : Edge t.smss t.total h.2) (free : ¬ isSacked t.sacked h.1)
    (step : Step t (t.resend (t.upTo h)).1 (t.resend (t.upTo h)).2) :
    ∃ i, Picked t (t.resend (t.upTo h)).1 (t.resend (t.upTo h)).2 i := by
  have pos := sound.smss
  have top := sound.nxt
  obtain ⟨i, start⟩ := e1.start (by omega)
  have stop : min (h.1 + t.smss) h.2 = min (i * t.smss + t.smss) t.total := by
    rw [start]; exact e2.next (by omega) (by omega)
  have below : i < divUp t.nxt t.smss := (lt_divUp pos).mpr (by omega)
  refine ⟨i, step, ?_, by omega, by omega, by omega, ?_, by rw [← start]; exact free, ⟨al.nxt, ?_⟩, _, _, _, rfl⟩
  · rw [wholeOf_eq (total := t.total) (i := i) pos (by omega) _ (by unfold SackSpec.Sender.resend SackSpec.Sender.upTo; dsimp only; rw [stop]; omega)]
    simp [SackSpec.Sender.resend, below]
  · show divUp t.nxt t.smss = _
    omega
  · show Edge _ _ (min (h.1 + t.smss) h.2)
    rw [stop]; exact Edge.stop

theorem picked_unsacked (sound : t.Sound) (al : Aligned t) {h : Range} (e : t.unsacked t.highRxt = some h) (limit : ℕ)
    (below : h.1 < limit) (e' : Edge t.smss t.total limit) (after : t.mode = .afterTimeout → limit ≤ t.control.recover) :
    ∃ i, Picked t (t.resend (t.upTo (h.1, min h.2 limit))).1 (t.resend (t.upTo (h.1, min h.2 limit))).2 i := by
  obtain ⟨low, beyond, pos, high, free, -⟩ := SackSpec.Sender.unsacked_bounds sound e
  obtain ⟨e1, e2⟩ := unsacked_edges al al.high e
  refine picked_hole sound al _ low (by dsimp only; omega) (by dsimp only; omega) e1 ?_ (free _ le_rfl (by omega))
    (SackSpec.Sender.resend_step sound low beyond (by dsimp only; omega) (by dsimp only; omega) fun m => ?_)
  · dsimp only
    rcases Nat.le_total h.2 limit with c | c
    · rw [Nat.min_eq_left c]; exact e2
    · rw [Nat.min_eq_right c]; exact e'
  · have := after m
    dsimp only; omega

/-- **The rescue segment**: only its last packet leaves. -/
theorem picked_rescue (sound : t.Sound) (al : Aligned t) (inRec : t.control.phase = .recovery) (e : t.rescueLast = some (t', g)) :
    ∃ i, Picked t t' g i := by
  have step := SackSpec.Sender.rescue_step sound inRec e
  have pos := sound.smss
  have top := sound.nxt
  unfold SackSpec.Sender.rescueLast at e
  split at e
  swap
  · cases e
  obtain ⟨h, found, eq⟩ := Option.map_eq_some_iff.mp e
  injection eq with e1 e2
  subst e1 e2
  have mem := List.mem_of_getLast? found
  obtain ⟨low, inner, high⟩ := SackSpec.holes_bounds sound.asc h mem
  obtain ⟨b1, b2⟩ := holes_edges al.nxt al.una al.ranges h mem
  have apart := (SackSpec.hole_apart sound.asc h mem).2
  obtain ⟨j, start⟩ := b1.start (by omega)
  obtain ⟨u1, u2⟩ := (b2.last pos (by omega)).resolve_right (by omega)
  have first : j ≤ (h.2 - 1) / t.smss := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have first := Nat.mul_le_mul_right t.smss first
  have below : (h.2 - 1) / t.smss < divUp t.nxt t.smss := (lt_divUp pos).mpr (by omega)
  refine ⟨(h.2 - 1) / t.smss, step, ?_, by omega, by omega, by omega, ?_, ?_, ⟨al.nxt, al.high⟩, _, _, _, rfl⟩
  · rw [wholeOf_eq (total := t.total) (i := (h.2 - 1) / t.smss) pos (by omega) _ (by dsimp only; rw [← u2]; omega)]
    simp [below]
  · show divUp t.nxt t.smss = _
    omega
  · rintro ⟨r, hr, l, u⟩
    rcases apart r hr with c | c <;> omega

/-- **The next packet.** -/
theorem picked (sound : t.Sound) (al : Aligned t) (e : pick t = some (t', g)) : ∃ i, Picked t t' g i := by
  have hole : ∀ {h : Range} {x}, t.unsacked t.highRxt = some h → t.mode = .recovery → some (t.resend (t.upTo h)) = some x →
      ∃ i, Picked t x.1 x.2 i := by
    intro h x found inRec eq
    injection eq with eq
    subst eq
    have := SackSpec.Sender.unsacked_bounds sound found
    have := picked_unsacked sound al found t.nxt (by omega) al.nxt (fun m => by rw [inRec] at m; cases m)
    rwa [Nat.min_eq_left (by omega)] at this
  unfold pick at e
  split at e
  · rename_i mode
    have inRec := SackSpec.Sender.mode_recovery.mp mode
    rw [SackSpec.Sender.nextSeg_eq] at e
    split at e
    · rename_i h c
      have found := SackSpec.Sender.candidate_some c
      split at e
      · exact hole found mode e
      · split at e
        · rename_i x n
          exact picked_new sound al (n.trans e)
        · exact hole found mode e
    · split at e
      · rename_i x n
        exact picked_new sound al (n.trans e)
      · exact picked_rescue sound al inRec e
  · rename_i mode
    unfold SackSpec.Sender.nextHole at e
    split at e
    · rename_i h c
      split at e
      · rename_i below
        injection e with e
        have := picked_unsacked sound al c t.control.recover below al.point fun _ => le_rfl
        rw [e] at this
        exact this
      · exact picked_new sound al e
    · exact picked_new sound al e
  · exact picked_new sound al e

/-! ## The window has no effect on the choice -/

/-- Only the size, the phase and RecoveryPoint of the controller are read. -/
theorem pick_control (t : SackSpec.Sender) (c : SackSpec.Control) (smss : c.smss = t.control.smss) (phase : c.phase = t.control.phase)
    (recover : c.recover = t.control.recover) :
    pick { t with control := c } = (pick t).map fun x => ({ x.1 with control := c }, x.2) := by
  have mode : ({ t with control := c } : SackSpec.Sender).mode = t.mode := by
    unfold SackSpec.Sender.mode; dsimp only; rw [phase, recover]
  have new : ({ t with control := c } : SackSpec.Sender).sendNew = t.sendNew.map fun x => ({ x.1 with control := c }, x.2) := by
    unfold SackSpec.Sender.sendNew SackSpec.Sender.smss
    dsimp only
    rw [smss]
    split <;> rfl
  have again : ∀ h, ({ t with control := c } : SackSpec.Sender).resend (({ t with control := c } : SackSpec.Sender).upTo h) =
      ({ (t.resend (t.upTo h)).1 with control := c }, (t.resend (t.upTo h)).2) := by
    intro h
    unfold SackSpec.Sender.resend SackSpec.Sender.upTo SackSpec.Sender.smss
    dsimp only
    rw [smss]
  have same : ∀ x, ({ t with control := c } : SackSpec.Sender).unsacked x = t.unsacked x := fun _ => rfl
  unfold pick
  rw [mode]
  split
  · rw [SackSpec.Sender.nextSeg_eq, SackSpec.Sender.nextSeg_eq, new]
    have cand : ({ t with control := c } : SackSpec.Sender).candidate = t.candidate := rfl
    have rescue : ({ t with control := c } : SackSpec.Sender).rescueLast = t.rescueLast.map fun x => ({ x.1 with control := c }, x.2) := by
      unfold SackSpec.Sender.rescueLast SackSpec.Sender.smss
      dsimp only
      rw [smss, recover]
      split
      · rw [Option.map_map]; rfl
      · rfl
    have m : ({ t with control := c } : SackSpec.Sender).smss = t.smss := smss
    rw [cand, rescue, m]
    cases t.candidate with
    | none => cases t.sendNew <;> rfl
    | some h =>
      simp only [again]
      split
      · rfl
      · cases t.sendNew <;> rfl
  · unfold SackSpec.Sender.nextHole
    rw [same]
    dsimp only
    cases t.unsacked t.highRxt with
    | none => exact new
    | some h =>
      dsimp only
      rw [recover]
      split
      · rw [again]; rfl
      · exact new
  · exact new

end BbrProof
