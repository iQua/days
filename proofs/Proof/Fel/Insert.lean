import Proof.Fel.Layout

/-! # Insertion, promotion and rejection at the initial image boundary -/

namespace FelProof

open DaysExecutor

variable {q : Layout} {p : List Event} {e : Event}

/-- Only timeout-on-timeout collisions are immediately visible to the map.
    The image's separate seen-key set covers *all* event kinds. -/
def timerCollision (q : Layout) (e : Event) : Bool :=
  decide (e.kind = .retransmissionTimeout ∧ e.key ∈ q.timers.map Event.key)

theorem Rep.timer_mem (r : Rep q p) (a : Event) :
    a ∈ q.timers ↔ a ∈ p ∧ a.kind = .retransmissionTimeout := by
  constructor
  · intro ha
    exact ⟨r.perm.subset (List.mem_append_right _ (List.mem_append_left _ ha)), (r.timeout _ ha).1⟩
  · rintro ⟨ha, tag⟩
    have mem := r.perm.symm.subset ha
    simp only [Layout.contents, List.mem_append, List.mem_map] at mem
    rcases mem with h | h | ⟨x, hx, rfl⟩
    · exact False.elim ((r.current _ h).1 tag)
    · exact h
    · exact False.elim ((r.future x hx).2.1 tag)

theorem timer_duplicate_iff (r : Rep q p) (a : Event) :
    timerCollision q a = true ↔ a.kind = .retransmissionTimeout ∧
      ∃ b ∈ p, b.kind = .retransmissionTimeout ∧ b.key = a.key := by
  simp only [timerCollision, decide_eq_true_eq, List.mem_map, r.timer_mem]
  simp [and_assoc]

def needsPromotion (q : Layout) (e : Event) : Bool :=
  decide (q.floor = none ∧ e.kind ≠ .retransmissionTimeout ∧ 512 ≤ q.heap.length)

theorem at_threshold (r : Rep q p) (a : Event) :
    needsPromotion q a = true ↔
      q.floor = none ∧ a.kind ≠ .retransmissionTimeout ∧ q.heap.length = 512 := by
  simp only [needsPromotion, decide_eq_true_eq]
  exact ⟨fun ⟨h, k, n⟩ => ⟨h, k, Nat.le_antisymm (r.small h) n⟩,
    fun ⟨h,k,n⟩ => ⟨h,k,n.ge⟩⟩

/-- A raw insertion at or above the floor. On invalid input this represents
    the diagnostic only. The run aborts and observes no subsequent state. -/
def add (q : Layout) (buffer : List Event) (a : Event) : Except EventKey Layout :=
  if timerCollision q a then .error a.key
  else if needsPromotion q a then .ok ((promote q buffer).put a)
  else .ok (q.put a)

theorem add_refusal (r : Rep q p) (buffer : List Event) (a : Event) :
    add q buffer a = .error a.key ↔ a.kind = .retransmissionTimeout ∧
      ∃ b ∈ p, b.kind = .retransmissionTimeout ∧ b.key = a.key := by
  rw [← timer_duplicate_iff r]
  unfold add
  split_ifs <;> simp_all

theorem put_rep (r : Rep q p) (fresh : e.key ∉ p.map Event.key)
    (lo : q.base ≤ e.key.timeNs) (hi : e.key.timeNs < 2^64)
    (stay : needsPromotion q e ≠ true) : Rep (q.put e) (insertEvent e p) := by
  refine ⟨r.toShape.put e lo hi, (insert_fresh r.valid fresh).2,
    (put_contents q e).trans ((r.perm.cons e).trans (insertEvent_perm_cons ..).symm), ?_, ?_⟩
  · intro a ha
    rcases (mem_insertEvent_iff ..).mp ha with rfl | h
    · exact hi
    · exact r.fits _ h
  · rw [put_floor]
    intro small
    unfold Layout.put
    split
    · exact r.small small
    next normal =>
      have lt : q.heap.length < 512 := Nat.lt_of_not_ge fun h =>
        stay (decide_eq_true ⟨small, normal, h⟩)
      simp only [small, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      rw [(insertEvent_perm_cons ..).length_eq, List.length_cons]
      exact lt

/-- An arbitrary permutation of the small heap is sufficient for promotion. -/
theorem add_refines (r : Rep q p) (buffer : List Event) (drain : buffer.Perm q.heap)
    (lo : q.base ≤ e.key.timeNs) (hi : e.key.timeNs < 2^64)
    (fresh : e.key ∉ p.map Event.key) :
    ∃ q', add q buffer e = .ok q' ∧ Rep q' (insertEvent e p) ∧ q'.base ≤ q.base := by
  have no : timerCollision q e ≠ true := by
    intro hd
    obtain ⟨_, a, ha, _, same⟩ := (timer_duplicate_iff r e).mp hd
    exact fresh (List.mem_map.mpr ⟨a, ha, same⟩)
  rw [add, ite_eq_right no]
  split
  next promoteNow =>
    obtain ⟨rp, fl⟩ := promote_rep r ((at_threshold r e).mp promoteNow).1 buffer drain
    have zero : (promote q buffer).base = 0 := by simp [Layout.base, fl]
    have stay : needsPromotion (promote q buffer) e ≠ true := by simp [needsPromotion, fl]
    exact ⟨_, rfl, put_rep rp fresh (by rw [zero]; omega) hi stay, by simp [zero]⟩
  next stay => exact ⟨_, rfl, put_rep r fresh lo hi stay, by simp⟩

/-- After a pop, M3's strict child ordering suffices even for same-time emissions. -/
theorem monotone_child {parent child : Event} (floor : q.base ≤ parent.key.timeNs)
    (later : parent.key < child.key) : q.base ≤ child.key.timeNs :=
  floor.trans (time_le (EventKey.lt_implies_le later))

/-- Model the loader's ordered walk with a seen-key set independent of the heap.
    The representation of the set and the order of `into_vec` are immaterial. -/
def loadFrom (q : Layout) (seen : List EventKey) : List Event → Except EventKey Layout
  | [] => .ok q
  | a :: xs =>
    if a.key ∈ seen then .error a.key
    else match add q q.heap a with
      | .error k => .error k
      | .ok next => loadFrom next (a.key :: seen) xs

def load (xs : List Event) := loadFrom (empty xs.length) [] xs

def Correspond : Except EventKey Layout → Except EventKey (List Event) → Prop
  | .ok q, .ok p => Rep q p
  | .error k, .error j => k = j
  | _, _ => False

theorem loadFrom_refines (r : Rep q p) (zero : q.base = 0) (seen : List EventKey)
    (keys : seen.Perm (p.map Event.key)) (xs : List Event)
    (fit : ∀ a ∈ xs, a.key.timeNs < 2^64) :
    Correspond (loadFrom q seen xs) (xs.foldlM (fun ps a => FelSpec.insert a ps) p) := by
  induction xs generalizing q p seen with
  | nil => exact r
  | cons a xs ih =>
    rw [loadFrom, List.foldlM_cons]
    simp only [keys.mem_iff]
    split
    next dup => rw [FelSpec.insert, ite_eq_left dup]; exact Eq.refl _
    next fresh =>
      obtain ⟨after, added, good, small⟩ := add_refines r _ (.refl _)
        (by rw [zero]; exact Nat.zero_le _) (fit a List.mem_cons_self) fresh
      rw [added, (insert_fresh r.valid fresh).1]
      exact ih good (by omega) _ ((keys.cons a.key).trans
        ((insertEvent_perm_cons a p).map Event.key).symm)
        (fun x hx => fit x (List.mem_cons_of_mem _ hx))

theorem load_refines (xs : List Event) (fit : ∀ a ∈ xs, a.key.timeNs < 2^64) :
    Correspond (load xs) (FelSpec.load xs) :=
  loadFrom_refines (empty_rep xs.length) (by simp [Layout.base, empty]; split <;> rfl)
    [] (.refl _) xs fit

private theorem fold_error (valid : CanonicalPending p) (xs : List Event) :
    (∃ k, xs.foldlM (fun ps a => FelSpec.insert a ps) p = .error k) ↔
      ¬ (xs.map Event.key ++ p.map Event.key).Nodup := by
  induction xs generalizing p with
  | nil =>
    simp [keys_nodup valid]
    intro k; change Except.ok p ≠ Except.error k; simp
  | cons a xs ih =>
    rw [List.foldlM_cons, List.map_cons, List.cons_append]
    by_cases dup : a.key ∈ p.map Event.key
    · simp [FelSpec.insert, dup, List.nodup_cons]
      exact ⟨a.key, rfl⟩
    · obtain ⟨add, good⟩ := insert_fresh valid dup
      rw [add]
      have perm := (((insertEvent_perm_cons a p).map Event.key).append_left
        (xs.map Event.key)).trans List.perm_middle
      exact (ih good).trans (not_congr perm.nodup_iff)

/-- An input rejection is equivalent to repetition of a *key*. No assumptions
    on input order or on the equality of payloads or kinds are needed. -/
theorem load_duplicate_iff (xs : List Event) (fit : ∀ a ∈ xs, a.key.timeNs < 2^64) :
    (∃ k, load xs = .error k) ↔ ¬ (xs.map Event.key).Nodup := by
  have result : (∃ k, FelSpec.load xs = .error k) ↔ ¬ (xs.map Event.key).Nodup := by
    simpa [FelSpec.load] using fold_error (p := []) .nil xs
  rw [← result]
  have matchesLoad := load_refines xs fit
  revert matchesLoad
  cases load xs <;> cases FelSpec.load xs <;> simp [Correspond]

end FelProof
