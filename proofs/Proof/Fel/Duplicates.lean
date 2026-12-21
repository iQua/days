import Proof.Fel.Pop

/-! # Where the Scalar queue diagnoses a repeated key

The loader has a separate seen-key set. Raw insertions of ordinary events
can carry a duplicate until it reaches the front or the final drain.
The following proofs intentionally permit a noncanonical occurrence list.
-/

namespace FelProof

open DaysExecutor

variable {q : Layout} {p : List Event} {k : EventKey}

def RepeatedMinimum (xs : List Event) (k : EventKey) : Prop :=
  (∃ ks, (xs.map Event.key).Perm (k :: k :: ks)) ∧ ∀ x ∈ xs, k ≤ x.key

private theorem choice_error {a : Event} {next : Layout}
    (ch : Choice (prepare q) a next) (pm : (prepare q).contents.Perm q.contents) :
    (a.key = k ∧ duplicate next a.key = true) ↔ RepeatedMinimum q.contents k := by
  have all := pm.symm.trans ch.perm
  have keys := all.map Event.key
  rw [List.map_cons] at keys
  have least : ∀ x ∈ q.contents, a.key ≤ x.key := by
    intro x hx
    rcases List.mem_cons.mp (all.subset hx) with rfl | rest
    · exact EventKey.le_refl _
    · exact ch.least _ rest
  rw [duplicate_iff ch]
  constructor
  · rintro ⟨rfl, hit⟩
    exact ⟨⟨_, keys.trans ((List.perm_cons_erase hit).cons _)⟩, least⟩
  · rintro ⟨⟨ks, equal⟩, lower⟩
    have mem : k ∈ q.contents.map Event.key := equal.symm.subset List.mem_cons_self
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have eq := EventKey.le_antisymm (least x hx) (lower a (all.symm.subset List.mem_cons_self))
    rw [← eq] at equal ⊢
    exact ⟨rfl, (keys.symm.trans equal).cons_inv.symm.subset List.mem_cons_self⟩

/-- Neither an equal timestamp with distinct keys nor a duplicate deeper
    than the first key causes this call to fail. -/
theorem pop_error_iff (s : Shape q) :
    popHot q = .error k ↔ RepeatedMinimum q.contents k := by
  obtain ⟨sh, pm, _, ready, _⟩ := prepare_shape s
  have choice := choose_spec sh ready
  unfold popHot
  cases h : choose (prepare q) with
  | none =>
    rw [h] at choice
    have empty : q.contents = [] := List.Perm.eq_nil (by rw [← choice.1]; exact pm.symm)
    simp [RepeatedMinimum, empty]
  | some pair =>
    obtain ⟨a,next⟩ := pair
    rw [h] at choice
    have ch : Choice (prepare q) a next := choice
    rw [← choice_error ch pm]
    by_cases dup : duplicate next a.key = true <;> simp [dup]

/-- Raw heap or vector insertion preserves every occurrence. It reports
    no immediate collision even with a timer of the same full key. -/
theorem ordinary_insertion (r : Rep q p) (a : Event) (tag : a.kind ≠ .retransmissionTimeout)
    (lo : q.base ≤ a.key.timeNs) (hi : a.key.timeNs < 2^64)
    (buf : List Event) (drained : buf.Perm q.heap) :
    ∃ after, add q buf a = .ok after ∧ Shape after ∧ after.contents.Perm (a :: p) ∧
      (UniqueEventKeys after.contents ↔ a.key ∉ p.map Event.key) := by
  have done (start : Layout) (rep : Rep start p) (low : start.base ≤ a.key.timeNs) :
      Shape (start.put a) ∧ (start.put a).contents.Perm (a :: p) ∧
        (UniqueEventKeys (start.put a).contents ↔ a.key ∉ p.map Event.key) := by
    have pm := (put_contents start a).trans (rep.perm.cons a)
    exact ⟨rep.toShape.put a low hi, pm, by
      rw [UniqueEventKeys, (pm.map Event.key).nodup_iff, List.map_cons, List.nodup_cons]
      exact and_iff_left (keys_nodup rep.valid)⟩
  have no : timerCollision q a ≠ true := by simp [timerCollision, tag]
  rw [add, ite_eq_right no]
  split
  next promoteNow =>
    obtain ⟨rp, floor⟩ := promote_rep r ((at_threshold r a).mp promoteNow).1 buf drained
    exact ⟨_, rfl, done _ rp (by simp [Layout.base, floor])⟩
  next => exact ⟨_, rfl, done _ r lo⟩

def adjacentDuplicate : List Event → Option EventKey
  | a :: b :: tail =>
    if a.key = b.key then some b.key else adjacentDuplicate (b :: tail)
  | _ => none

private theorem drain_ok (ord : Ordered p) :
    adjacentDuplicate p = none ↔ (p.map Event.key).Nodup := by
  induction p with
  | nil => simp [adjacentDuplicate]
  | cons a rest ih =>
    obtain ⟨low, sorted⟩ := List.pairwise_cons.mp ord
    cases rest with
    | nil => simp [adjacentDuplicate]
    | cons b tail =>
      have hit : a.key ∈ (b :: tail).map Event.key ↔ a.key = b.key := by
        constructor
        · intro h
          obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
          exact EventKey.le_antisymm (low _ List.mem_cons_self)
            (eq ▸ Ordered.first sorted x hx)
        · intro eq
          exact List.mem_map.mpr ⟨b, List.mem_cons_self, eq.symm⟩
      rw [adjacentDuplicate, List.map_cons, List.nodup_cons, hit]
      split
      next eq => simp [eq]
      next ne => exact (ih sorted).trans (and_iff_right ne).symm

/-- The library sort may choose any order among equal keys. Checking only
    adjacent pairs is sufficient for either Scalar layout. -/
theorem drain_duplicate_iff (sorted : Ordered p) (perm : p.Perm q.contents) :
    (∃ k, adjacentDuplicate p = some k) ↔ ¬ UniqueEventKeys q.contents := by
  rw [UniqueEventKeys, ← (perm.map Event.key).nodup_iff, ← drain_ok sorted]
  cases adjacentDuplicate p <;> simp

theorem drain_refines (r : Rep q p) (events : List Event) (sorted : Ordered events)
    (perm : events.Perm q.contents) : adjacentDuplicate events = none ∧ events = p := by
  have pm := perm.trans r.perm
  have distinct := (pm.map Event.key).nodup_iff.mpr (keys_nodup r.valid)
  exact ⟨(drain_ok sorted).mpr distinct, List.Perm.eq_of_pairwise
    (fun x y hx hy xy yx => key_injective r.valid (pm.subset hx) hy (EventKey.le_antisymm xy yx))
    sorted (r.valid.imp EventKey.lt_implies_le) pm⟩

end FelProof
