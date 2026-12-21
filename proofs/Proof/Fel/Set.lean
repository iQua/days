import Proof.Fel.Spec
import DaysExecutor.ReplayAlgebra

/-! # Consequences of the reference set for the Scalar loop -/

namespace FelProof

open DaysExecutor FelSpec

variable {p : List Event} {e : Event}

theorem insert_duplicate_iff (e : Event) (p : List Event) :
    insert e p = .error e.key ↔ ∃ other ∈ p, other.key = e.key := by
  simp [FelSpec.insert, List.mem_map]

theorem insert_fresh (valid : CanonicalPending p) (fresh : e.key ∉ p.map Event.key) :
    insert e p = .ok (insertEvent e p) ∧ CanonicalPending (insertEvent e p) :=
  ⟨ite_eq_right fresh, canonicalPending_insertEvent e p valid
    (fun other hm h => fresh (List.mem_map.mpr ⟨other, hm, h.symm⟩))⟩

/-- Uniqueness includes keys with equal time, phase and origin but different payloads. -/
theorem keys_nodup (valid : CanonicalPending p) : (p.map Event.key).Nodup := by
  apply List.pairwise_map.mpr
  induction p with
  | nil => exact .nil
  | cons x p ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp valid
    exact List.pairwise_cons.mpr ⟨fun y hy eq => EventKey.lt_irrefl y.key
      (eq ▸ first y hy), ih rest⟩

theorem key_injective (valid : CanonicalPending p) {a b : Event}
    (ha : a ∈ p) (hb : b ∈ p) (h : a.key = b.key) : a = b := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp valid
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact False.elim (EventKey.lt_irrefl _ (h ▸ first b mb))
    · exact False.elim (EventKey.lt_irrefl _ (h ▸ first a ma))
    · exact ih rest ma mb

/-- After removing the minimum carrier the *key* is absent. This also rules
    out popping any different event under the cancelled key. -/
theorem erase_key (valid : CanonicalPending p) (hm : e ∈ p) :
    CanonicalPending (p.erase e) ∧ e.key ∉ (p.erase e).map Event.key := by
  refine ⟨List.Pairwise.sublist (List.erase_sublist ..) valid, ?_⟩
  have n := (List.perm_cons_erase hm).map Event.key
  exact (List.nodup_cons.mp (n.nodup_iff.mp (keys_nodup valid))).1

/-- The two word comparisons in the caller, including a zero cut and a
    stop exactly equal to the head time. No increment of either word. -/
def within (stop : Nat) (horizon : Option Nat) (time : Nat) : Bool :=
  decide (time ≤ stop) && horizon.all fun cut => decide (time < cut)

theorem within_iff (stop : Nat) (h : Option Nat) (e : Event) :
    within stop h e.key.timeNs = true ↔ Eligible stop h e := by
  cases h <;> simp [within, Eligible, withinInclusiveStop, belowConstantTimeBound_iff]

theorem time_le {a b : EventKey} (h : a ≤ b) : a.timeNs ≤ b.timeNs := by
  change a.lexLE b at h
  unfold EventKey.lexLE at h
  omega

theorem earlier_eligible {stop : Nat} {h : Option Nat} {a b : Event}
    (le : a.key ≤ b.key) (eligible : Eligible stop h b) : Eligible stop h a := by
  have times := time_le le
  rw [← within_iff] at eligible ⊢
  cases h <;> simp [within] at eligible ⊢ <;> omega

theorem head_le (valid : CanonicalPending (e :: p)) (x : Event) (hx : x ∈ e :: p) :
    e.key ≤ x.key := by
  rcases List.mem_cons.mp hx with rfl | h
  · exact EventKey.le_refl _
  · exact EventKey.lt_implies_le ((List.pairwise_cons.mp valid).1 x h)

theorem least_head (valid : CanonicalPending (e :: p)) (x : Event) (hx : x ∈ e :: p)
    (least : ∀ y ∈ e :: p, x.key ≤ y.key) : x = e :=
  key_injective valid hx List.mem_cons_self
    (EventKey.le_antisymm (least _ List.mem_cons_self) (head_le valid x hx))

theorem eligible_head (valid : CanonicalPending (e :: p)) (stop : Nat) (h : Option Nat) :
    if within stop h e.key.timeNs then
      Next stop h (e :: p) (some e) p
    else Next stop h (e :: p) none (e :: p) := by
  split
  next yes =>
    exact ⟨⟨List.mem_cons_self, (within_iff ..).mp yes, fun x hx _ => head_le valid x hx⟩,
      by simp⟩
  next no =>
    exact ⟨fun x hx ok => no ((within_iff ..).mpr (earlier_eligible (head_le valid x hx) ok)), rfl⟩

end FelProof
