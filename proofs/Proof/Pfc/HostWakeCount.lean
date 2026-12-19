import Proof.Pfc.HostWakeImports
import Proof.Pfc.HostWakePairs

/-! Partition the actual delivered occurrences. Imported RESUMEs pay
directly. All fresh signals and imported PAUSEs enter the matching. -/

namespace PfcControl.HostWake

open Validated

def sentAt (i : Nat) (x : Item) : Bool := x.lane == i && x.parent.isSome

theorem racers_at (xs : List Item) (i : Nat) :
    (xs.filter (racer i)).length =
      (xs.filter (sentAt i)).length + (xs.filter (oldAt i true)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases same : x.lane = i <;> cases source : x.parent <;> cases bit : x.frame.header.pause <;>
      simp [same, source, bit, racer, importedResume, sentAt, oldAt, polarity] <;> omega

private def above (i : Nat) (x : Item) := decide (i ≤ x.lane) && importedResume x

private theorem split_at (xs : List Item) (i : Nat) :
    (xs.filter (above i)).length =
      (xs.filter (oldAt i false)).length + (xs.filter (above (i + 1))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have current : oldAt i false x = (x.lane == i && importedResume x) := by
      simp [oldAt, importedResume, polarity, Bool.and_assoc, Bool.and_comm]
    rw [List.filter_cons, List.filter_cons, List.filter_cons, current]
    rcases lt_trichotomy x.lane i with less | same | more
    · have high : ¬ i + 1 ≤ x.lane := by omega
      simp [above, high, Nat.not_le.mpr less, ne_of_lt less, ih]
    · cases release : importedResume x <;> simp [above, same, release, ih]
      omega
    · cases release : importedResume x <;>
        simp [above, Nat.succ_le_of_lt more, Nat.le_of_lt more, Ne.symm (ne_of_lt more),
          release, ih]
      omega

variable {xs : List Item}

private theorem tail_sum (lanes : List LaneWork) (first : Nat)
    (width : ∀ x ∈ xs, x.lane < first + lanes.length)
    (cover : ∀ j, ∀ h : j < lanes.length, (xs.filter (oldAt (first + j) false)).length ≤
      (lanes[j].imported.filter (!·)).length) :
    (xs.filter (above first)).length ≤
      (lanes.map fun l => (l.imported.filter (!·)).length).sum := by
  induction lanes generalizing first with
  | nil =>
    have empty : xs.filter (above first) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have small : x.lane < first := by simpa using width x hx
      simp [above, Nat.not_le.mpr small]
    simp [empty]
  | cons l ls ih =>
    rw [split_at, List.map_cons, List.sum_cons]
    refine Nat.add_le_add (cover 0 (by simp)) (ih (first + 1) ?_ ?_)
    · intro x hx
      have fits := width x hx
      simp only [List.length_cons] at fits
      omega
    · intro j hj
      have later := cover (j + 1) (by simpa using hj)
      rwa [show first + 1 + j = first + (j + 1) by omega]

theorem imported_total (lanes : List LaneWork)
    (width : ∀ x ∈ xs, x.lane < lanes.length)
    (cover : ∀ i, ∀ h : i < lanes.length, (xs.filter (oldAt i false)).length ≤
      (lanes[i].imported.filter (!·)).length) :
    (xs.filter importedResume).length ≤
      (lanes.map fun l => (l.imported.filter (!·)).length).sum := by
  have predicate : above 0 = importedResume := by funext x; simp [above]
  rw [← predicate]
  exact tail_sum lanes 0 (by simpa using width) (by simpa using cover)

end PfcControl.HostWake
