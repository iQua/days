import Proof.Pfc.ForecastResources

namespace PfcControl.Validated.Forecast

open Aeneas.Std RustTime.image

/-- A prefix before the request and a history including it. Only counts
of occurrences are compared, without timing or arithmetic assumptions. -/
structure Prefix (xs : List Ingress) (past issued : Signals) (x : Ingress) : Prop where
  member : x ∈ xs
  earlier : ∀ y p, past y p ≤ issued y p
  new : ∃ p, p < 8 ∧ past x p < issued x p

variable {xs : List Ingress} {past issued : Signals} {x : Ingress}

private theorem sum_le (le : ∀ y p, past y p ≤ issued y p) (y : Ingress) (ps : List Nat) :
    (ps.map (past y)).sum ≤ (ps.map (issued y)).sum := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le y p) ih

private theorem sum_lt (extra : Prefix xs past issued x) {p : Nat} (ps : List Nat)
    (hp : p ∈ ps) (new : past x p < issued x p) :
    (ps.map (past x)).sum < (ps.map (issued x)).sum := by
  induction ps with
  | nil => contradiction
  | cons q tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | later
    · exact Nat.add_lt_add_of_lt_of_le new (sum_le extra.earlier _ _)
    · exact Nat.add_lt_add_of_le_of_lt (extra.earlier _ _) (ih later)

private theorem cost_le (le : ∀ y p, past y p ≤ issued y p)
    (key : Ingress → Nat) (i : Nat) (entries : List Ingress) :
    onIndex key past i entries ≤ onIndex key issued i entries := by
  induction entries with
  | nil => exact Nat.le_refl _
  | cons y tail ih =>
    rw [onIndex, onIndex]
    apply Nat.add_le_add _ ih
    split
    · exact sum_le le _ _
    · exact Nat.le_refl _

theorem Prefix.grows (extra : Prefix xs past issued x) (key : Ingress → Nat) :
    onIndex key past (key x) xs < onIndex key issued (key x) xs := by
  obtain ⟨p, hp, new⟩ := extra.new
  have gain : total past x < total issued x := sum_lt extra _ (List.mem_range.mpr hp) new
  obtain ⟨here, earlier, _⟩ := extra
  induction xs with
  | nil => contradiction
  | cons y tail ih =>
    rw [onIndex, onIndex]
    rcases List.mem_cons.mp here with rfl | later
    · simp only [↓reduceIte]
      exact Nat.add_lt_add_of_lt_of_le gain (cost_le earlier _ _ _)
    · apply Nat.add_lt_add_of_le_of_lt _ (ih later)
      split
      · exact sum_le earlier _ _
      · exact Nat.le_refl _

private theorem elapsed_le (le : ∀ y p, past y p ≤ issued y p)
    (i : Nat) (channels : List RemoteChannel) :
    spent past xs i channels ≤ spent issued xs i channels := by
  induction channels generalizing i with
  | nil => exact Nat.le_refl _
  | cons c tail ih =>
    rw [spent, spent]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cost_le le _ _ _)) (ih _)

private theorem elapsed_add (le : ∀ y p, past y p ≤ issued y p) (i j : Nat)
    (channels : List RemoteChannel) (c : RemoteChannel)
    (location : channels[j]? = some c)
    (new : onIndex byLane past (i + j) xs < onIndex byLane issued (i + j) xs) :
    spent past xs i channels + c.min_delay_ns.val ≤ spent issued xs i channels := by
  induction channels generalizing i j with
  | nil => simp at location
  | cons head tail ih =>
    rw [spent, spent]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at location
      subst head
      simp only [Nat.add_zero] at new
      have delta := Nat.mul_le_mul_left c.min_delay_ns.val new
      rw [Nat.mul_succ] at delta
      have other := elapsed_le (xs := xs) le (i + 1) tail
      omega
    | succ j =>
      have first := Nat.mul_le_mul_left head.min_delay_ns.val (cost_le le byLane i xs)
      have later := ih (i + 1) j location (by rwa [show i + 1 + j = i + j.succ by omega])
      omega

theorem Prefix.elapsed (extra : Prefix xs past issued x) (channels : List RemoteChannel)
    (c : RemoteChannel) (location : channels[byLane x]? = some c) :
    spent past xs 0 channels + c.min_delay_ns.val ≤ spent issued xs 0 channels :=
  elapsed_add extra.earlier _ _ _ _ location (by simpa using extra.grows byLane)

end PfcControl.Validated.Forecast
