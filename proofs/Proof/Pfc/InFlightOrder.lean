import Proof.Pfc.InFlight

namespace PfcControl.InFlight

open DaysExecutor
open LeanGuard.Days.LinkReplay (Monitor)

variable {lane : Lane} {m : Monitor} {wire : Wire} {s t : Nat}

private theorem arrivingBy_cons (a : Nat × Nat) (wire : Wire) (t : Nat) :
    arrivingBy (a :: wire) t = (if a.1 ≤ t then a.2 else 0) + arrivingBy wire t := by
  by_cases h : a.1 ≤ t <;> simp [arrivingBy, h]

private theorem arrivingBy_mono (h : s ≤ t) : arrivingBy wire s ≤ arrivingBy wire t := by
  induction wire with
  | nil => exact Nat.le_refl _
  | cons a wire ih =>
    rw [arrivingBy_cons, arrivingBy_cons]
    split <;> split <;> omega

private theorem lineBytes_mono (h : s ≤ t) : lineBytes lane s ≤ lineBytes lane t :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

private theorem possible_mono (h : s ≤ t) (early : possible lane m wire s) :
    possible lane m wire t := by
  have arrivals := arrivingBy_mono (wire := wire) h
  have service := lineBytes_mono (lane := lane) h
  cases asserted : m.asserted <;> simp [possible, asserted] at early ⊢ <;> omega

/-- The last unsafe trigger instant is sufficient even for unsorted wire
arrivals with equal timestamps. No subtraction is needed for an empty window. -/
theorem accepts_iff_ordered (lane : Lane) (m : Monitor) (wire : Wire) :
    accepts lane m wire = true ↔ Ordered lane m wire := by
  simp only [accepts, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro safe t trigger
    by_cases late : lane.lastDelivery ≤ t + lane.reverseDelay
    · exact late
    have possibleLast := possible_mono
      (t := lane.lastDelivery - lane.reverseDelay - 1) (by omega) trigger
    simp [possibleLast] at safe
    omega
  · intro ordered
    by_cases short : lane.lastDelivery ≤ lane.reverseDelay
    · exact Or.inl short
    right
    cases h : possible lane m wire (lane.lastDelivery - lane.reverseDelay - 1) with
    | false => rfl
    | true =>
      have := ordered _ h
      omega

/-- A fresh sequence breaks a delivery-time tie in favor of the imported
command. The time bound covers every earlier command in the same lane. -/
theorem imported_lt_delivery {prior next : EventKey}
    (accepted : accepts lane m wire) (trigger : possible lane m wire t)
    (imported : prior.timeNs ≤ lane.lastDelivery) (delivery : next.timeNs = t + lane.reverseDelay)
    (phase : prior.phase = next.phase) (controller : prior.originNode = next.originNode)
    (fresh : prior.originSeq < next.originSeq) : prior < next := by
  have time := (accepts_iff_ordered lane m wire).mp accepted t trigger
  rcases Nat.lt_or_eq_of_le (show prior.timeNs ≤ next.timeNs by omega) with earlier | tie
  · exact Or.inl earlier
  exact Or.inr ⟨tie, Or.inr ⟨phase, Or.inr ⟨controller, fresh⟩⟩⟩

private theorem serialization_capacity {rate : Nat} (positive : 0 < rate) (bytes : Nat) :
    bytes * 8000000000 ≤ rate * serializationTimeNs bytes rate := by
  rw [show bytes * 8000000000 = 8 * bytes * 1000000000 by rw [Nat.mul_comm 8, Nat.mul_assoc]]
  unfold serializationTimeNs ceilDiv
  rw [Nat.mul_add]
  have balance := Nat.mod_add_div (8 * bytes * 1000000000) rate
  have remainder := Nat.mod_lt (8 * bytes * 1000000000) positive
  split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

/-- For services given by (start time, bytes), count only arrivals by t.
Gaps, arbitrary frame sizes and transmissions still in progress are allowed. -/
theorem serialized_le_lineBytes (lane : Lane) (services : List (Nat × Nat)) (t : Nat)
    (rate : 0 < lane.controlled.rateBps)
    (starts : ∀ p ∈ services, lane.portFree ≤ p.1)
    (serial : services.Pairwise fun p q =>
      p.1 + serializationTimeNs p.2 lane.controlled.rateBps ≤ q.1) :
    arrivingBy (services.map fun p => (linkArrivalTimeNs lane.controlled p.1 p.2, p.2)) t ≤
      lineBytes lane t := by
  unfold lineBytes
  rw [Nat.le_div_iff_mul_le (by decide)]
  generalize lane.portFree = free at starts ⊢
  induction services generalizing free with
  | nil => simp [arrivingBy]
  | cons p ps ih =>
    obtain ⟨next, rest⟩ := List.pairwise_cons.mp serial
    have after := ih rest _ next
    have first := starts p (by simp)
    rw [List.map_cons, arrivingBy_cons, Nat.add_mul]
    refine Nat.le_trans (Nat.add_le_add_left after _) ?_
    by_cases arrived : linkArrivalTimeNs lane.controlled p.1 p.2 ≤ t
    · rw [ite_eq_left arrived]
      unfold linkArrivalTimeNs linkDelayNs at arrived
      refine Nat.le_trans (Nat.add_le_add_right (serialization_capacity rate p.2) _) ?_
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [ite_eq_right arrived, Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left _ (by omega)

end PfcControl.InFlight
