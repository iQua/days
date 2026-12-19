import Proof.Pfc.InFlightOrder
import Proof.Pfc.ThresholdLink

namespace PfcControl.InFlight

open DaysExecutor LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)
open Threshold (Trigger Record Update Arrival Valid arrive drain change)

/-- A prefix of the updates projected onto one monitor, through time t,
with no control requests. Count all arrivals in reverse processing order,
including vetoes and policy drops. Drains never replenish the arrival budget. -/
inductive Silent (m : Monitor) (t : Nat) : Monitor → Wire → Prop
  | start : Silent m t m []
  | arrival {n next seen} {s : Trigger} {ε : Type} {policy : Except ε Aqm.Action}
      {result : Arrival} (prev : Silent m t n seen)
      (run : arrive s (some n) policy = .ok result)
      (state : result.update.state = some next)
      (quiet : result.update.record.bind Record.request = none)
      (elapsed : s.key.timeNs ≤ t) : Silent m t next ((s.key.timeNs, s.bytes) :: seen)
  | service {n next seen} {s : Trigger} {u : Update} (prev : Silent m t n seen)
      (run : drain s (some n) = some u) (state : u.state = some next)
      (quiet : u.record.bind Record.request = none)
      (elapsed : s.key.timeNs ≤ t) : Silent m t next seen

variable {m n next : Monitor} {s : Trigger} {r : Threshold.Request} {u : Update}
  {ε : Type} {policy : Except ε Aqm.Action} {result : Arrival}
  {lane : Lane} {wire seen : Wire} {t : Nat}

private theorem arrival_cases (run : arrive s (some n) policy = .ok result) :
    result.update = ⟨some n, none⟩ ∨ (n.xoff ≠ 0 ∧ n.occupancy + s.bytes ≤ n.capacity ∧
      result.update = change s n .enqueue (n.occupancy + s.bytes)) := by
  unfold arrive at run
  split at run
  · cases run
    exact Or.inl rfl
  rename_i fits
  cases policy with
  | error => cases run
  | ok action =>
    cases run
    simp only
    split
    · exact Or.inl rfl
    · rename_i enabled
      have on : n.xoff ≠ 0 := fun off => enabled (.inl off)
      simp [Threshold.overflow, on] at fits
      exact Or.inr ⟨on, fits, rfl⟩

private theorem drain_cases (run : drain s (some n) = some u) :
    u = ⟨some n, none⟩ ∨ (n.xoff ≠ 0 ∧
      u = change s n .drain (n.occupancy - s.bytes)) := by
  rw [drain] at run
  split_ifs at run <;> cases run
  · exact Or.inl rfl
  · exact Or.inr ⟨by assumption, rfl⟩

private theorem quiet_change {a : Threshold.Movement} {d : Nat}
    (valid : Valid n) (on : n.xoff ≠ 0) (room : d ≤ n.capacity)
    (state : (change s n a d).state = some next)
    (quiet : (change s n a d).record.bind Record.request = none) :
    Valid next ∧ next.asserted = n.asserted ∧ next.xoff = n.xoff ∧ next.occupancy = d := by
  obtain ⟨gap, cap, _, _⟩ := valid.resolve_left on
  cases bit : n.asserted <;>
    simp [change, Pfc.occupancyTransition, bit] at state quiet <;>
    split at quiet <;> simp_all [Record.request] <;> subst next <;> simp_all [Valid]

/-- The first edge still sees the imported assertion and XOFF threshold.
Only arrivals can increase the waiting bytes. -/
theorem Silent.conserved (prev : Silent m t n seen) (valid : Valid m) :
    Valid n ∧ n.asserted = m.asserted ∧ n.xoff = m.xoff ∧
      n.occupancy ≤ m.occupancy + arrivingBy seen t := by
  induction prev with
  | start => exact ⟨valid, rfl, rfl, Nat.le_add_right _ _⟩
  | @arrival n next seen s _ _ _ _ run state quiet elapsed ih =>
    obtain ⟨ok, bit, off, depth⟩ := ih
    rw [show arrivingBy ((s.key.timeNs, s.bytes) :: seen) t = s.bytes + arrivingBy seen t by
      simp [arrivingBy, elapsed]]
    rcases arrival_cases run with same | ⟨on, room, changed⟩
    · rw [same] at state
      cases state
      exact ⟨ok, bit, off, by omega⟩
    rw [changed] at state quiet
    obtain ⟨valid', bit', off', amount⟩ := quiet_change ok on room state quiet
    exact ⟨valid', bit'.trans bit, off'.trans off, by omega⟩
  | @service n next seen s _ _ run state quiet _ ih =>
    obtain ⟨ok, bit, off, depth⟩ := ih
    rcases drain_cases run with same | ⟨on, changed⟩
    · rw [same] at state
      cases state
      exact ⟨ok, bit, off, depth⟩
    rw [changed] at state quiet
    have room := Nat.le_trans (Nat.sub_le n.occupancy s.bytes) (ok.resolve_left on).2.2.1
    obtain ⟨valid', bit', off', amount⟩ := quiet_change ok on room state quiet
    exact ⟨valid', bit'.trans bit, off'.trans off, by omega⟩

private theorem crossing {a : Threshold.Movement} {d : Nat}
    (edge : (change s n a d).record.bind Record.request = some r) :
    if n.asserted then d ≤ n.xon else n.xoff ≤ d := by
  cases bit : n.asserted <;>
    simp [change, Pfc.occupancyTransition, bit] at edge ⊢ <;>
    split at edge <;> simp_all [Record.request]

/-- The multiset premise matches each actual arrival, with its timestamp
and size, to a distinct imported or newly serialized frame. Extra frames
may arrive later or belong to other priorities. -/
theorem arrival_possible (valid : Valid m) (prev : Silent m s.key.timeNs n seen)
    (run : arrive s (some n) policy = .ok result)
    (edge : result.update.record.bind Record.request = some r)
    (first : lane.firstEvent ≤ s.key.timeNs) (services : Wire)
    (rate : 0 < lane.controlled.rateBps)
    (starts : ∀ p ∈ services, lane.portFree ≤ p.1)
    (serial : services.Pairwise fun p q =>
      p.1 + serializationTimeNs p.2 lane.controlled.rateBps ≤ q.1)
    (covered : ∃ extra, (((s.key.timeNs, s.bytes) :: seen) ++ extra).Perm
      (wire ++ services.map fun p => (linkArrivalTimeNs lane.controlled p.1 p.2, p.2))) :
    possible lane m wire s.key.timeNs := by
  rcases arrival_cases run with same | ⟨on, _, changed⟩
  · rw [same] at edge
    cases edge
  rw [changed] at edge
  obtain ⟨ok, bit, off, depth⟩ := prev.conserved valid
  have band := (ok.resolve_left on).2.2.2
  have pressure := crossing edge
  have line := serialized_le_lineBytes lane services s.key.timeNs rate starts serial
  obtain ⟨extra, perm⟩ := covered
  have budget := ((perm.filter fun p => decide (p.1 ≤ s.key.timeNs)).map Prod.snd).sum_eq
  cases flag : n.asserted <;> simp [flag, possible, ← bit, first] at band pressure ⊢
  · simp [arrivingBy, List.sum_append] at depth line budget ⊢
    omega
  · omega

/-- On a valid monitor a drain can only signal a release. A service
start cannot precede the controller's current completion. -/
theorem drain_possible (valid : Valid m) (prev : Silent m s.key.timeNs n seen)
    (run : drain s (some n) = some u) (edge : u.record.bind Record.request = some r)
    (first : lane.firstEvent ≤ s.key.timeNs) (free : lane.portFree ≤ s.key.timeNs) :
    possible lane m wire s.key.timeNs := by
  rcases drain_cases run with same | ⟨on, changed⟩
  · rw [same] at edge
    cases edge
  rw [changed] at edge
  obtain ⟨ok, bit, _, _⟩ := prev.conserved valid
  have band := (ok.resolve_left on).2.2.2
  have pressure := crossing edge
  cases flag : n.asserted <;> simp [flag, possible, ← bit, first, free] at band pressure ⊢
  omega

end PfcControl.InFlight
