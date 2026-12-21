import Proof.Roce.Released

/-! Cut cases for a single owner's validation budget. The event
enumeration supplies the earliest admissible time. Stage activation
contributes a first tick only if release actually occurs. -/

namespace RoceProof

open LeanGuard.Days.Roce
open Aeneas Aeneas.Std RustTime.image
open PfcControl.Grid (senderConfig senderState pacerFor)

inductive Timeline (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory) :
    Usage → Prop where
  | empty (none : i.first = Option.none)
      (past : (i.ticks (some g.next_emission.departure_time_ns)).val = 1 →
        i.stop.val < g.next_emission.departure_time_ns.val) :
      Timeline g r i ⟨0, 0, 0, 0⟩
  | running {first : U64} {bill : Usage} (start : i.first = some first) (on : i.gated = false)
      (hist : History (senderConfig r) i.stop.val (initialState g r) first.val first.val bill) :
      Timeline g r i bill
  | waiting {first : U64} (start : i.first = some first) (gated : i.gated = true) :
      Timeline g r i ⟨0, 0, 0, 0⟩
  | release {first : U64} {n : Nat} {bill : Usage} (start : i.first = some first)
      (gated : i.gated = true) (time : first.val ≤ n) (inside : n ≤ i.stop.val)
      (hist : History (senderConfig r) i.stop.val (released n) first.val first.val bill) :
      Timeline g r i (addUsage ⟨0, 1, 0, 0⟩ bill)

variable {g : FlowGeneratorState} {r : RoceGenerator} {i : Inventory} {bill : Usage}

private theorem no_slots (entry : Admitted g r i) (empty : i.first = none)
    (past : (i.ticks (some g.next_emission.departure_time_ns)).val = 1 →
      i.stop.val < g.next_emission.departure_time_ns.val) :
    opportunityCount g r i.gated i.stop i.first = 0 ∧ booked i.stop.val (initialState g r) = 0 := by
  cases armed : r.pacer_armed
  · by_cases stopped : PfcControl.Grid.status g.next_emission.status = .stopped <;>
      simp [opportunityCount, RoceSpec.opportunities, empty, booked, initialState, clocksOf,
        pendingTick, senderState, pacerFor, armed, stopped]
  · have sched := entry.schedule
    simp only [RoceSpec.schedule, senderState, pacerFor, armed, ite_true, Bool.and_eq_true,
      decide_eq_true_eq] at sched
    have late := Nat.not_le.mpr (past sched.1.1.1)
    simp [opportunityCount, RoceSpec.opportunities, RoceSpec.slots, booked, initialState, clocksOf,
      pendingTick, senderState, pacerFor, armed, late]

private theorem gated_start {first : U64} (entry : Admitted g r i) (gated : i.gated = true)
    (start : i.first = some first) :
    initialState g r = unused ∧ r.window_parked = false ∧
    opportunityCount g r i.gated i.stop i.first =
      RoceSpec.slots first.val i.stop.val (senderConfig r).pacingIntervalNs := by
  obtain ⟨clock, slots⟩ := entry.gated_clock gated start
  obtain ⟨_, _, _, _, _, _, _, _, clear, _⟩ := entry.pristine gated
  exact ⟨clock, clear, slots⟩

theorem Admitted.cover {replies : Nat} (entry : Admitted g r i)
    (hist : Timeline g r i bill) (feedback : bill.replies ≤ replies)
    (fits : let k := opportunityCount g r i.gated i.stop i.first
            k + RoceSpec.extra r.window_bytes.val r.pacer.total_bytes.val r.snd_una.val
              r.pacer.mtu_bytes.val k r.window_parked ≤ maxU64) :
    Funded (senderConfig r) (initialState g r) i.stop.val (i.first.map UScalar.val)
      (opportunityCount g r i.gated i.stop i.first) replies r.window_parked bill := by
  cases hist with
  | empty empty past =>
    obtain ⟨slots, booked⟩ := no_slots entry empty past
    rw [slots, empty]
    exact empty_cut _ _ _ _ _ _ booked.le rfl
  | running start on hist => exact entry.reserve on start hist feedback fits
  | waiting start gated =>
    obtain ⟨clock, clear, slots⟩ := gated_start entry gated start
    rw [clock, clear, slots, start, Option.map_some]
    exact waiting_release ..
  | release start gated time inside hist =>
    obtain ⟨clock, clear, slots⟩ := gated_start entry gated start
    obtain ⟨_, _, _, _, una, _⟩ := entry.pristine gated
    rw [clock, clear, slots, start, Option.map_some]
    simp only [slots, clear, una] at fits
    simp only [addUsage, Nat.zero_add] at feedback
    exact release_funded entry.state.period entry.state.mtu time inside hist feedback fits

end RoceProof
