import Proof.Dispatch.FalconCapacity

/-! # The sender window across the loss scan

The scan selects a leaf of the current tree. It can neither visit a
waiting packet nor count a second loss at a place it just changed. -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {bound limit now x n count : U64} {s s' : falcon.FalconSender}

theorem Tracks.lose (h : Tracks w k) (finite : bound.val < never)
    (start : w.base.val ≤ x.val) (find : next_departed w x limit bound = ok (some n))
    {timeout : Bool} (loss : lose_packet w n timeout = ok (count, w')) :
    Tracks w' k ∧ w'.next = w.next ∧ w'.base.val ≤ n.val := by
  obtain ⟨v, b, ps, e, hold⟩ := h
  obtain ⟨u, like, shadow⟩ := reset hold
  have eq := e.trans like
  rw [eq.next_departed_eq] at find
  rw [eq.base, shadow.baseEq] at start
  have spec := next_departed_spec shadow x limit bound finite start
  simp only [find, WP.spec_ok] at spec
  obtain ⟨left, _, _, ⟨p, place, flight, _⟩, _⟩ := spec
  have fits : ∀ cause : Cause, (p.lose cause).timeouts < 2 ^ 32 ∧ (p.lose cause).early < 2 ^ 32 := by
    rw [List.getElem?_map] at place
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp place
    intro cause
    cases cause <;> simp [Packet.lose, unitCount]
  let cause : Cause := if timeout then .timeout else .early
  obtain ⟨⟨_, done⟩, step, _, good, _⟩ := success (lose_packet_spec shadow place flight cause n timeout
    (by cases timeout <;> rfl) (by omega) (fits cause))
  have next := eq.lose loss step
  refine ⟨⟨done, b, _, next, good⟩, UScalar.eq_of_val_eq ?_, ?_⟩
  · rw [next.next, eq.next, good.nextEq, shadow.nextEq, List.length_set]
  · rw [next.base, good.baseEq]; exact start.trans left

private def Recovered (k : Nat) (q : image.SwiftGenerator) (w : FalconWindow)
    (out : image.SwiftGenerator × FalconWindow × Bool) : Prop :=
  Capacity out.1 ∧ Tracks out.2.1 k ∧ out.1.max_cwnd_packets = q.max_cwnd_packets ∧ out.2.1.next = w.next

private theorem loss_scan (bound limit now : U64) (finite : bound.val < never) :
    ∀ q w b c x, Capacity q → Tracks w k → w.base.val ≤ x.val →
      Sizes.Holds (falcon.lose_loop bound q w b c limit now x) (Recovered k q w) := by
  refine falcon.lose_loop.fixpoint_induct bound limit now
    (fun loop => ∀ q w b c x, Capacity q → Tracks w k → w.base.val ≤ x.val →
      Sizes.Holds (loop q w b c x) (Recovered k q w)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih q w b c x cap tracks start
    refine Sizes.Holds.bind fun found find => ?_
    cases found with
    | none => exact Sizes.Holds.pure ⟨cap, tracks, rfl, rfl⟩
    | some psn =>
    cases c
    all_goals
      refine Sizes.Holds.bind fun lost took => Sizes.Holds.pair (Sizes.Holds.bind fun q' ctrl =>
        Sizes.Holds.bind fun next advance => ?_)
      obtain ⟨window, frontier, known⟩ := tracks.lose finite start find took
      obtain ⟨cap', mx⟩ := cap.lost ctrl
      have le : lost.2.base.val ≤ next.val := by rw [CardProof.more advance]; exact known.trans (Nat.le_add_right ..)
      unfold Recovered
      rw [← mx, ← frontier]
      exact ih _ _ _ _ _ cap' window le

theorem Bounded.lose (h : Bounded s k) (finite : bound.val < never) {c}
    (step : falcon.lose s c limit bound now = ok s') : Bounded s' k := by
  unfold falcon.lose at step
  split at step
  · cases same step; exact h
  obtain ⟨_, _, step⟩ := ran step
  split at step
  · cases same step; exact h
  obtain ⟨_, _, step⟩ := ran step
  split at step
  · cases same step; exact ⟨h.window, h.capacity, h.room, h.sent, h.packets⟩
  obtain ⟨⟨q, w, b⟩, scan, step⟩ := ran step
  cases same step
  obtain ⟨cap, tracks, maxEq, front⟩ := loss_scan _ _ _ finite _ _ _ _ _ h.capacity h.window le_rfl _ scan
  refine ⟨tracks, cap, ?_, ?_, h.packets⟩
  · change min _ (min q.max_cwnd_packets.val _) ≤ _
    change q.max_cwnd_packets = _ at maxEq
    rw [maxEq]; exact h.room
  · change w.next.val ≤ _
    change w.next = _ at front
    rw [front]; exact h.sent

theorem Bounded.overdue (h : Bounded s k) (finite : now.val < never) {c sent delay}
    (step : falcon.lose_overdue s c limit sent delay now = ok s') : Bounded s' k := by
  unfold falcon.lose_overdue at step
  split at step
  · obtain ⟨latest, sub, step⟩ := ran step
    obtain ⟨_, branch, step⟩ := ran step
    refine h.lose ?_ step
    have := CardProof.less sub
    split at branch <;> cases same branch <;> scalar_tac
  · cases same step; exact h

theorem finite_time (small : now.val ≤ SwiftSpec.maxSwiftTimeNs) : now.val < never :=
  lt_of_le_of_lt small (by decide)

theorem Bounded.timer (h : Bounded s k) (step : falcon.on_timer s now = ok s') : Bounded s' k := by
  unfold falcon.on_timer at step
  simp only [max_time, bind_ok] at step
  split at step
  · cases same step; exact h
  rename_i before
  have finite := finite_time (show now.val ≤ _ from Nat.le_of_not_lt before)
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨_, early, step⟩ := ran step
  obtain ⟨_, timed, step⟩ := ran step
  have after := (h.overdue finite early).overdue finite timed
  split at step
  · obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, probe, step⟩ := ran step
    cases same step
    have done := after.lose finite probe
    exact ⟨done.window, done.capacity, done.room, done.sent, done.packets⟩
  · cases same step; exact after

end DispatchProof.Window
