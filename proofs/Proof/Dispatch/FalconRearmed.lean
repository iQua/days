import Proof.Dispatch.FalconDueBy
import Proof.Dispatch.FalconDeadline

/-! # Replacing the deadline when sending a Falcon frame

An earlier in-flight departure is still present, and sending only
restarts the probe interval. Thus if the old deadline was in range,
there is still a finite deadline, though possibly beyond the stop. -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

open HostArm (Deadline clamped)

variable {s s' : falcon.FalconSender} {now old : U64} {stop k : Nat}
  {timer : Option U64}

theorem Transmitted.flying (tr : Transmitted s s' now) (bounded : Bounded s' k)
    (before : FlyingBy s stop) : FlyingBy s' (now.val + stop) := by
  obtain ⟨e, check, lt, byTime⟩ := before
  obtain ⟨v, b, ps, eq, inv⟩ := bounded.window
  obtain ⟨n, raw, _⟩ := success (earliest_departure_spec inv)
  rw [← eq.earliest] at raw
  have le := tr.leaves.minimum _ _ check raw
  refine ⟨n, raw, lt_of_le_of_lt le lt, ?_⟩
  rcases byTime with rto | ⟨limit, sent, c, below, covered, late⟩
  · left; rw [tr.rto]; omega
  right
  have h : b < s.rack_limit.val := by rw [← inv.baseEq, ← eq.base, tr.leaves.base]; exact limit
  obtain ⟨t, first, _⟩ := success (earliest_departure_below_spec inv s.rack_limit h)
  rw [← eq.below] at first
  have left := tr.leaves.covered _ _ _ limit below first
  unfold RackBy
  rw [tr.leaves.base, tr.limit, tr.sent, tr.delay]
  exact ⟨limit, le.trans sent, t, first, left.trans covered, by omega⟩

theorem Transmitted.pending (tr : Transmitted s s' now) (bounded : Bounded s' k)
    (small : stop ≤ SwiftSpec.maxSwiftTimeNs)
    (was : Deadline s (some old) now.val stop) (after : Deadline s' timer now.val stop) :
    ∃ due, falcon.due_ns s' = ok (some due) := by
  have live := was.named
  obtain ⟨d, ask, arm⟩ := was
  have prev : By d stop := by
    cases d with
    | none => cases arm
    | some d =>
      simp only [clamped, Option.map_some, Option.filter] at arm
      split at arm
      · rename_i within
        exact ⟨d, rfl, le_of_max_le_right (of_decide_eq_true within)⟩
      · cases arm
  have finite : now.val + stop < never := by
    unfold SwiftSpec.maxSwiftTimeNs at small
    unfold never
    omega
  obtain ⟨ok', why⟩ := (due_by (by omega) ask).mp prev
  obtain ⟨a, step, _⟩ := after
  have next : By a (now.val + stop) := by
    refine (due_by finite step).mpr ⟨tr.failed.trans ok', ?_⟩
    rcases why with flies | ⟨mode, sample, _, outstanding, due⟩
    · exact .inl (tr.flying bounded flies)
    right
    unfold ProbeBy
    rw [tr.mode, tr.sample, tr.leaves.base, tr.activity, tr.pto]
    exact ⟨mode, sample, tr.probe, lt_of_lt_of_le outstanding tr.leaves.next, by omega⟩
  obtain ⟨due, rfl, _⟩ := next
  exact ⟨due, step⟩

theorem Transmitted.rearmed (tr : Transmitted s s' now) (bounded : Bounded s' k)
    (small : stop ≤ SwiftSpec.maxSwiftTimeNs)
    (was : Deadline s (some old) now.val stop) (after : Deadline s' timer now.val stop)
    (later : ∀ t, timer = some t → now.val < t.val) (changed : some old ≠ timer) :
    ∃ due, falcon.due_ns s' = ok (some due) ∧ now.val < due.val ∧ due.val ≠ old.val ∧
      timer = if due.val ≤ stop then some due else none := by
  obtain ⟨due, raw⟩ := tr.pending bounded small was after
  refine ⟨due, raw, ?_⟩
  have live := was.named
  obtain ⟨_, ask, arm⟩ := after
  cases same (ask.symm.trans raw)
  simp only [clamped, Option.map_some, Option.filter] at arm
  split at arm
  · rename_i within
    have limit := of_decide_eq_true within
    obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.mp (show timer ≠ none by intro e; cases e; cases arm)
    have eq : t.val = max now.val due.val := Option.some.inj arm
    have strict := later t rfl
    have te : t = due := UScalar.eq_of_val_eq (by omega)
    subst t
    exact ⟨strict, fun h => changed (congrArg some (UScalar.eq_of_val_eq h.symm)), (ite_eq_left (by omega)).symm⟩
  · rename_i late
    have limit : ¬max now.val due.val ≤ stop := fun h => late (decide_eq_true h)
    have past : ¬due.val ≤ stop := by omega
    cases timer with
    | none => exact ⟨by omega, by omega, (ite_eq_right past).symm⟩
    | some _ => cases arm

end DispatchProof.Window
