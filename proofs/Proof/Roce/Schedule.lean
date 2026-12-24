import Proof.Card.Status
import Proof.Roce.State
import Proof.Roce.Ticks

/-!
# The timers of a sender in the first state of a run

The validator counts the pending events of each sender. A sender has one pending tick if its pacer is armed, and none
otherwise. It has one pending timeout, at its deadline, while bytes are on their way and the timeout is on.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran same needOf pacerOf Kept)

/-- **`validate::qp::schedule`.** The sender has one pending tick exactly if its pacer is armed. If it has started, its status
says what it does next. -/
theorem schedule_spec {g : FlowGeneratorState} {armed gated : Bool} {n : scalar.card.Need} {ticks : Usize} {stop : U64}
    (run : qp.schedule g armed n gated ticks stop = ok (.Ok ())) :
    ticks.val = armed.toNat ∧ (gated = false → Kept (needOf n) g.next_emission armed ∧
      ∀ t, pacerOf (needOf n = .exhausted) g.next_emission armed = .stopped t → stop.val < t) := by
  unfold qp.schedule at run
  simp only [lift, bind_ok, rejectL, bne_iff_ne, ne_eq, not_not] at run
  obtain ⟨count, run⟩ := run
  refine ⟨by rw [count]; cases armed <;> rfl, fun off => ?_⟩
  simp only [off, Bool.false_eq_true, ite_false] at run
  obtain ⟨res, status, run⟩ := ran run
  cases res with
  | Ok _ => exact CardProof.status_spec status
  | Err e => simp at run

theorem timeout_inventory {T : Type} (f : core.ops.function.FnOnce T Unit U64)
    (r : RoceGenerator) (high count : U64) (arg : T) (atTime : U64)
    (readAt : f.call_once arg () = ok atTime) (order : r.snd_una.val ≤ high.val) :
    qp.timeout f r high count arg = ok (.Ok ()) ↔
      RoceSpec.timerInventory r.rto_ns.val (high.val - r.snd_una.val) r.rto_deadline_ns.val
        count.val atTime.val = true := by
  simp only [qp.timeout, readAt, bind_ok, UScalar.eq_equiv, RoceSpec.timerInventory,
    bne_iff_ne, show (0#u64).val = 0 by rfl]
  split_ifs <;> simp_all <;> omega

/-- The frames that the validator reserves counters for: one for each interval of the pacer from the next tick to the end of
the run, or from the first event if the sender has no tick. -/
def reserved (next : ScheduledEmission) (armed : Bool) (first : Option Nat) (interval stop : Nat) : Nat :=
  if armed then RoceSpec.slots next.departure_time_ns.val stop interval
  else match first, next.status with
    | some t, .Scheduled | some t, .Blocked => RoceSpec.slots t stop interval
    | _, _ => 0

theorem frames_spec (next : ScheduledEmission) (armed : Bool) (first : Option U64) (interval stop : U64) :
    ∃ n, card.frames next armed first interval stop = ok n ∧
      n.val = reserved next armed (first.map (·.val)) interval.val stop.val := by
  unfold card.frames reserved
  cases armed
  · cases first with
    | none => exact ⟨0#u128, by simp, rfl⟩
    | some t =>
      obtain ⟨n, run, value⟩ := ticks_from_refines t stop interval
      rw [count_slots] at value
      cases next.status <;> simp [run, value]
  · obtain ⟨n, run, value⟩ := ticks_from_refines next.departure_time_ns stop interval
    exact ⟨n, by simpa using run, by rw [value, count_slots]; rfl⟩

theorem opportunities_spec {g : FlowGeneratorState} {r : RoceGenerator} {stop k : U64} {first : Option U64}
    (run : qp.opportunities g r stop first = ok (.Ok k)) :
    k.val = reserved g.next_emission r.pacer_armed (first.map (·.val)) r.pacer.pacing_interval_ns.val stop.val := by
  obtain ⟨n, frames, value⟩ := frames_spec g.next_emission r.pacer_armed first r.pacer.pacing_interval_ns stop
  simp only [qp.opportunities, frames, bind_ok, U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from] at run
  rw [← value]
  split at run
  · simp at run
  · rename_i small
    simp only [lift, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at run
    rw [← run]
    have : n.val ≤ 18446744073709551615 := by simpa using small
    simp [UScalar.cast_val_eq, UScalarTy.numBits]
    omega

end RoceProof
