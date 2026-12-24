import Proof.Card.Turn
import Proof.Time.Funs

/-!
# The Rust function that decides what a sender does next

All four RoCE senders call `card::decide` after their frame, their tick, a reply and a timeout. It is `Pacer.next`.
-/

open Aeneas Aeneas.Std Result RustTime
open LeanGuard.Days.Turn

namespace CardProof

def needOf : scalar.card.Need → Need
  | .Finished => .finished
  | .Exhausted => .exhausted
  | .Rest => .rest
  | .Send => .send

def statusOf : image.GeneratorStatus → Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

/-- The pacer that the fields of a Rust sender show. `exhausted` says that the retries are used up: such a sender has the
status `Stopped` too, but no turn. -/
def pacerOf (exhausted : Bool) (next : image.ScheduledEmission) (armed : Bool) : Pacer :=
  if armed then .armed next.departure_time_ns.val
  else match next.status with
    | .Scheduled => .waiting
    | .Stopped => if exhausted then .resting else .stopped next.departure_time_ns.val
    | .Blocked | .Finished => .resting

/-- Between two steps of a sender, its status and its tick say the same about its need. -/
structure Kept (need : Need) (next : image.ScheduledEmission) (armed : Bool) : Prop where
  status : statusOf next.status = (pacerOf (need = .exhausted) next armed).status need
  fits : (pacerOf (need = .exhausted) next armed).Fits need

theorem statusOf_inj {a b : image.GeneratorStatus} : statusOf a = statusOf b ↔ a = b := by
  cases a <;> cases b <;> simp [statusOf]

theorem status_eq (a b : image.GeneratorStatus) :
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq a b = ok (decide (statusOf a = statusOf b)) := by
  cases a <;> cases b <;> rfl

theorem status_ne (a b : image.GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus a b =
      ok (decide (statusOf a ≠ statusOf b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, status_eq]

/-- A sender that is not at its end shows by its status what its pacer does. -/
theorem Kept.live {need : Need} {next : image.ScheduledEmission} {armed : Bool} (kept : Kept need next armed)
    (more : need = .rest ∨ need = .send) :
    next.status ≠ .Finished ∧ (armed = true → next.status = .Scheduled) := by
  have h := kept.status
  rcases more with rfl | rfl <;> cases armed <;> cases hs : next.status <;>
    simp_all [pacerOf, statusOf, Pacer.status]

/-- The time that the generator shows: the tick or the stopped tick, or `old` for a sender without one. -/
def _root_.LeanGuard.Days.Turn.Pacer.departure (old : Nat) : Pacer → Nat
  | .armed t | .stopped t => t
  | .waiting | .resting => old

/-- What `card::decide` leaves behind: the pacer of the specification, with `need`, a turn at `t`, and a new tick at `k`. `was`
says that the retries were used up before the step. -/
structure Decided (need : Need) (was : Bool) (t k by_ stop : Nat) (next : image.ScheduledEmission) (armed : Bool)
    (tick : Option U64) (next' : image.ScheduledEmission) (armed' : Bool) : Prop where
  pacer : pacerOf (need = .exhausted) next' armed' = (pacerOf was next armed).next need t k by_ stop
  kept : Kept need next' armed'
  tick : tick.map (·.val) = (pacerOf was next armed).scheduled (pacerOf (need = .exhausted) next' armed')
  payload : next'.payload = next.payload
  departure : next'.departure_time_ns.val =
    (pacerOf (need = .exhausted) next' armed').departure next.departure_time_ns.val

section
variable {T : Type _} {inst : core.ops.function.FnOnce T Unit (Option U64)} {flow : event.FlowId}
  {next next' : image.ScheduledEmission} {armed armed' : Bool} {turn : T} {latest byNs stop : U64} {tick : Option U64}
  {t k : Nat} {was : Bool}

private theorem decide_finished
    (run : scalar.card.decide inst flow next armed .Finished turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided .finished was t k byNs.val stop.val next armed tick next' armed' := by
  obtain ⟨status, departure, payload⟩ := next
  simp only [scalar.card.decide, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  refine ⟨?_, ⟨?_, ?_⟩, ?_, rfl, ?_⟩ <;> cases was <;> cases armed <;> cases status <;>
    simp_all [pacerOf, statusOf, Pacer.next, Pacer.status, Pacer.Fits, Pacer.scheduled, Pacer.due, Pacer.departure]

private theorem decide_exhausted
    (run : scalar.card.decide inst flow next armed .Exhausted turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided .exhausted was t k byNs.val stop.val next armed tick next' armed' := by
  obtain ⟨status, departure, payload⟩ := next
  simp only [scalar.card.decide, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  refine ⟨?_, ⟨?_, ?_⟩, ?_, rfl, ?_⟩ <;> cases was <;> cases armed <;> cases status <;>
    simp_all [pacerOf, statusOf, Pacer.next, Pacer.status, Pacer.Fits, Pacer.scheduled, Pacer.due, Pacer.departure]

private theorem decide_rest (live : next.status ≠ .Finished ∧ (armed = true → next.status = .Scheduled))
    (run : scalar.card.decide inst flow next armed .Rest turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided .rest false t k byNs.val stop.val next armed tick next' armed' := by
  obtain ⟨status, departure, payload⟩ := next
  simp only [scalar.card.decide, status_ne, bind_ok] at run
  cases armed <;> cases status <;> simp [statusOf] at live run <;> obtain ⟨rfl, rfl, rfl⟩ := run <;>
    exact ⟨by simp [pacerOf, Pacer.next], ⟨by simp [pacerOf, statusOf, Pacer.status], by simp [pacerOf, Pacer.Fits]⟩,
      by simp [pacerOf, Pacer.scheduled, Pacer.due], rfl, by simp [pacerOf, Pacer.departure]⟩

/-- A sender that waits, has a tick, or is stopped stays as it is. -/
private theorem decide_stays (live : next.status ≠ .Finished ∧ (armed = true → next.status = .Scheduled))
    (busy : next.status ≠ .Blocked)
    (run : scalar.card.decide inst flow next armed .Send turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided .send false t k byNs.val stop.val next armed tick next' armed' := by
  obtain ⟨status, departure, payload⟩ := next
  simp only [scalar.card.decide, status_ne, bind_ok] at run
  cases armed <;> cases status <;> simp [statusOf] at live busy run <;> obtain ⟨rfl, rfl, rfl⟩ := run <;>
    exact ⟨by simp [pacerOf, Pacer.next], ⟨by simp [pacerOf, statusOf, Pacer.status], by simp [pacerOf, Pacer.Fits]⟩,
      by simp [pacerOf, Pacer.scheduled, Pacer.due], rfl, by simp [pacerOf, Pacer.departure]⟩

/-- A sender that rested looks at its turn. -/
private theorem decide_looks (rests : next.status = .Blocked) (off : armed = false)
    (at_ : ∀ o, inst.call_once turn () = ok (some o) → o.val = t ∧ min o.val latest.val = k)
    (run : scalar.card.decide inst flow next armed .Send turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided .send false t k byNs.val stop.val next armed tick next' armed' := by
  obtain ⟨status, departure, payload⟩ := next
  obtain rfl : status = .Blocked := rests
  subst off
  have was : pacerOf false ⟨.Blocked, departure, payload⟩ false = .resting := by simp [pacerOf]
  simp only [scalar.card.decide, status_ne, bind_ok, statusOf, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ite_false] at run
  cases call : inst.call_once turn () with
  | vis => simp [call] at run
  | div => simp [call] at run
  | ret o =>
    cases o with
    | none => simp [call] at run
    | some o =>
      obtain ⟨rfl, rfl⟩ := at_ o call
      have least : (core.cmp.impls.OrdU64.min o latest).val = min o.val latest.val := by
        simp [core.cmp.impls.OrdU64.min_val]
      simp only [call, bind_ok, lift] at run
      split at run
      · rename_i now
        have now : o.val ≤ byNs.val := now
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact ⟨by simp [pacerOf, Pacer.next, schedule, now], ⟨by simp [pacerOf, statusOf, Pacer.status],
          by simp [pacerOf, Pacer.Fits]⟩, by simp [pacerOf, Pacer.scheduled, Pacer.due], rfl, by simp [pacerOf, Pacer.departure]⟩
      · rename_i later
        have later : ¬ o.val ≤ byNs.val := later
        split at run
        · rename_i beyond
          have beyond : ¬ min o.val latest.val ≤ stop.val := by rw [← least]; exact Nat.not_le.mpr beyond
          simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
          obtain ⟨rfl, rfl, rfl⟩ := run
          refine ⟨?_, ⟨by simp [pacerOf, statusOf, Pacer.status], by simp [pacerOf, Pacer.Fits]⟩,
            by simp [pacerOf, Pacer.scheduled, Pacer.due], rfl, by simp [pacerOf, Pacer.departure]⟩
          rw [was]
          simp only [pacerOf, Pacer.next, schedule, later, beyond, least, ite_false, ite_true, reduceCtorEq, decide_false,
            Bool.false_eq_true]
        · rename_i within
          have within : min o.val latest.val ≤ stop.val := by rw [← least]; exact Nat.not_lt.mp within
          simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
          obtain ⟨rfl, rfl, rfl⟩ := run
          refine ⟨?_, ⟨by simp [pacerOf, statusOf, Pacer.status], by simp [pacerOf, Pacer.Fits]⟩,
            by simp [pacerOf, Pacer.scheduled, Pacer.due], rfl, by simp [pacerOf, Pacer.departure]⟩
          rw [was]
          simp only [pacerOf, Pacer.next, schedule, later, within, least, ite_false, ite_true]

/-- **`card::decide` is `Pacer.next`.** The tick comes at the turn, or at `latest` if that is earlier. If the retries were used up before the step, they still are (`sticks`). `live` is about
a sender that is not at its end. It holds after `card::release`, and it holds if the sender was `Kept` and was not at its end
before (`Kept.live`). -/
theorem decide_spec {need : scalar.card.Need} (sticks : was = true → need = .Exhausted)
    (live : need = .Rest ∨ need = .Send → next.status ≠ .Finished ∧ (armed = true → next.status = .Scheduled))
    (at_ : need = .Send → ∀ o, inst.call_once turn () = ok (some o) → o.val = t ∧ min o.val latest.val = k)
    (run : scalar.card.decide inst flow next armed need turn latest byNs stop = ok (.Ok tick, next', armed')) :
    Decided (needOf need) was t k byNs.val stop.val next armed tick next' armed' := by
  cases need with
  | Finished => exact decide_finished run
  | Exhausted => exact decide_exhausted run
  | Rest =>
    obtain rfl : was = false := by cases was <;> simp_all
    exact decide_rest (live (.inl rfl)) run
  | Send =>
    obtain rfl : was = false := by cases was <;> simp_all
    by_cases rests : next.status = .Blocked
    · exact decide_looks rests (by cases armed <;> simp_all) (at_ rfl) run
    · exact decide_stays (live (.inr rfl)) rests run

end

/-- `card::release`, before a sender looks again after its tick or its frame: it has no tick and does not wait. -/
theorem release_spec {next next' : image.ScheduledEmission} {armed armed' : Bool}
    (run : scalar.card.release next armed = ok (next', armed')) :
    armed' = false ∧ next' = { next with status := .Blocked } ∧ pacerOf false next' armed' = .resting := by
  simp only [scalar.card.release, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨rfl, rfl, by simp [pacerOf]⟩

end CardProof
