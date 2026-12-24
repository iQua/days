import Proof.Card.Turn
import Proof.Time.Funs

/-!
# The Rust function that decides what a sender does next

All four RoCE senders call `card::decide` after their frame, their tick, a reply and a timeout. It is `Pacer.next`.
-/

open Aeneas Aeneas.Std Result
open LeanGuard.Days.Turn RustTime RustTime.days_executor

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

/-- **`card::decide` is `Pacer.next`.** `was` says that the retries were used up before the step, and then they still are.
`live` is about a sender that is not at its end. It holds after `card::release`, and it holds if the sender was `Kept` and
was not at its end before (`Kept.live`). -/
theorem decide_spec {T : Type _} {inst : core.ops.function.FnOnce T Unit (Option U64)} {flow : event.FlowId}
    {next next' : image.ScheduledEmission} {armed armed' : Bool} {need : scalar.card.Need} {turn : T}
    {latest byNs stop : U64} {tick : Option U64} {t : Nat} {was : Bool}
    (sticks : was = true → need = .Exhausted)
    (live : need = .Rest ∨ need = .Send → next.status ≠ .Finished ∧ (armed = true → next.status = .Scheduled))
    (at_ : need = .Send → ∀ o, inst.call_once turn () = ok (some o) → o.val = t)
    (run : scalar.card.decide inst flow next armed need turn latest byNs stop = ok (.Ok tick, next', armed')) :
    pacerOf (needOf need = .exhausted) next' armed' =
        (pacerOf was next armed).next (needOf need) t (min t latest.val) byNs.val stop.val ∧
      Kept (needOf need) next' armed' ∧
      tick.map (·.val) = (pacerOf was next armed).scheduled (pacerOf (needOf need = .exhausted) next' armed') ∧
      next'.payload = next.payload := by
  obtain ⟨status, departure, payload⟩ := next
  unfold scalar.card.decide at run
  cases need <;> cases armed <;> cases was <;> cases status <;> simp_all [needOf, pacerOf]
  all_goals trace_state

end CardProof
