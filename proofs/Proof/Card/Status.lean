import Proof.Card.Decide

/-!
# What the validator checks about a sender and its card

An image is refused unless the status of each sender that has started says what the sender does next. So `Kept` holds of
every sender in the first state of a run.
-/

namespace CardProof

open Aeneas Aeneas.Std Result RustTime
open LeanGuard.Days.Turn

/-- **`validate::card::status` gives `Kept`.** A stopped sender has its next turn after the end of the run. -/
theorem status_spec {next : image.ScheduledEmission} {armed : Bool} {need : scalar.card.Need} {stop : U64}
    (run : validate.card.status next armed need stop = ok (.Ok ())) :
    Kept (needOf need) next armed ∧
      ∀ t, pacerOf (needOf need = .exhausted) next armed = .stopped t → stop.val < t := by
  unfold validate.card.status at run
  cases status : next.status <;> cases need <;> cases armed <;>
    simp [status, status_eq, statusOf] at run <;>
    refine ⟨⟨by simp [pacerOf, status, statusOf, needOf, Pacer.status], by simp [pacerOf, status, needOf, Pacer.Fits]⟩, ?_⟩ <;>
    simp [pacerOf, status, needOf]
  all_goals exact run

end CardProof
