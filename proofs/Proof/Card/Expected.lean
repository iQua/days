import Proof.Card.Call
import Proof.Card.Decide

/-!
# The tick that a sender expects

A sender has at most one tick on its way. `host::pair::expected` refuses every other one.
-/

namespace CardProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image

variable {g : FlowGeneratorState}

/-- The event is the tick that the sender has set. -/
structure Due (context : scalar.host.pair.Context) (g : FlowGeneratorState) (armed : Bool) (token : PayloadId) : Prop where
  armed : armed = true
  token : token = context.parent.payload
  time : g.next_emission.departure_time_ns = context.parent.key.time_ns

/-- `host::pair::expected` -/
theorem expected_spec {context : scalar.host.pair.Context} {armed : Bool} {token : PayloadId}
    (run : scalar.host.pair.expected context g armed token = ok (.Ok ())) : Due context g armed token := by
  unfold scalar.host.pair.expected at run
  have never : ∀ e, scalar.host.pair.Context.unexpected context >>= (fun ee => ok (core.result.Result.Err ee)) ≠
      (ok (core.result.Result.Ok e) : Result (core.result.Result Unit scalar.ExecutionError)) := by
    intro e h
    obtain ⟨_, _, h⟩ := ran h
    cases CardProof.same h
  split at run
  · rename_i on
    simp only [PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, bind_ok] at run
    split at run
    · rename_i same
      split at run
      · rename_i time
        exact ⟨on, by simpa using same, time⟩
      · exact absurd run (never _)
    · exact absurd run (never _)
  · exact absurd run (never _)

end CardProof
