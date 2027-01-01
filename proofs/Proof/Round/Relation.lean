import Proof.Horizon.Rounds
import Proof.Round.Whole

/-! # The rounds of the multicore engine, as a relation

In a round, `next_horizon` returns a horizon from the least times that the workers report. The worker of each LP handles its events before the
horizon, and then the workers merge all messages of the round. `Rounds` says this with the shipped rule for the horizon, and with `Turns` and
`Merge` for the code of a worker. The files about the threads derive it, and [Rounds.lean](Rounds.lean) says what follows from it. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open HorizonProof (Reports)
open Model

/-! ## The loop -/

section
variable (m : Mark) (HPCC S : Bool) (nodes : List Node)

open Classical in
/-- **The workers merge these messages**: some messages for one LP, then more, until none is left. -/
inductive Merged : List Mail → (Node → Seat) → (Node → Seat) → Prop
  | done {x} : Merged [] x x
  | more {flight fs rest n x y z} (split : flight.Perm (fs ++ rest)) (member : n ∈ nodes) (own : ∀ f ∈ fs, f.event.target = n.id) (merge : Merge m n fs (x n) y)
      (tail : Merged rest (Function.update x n y) z) : Merged flight x z

/-- **The rounds of the multicore engine**, from the workers `x` to the workers at the end. `delay` is the least delay of a channel, and `stop` is one
    after the stop time. Each round starts with the reports of the workers and with the horizon that `next_horizon` returns for them. -/
inductive Rounds (pin : Node → Nat → Prop) (delay : Option U64) (stop : U128) : (Node → Seat) → (Node → Seat) → Prop
  | over {x} {minima : Slice (Option U64)} (reports : Reports minima.val (nodes.flatMap fun n => (x n).events)) (told : cpu.next_horizon minima delay stop = ok none) :
      Rounds pin delay stop x x
  | round {x y z w} {minima : Slice (Option U64)} {PORTS : Bool} {first : U64} {horizon : U128} {fs : Node → List Mail}
      (reports : Reports minima.val (nodes.flatMap fun n => (x n).events)) (told : cpu.next_horizon minima delay stop = ok (some (first, horizon)))
      (chosen : ∀ n ∈ nodes, workerPorts (x n).state.image = ok PORTS)
      (turns : ∀ n ∈ nodes, Turns m HPCC S (flag HPCC (x n).state) PORTS horizon.val (pin n) n (x n) (fs n) (y n)) (merged : Merged m nodes (nodes.flatMap fs) y z)
      (rest : Rounds pin delay stop z w) : Rounds pin delay stop x w

end

end RoundProof
