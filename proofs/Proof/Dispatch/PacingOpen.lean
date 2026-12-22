import Proof.Dispatch.Mapped
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The pacing timer of a host in the assembly

`pacing_timer` gives the arm of `HostPacingTimer` for a run without HPCC, spraying and Swift:
Go-back-N, selective repeat, rate and DCQCN, compute intervals and the leads of stage
messages, in any mix. `Clocking` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **What the pacing timer still needs.** `plain` says for which runs the arm is proved. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  plain : First r
  /-- A stage message has a channel of its own, with the lead time of its sender. -/
  ways : Ways r.image r.course r.net
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostPacingTimer a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t

/-- **The arm of the pacing timer**, for `Open`. -/
theorem pacing_timer {m : Machine r} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : r.Tokens)
    (staffed : Staffed r.net) (o : Clocking r) : Proves m choice .HostPacingTimer (Queues r.image (Paces r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (pacing_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => mapped.token start run there (p := p)
  have calls : Routes r.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer r.HPCC r.SPRAY) := Into.pacing m.enters
  rw [o.plain.hpcc, o.plain.spray] at calls
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run sized
  exact pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small calls
    (fun there => o.plain.tabled (still there)) (fun there _ _ => tokens there)
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2) given.steady
    staffed o.ways
    (fun there => mapped.opener listed (still there)) (fun there => given.filled (still there)) sized run m.buffer rfl rfl

end DispatchProof.Assembly
