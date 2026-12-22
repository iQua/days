import Proof.Dispatch.Flat
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The pacing timer of a host in the assembly

`flat_pacing` gives the arm of `HostPacingTimer` for a run without spraying and Swift:
Go-back-N, selective repeat, HPCC, rate and DCQCN, compute intervals and the leads of stage
messages, in any mix that the validator accepts. `pacing_timer` is `Open.pacing`, for the runs
of the first theorem. `Clocking` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **The arm of the pacing timer**, for a run without spraying and Swift. `ways`: a stage message has
    a channel of its own, with the lead time of its sender. `timers`: the timer of a compute stage has
    0 bytes. `sized`: `fits` holds for each packet that the validator's channel check covers. -/
theorem flat_pacing {m : Machine r} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : Loaded r)
    (staffed : Staffed r.net) (flat : Flat r) (ways : Ways r.image r.course r.net) (timers : EmptyTimers r.net)
    (sized : ∀ t, Edges.Fits r.net t → r.fits t) :
    Proves m choice .HostPacingTimer (Queues r.image (Paces r.HPCC r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (pacing_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes r.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer r.HPCC r.SPRAY) := Into.pacing m.enters
  rw [flat.spray] at calls
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [flat.spray]
  rw [facts] at run
  exact pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small calls flat.apart
    (fun there => flat.tabled (still there)) (fun there _ _ => tokens there)
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2) given.steady
    staffed ways
    (fun there => mapped.opener listed (still there)) (fun there => given.filled (still there)) (OneSender.single given.one) timers sized run m.buffer rfl rfl

/-- **What the pacing timer still needs.** `plain` says for which runs the arm is proved. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  plain : First r
  /-- A stage message has a channel of its own, with the lead time of its sender. -/
  ways : Ways r.image r.course r.net
  /-- The timer of a compute stage has 0 bytes. -/
  timers : EmptyTimers r.net
  /-- `fits` holds for each packet that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the pacing timer**, for `Open`. -/
theorem pacing_timer {m : Machine r} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : r.Tokens)
    (staffed : Staffed r.net) (o : Clocking r) :
    Proves m choice .HostPacingTimer (Queues r.image (Paces r.HPCC r.image r.values.timed)) :=
  flat_pacing s given listed mapped start.loaded staffed o.plain.flat o.ways o.timers o.sized

end DispatchProof.Assembly
