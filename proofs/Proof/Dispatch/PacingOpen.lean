import Proof.Dispatch.Loaded
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The pacing timer of a host in the assembly

`pacing_timer` gives the arm of `HostPacingTimer` for a run without Swift (`Loaded`):
Go-back-N, selective repeat, HPCC, rate and DCQCN, compute intervals and the leads of stage
messages, in any mix that the validator accepts. `Clocking` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **What the pacing timer still needs.** `alone`, `recovers` and
    `sprayer` have no case in a run without spraying. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  /-- With HPCC no host has selective records. -/
  apart : r.HPCC = true → r.net.host_states.val.any (·.roce_selective.isSome) = false
  alone : r.HPCC = true → r.SPRAY = false
  /-- A Go-back-N sender has no sprayed flow. -/
  recovers : r.SPRAY = true → Recovers r.net
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  sprayer : Sprayer r.SPRAY r.net
  /-- A stage message has a channel of its own, with the lead time of its sender. -/
  ways : Ways r.image r.course r.net
  /-- The timer of a compute stage has 0 bytes. -/
  timers : EmptyTimers r.net
  /-- `fits` holds for each packet that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the pacing timer**, for `Open.pacing`. -/
theorem pacing_timer (m : Machine r) {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : Loaded r)
    (staffed : Staffed r.net) (o : Clocking r) :
    Shares r choice .HostPacingTimer (Queues r.image (Paces r.HPCC r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (pacing_lawful s) fun w run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes w.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer r.HPCC r.SPRAY) := w.routed Into.pacing
  exact spray_pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small calls o.apart
    (fun there => has_table (still there).form) (fun there _ _ _ _ => tokens there)
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2)
    o.alone o.recovers o.sprayer.on o.sprayer.charted given.steady
    staffed o.ways
    (fun there => mapped.opener listed (still there)) (fun there => given.filled (still there)) given.one o.timers o.sized run w.buffer w.held w.rest

end DispatchProof.Assembly
