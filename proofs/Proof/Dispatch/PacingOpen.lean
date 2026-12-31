import Proof.Dispatch.Loaded
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The pacing timer of a host in the assembly

`pacing_timer` gives the arm of `HostPacingTimer` for a run without Swift (`Loaded`):
Go-back-N, selective repeat, HPCC, compute intervals and the leads of stage
messages, in any mix that the validator accepts. `Clocking` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **What the pacing timer still needs.** `sprayer` has no case in a run without spraying. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  sprayer : Sprayer r.SPRAY r.net
  /-- A stage message has a channel of its own, with the lead time of its sender. -/
  ways : Ways r.image r.course r.net
  /-- The timer of a compute stage has 0 bytes. -/
  timers : EmptyTimers r.net
  /-- The packets of BBR's departure events belong to the senders of their flows. -/
  departing : Departing r.image r.net r.values.loaded r.values.identity
  /-- `fits` holds for each packet that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the pacing timer**, for `Open.pacing`. -/
theorem pacing_timer (m : Machine r) {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : Loaded r)
    (staffed : Staffed r.net) (o : Clocking r) :
    Shares r choice .HostPacingTimer (Pacing r.image r.values.loaded r.values.timed) := by
  refine .of_arm ((Retimes.protocol m.ids m.oracle).split ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle))) (pacing_lawful s) fun w run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes w.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer r.SPRAY) := w.routed Into.pacing
  exact pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small calls start.ordinary.senders
    (fun there _ _ => tokens there) o.departing mapped.away o.sprayer
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2)
    given.steady
    staffed o.ways
    (fun there => mapped.opener listed (still there)) (fun there => mapped.sender listed (still there)) (fun there => given.filled (still there)) given.one o.timers o.sized run w.buffer w.held w.rest

end DispatchProof.Assembly
