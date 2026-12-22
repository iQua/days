import Proof.Dispatch.Flat
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The pacing timer of a host in the assembly

`pacing_timer` gives the arm of `HostPacingTimer` for a run without spraying and Swift:
Go-back-N, selective repeat, HPCC, rate and DCQCN, compute intervals and the leads of stage
messages, in any mix that the validator accepts. `Clocking` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **What the pacing timer still needs.** `swift` is the limit of the arm. The five fields about spraying have no
    case in a run without it. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  swift : Swiftless r.net
  /-- With HPCC no host has selective records. -/
  apart : r.HPCC = true → r.net.host_states.val.any (·.roce_selective.isSome) = false
  separate : r.HPCC = true → r.SPRAY = false
  /-- A Go-back-N sender has no sprayed flow. -/
  recovers : r.SPRAY = true → Recovers r.net
  lane : r.SPRAY = true → ∀ s ∈ r.net.host_states.val, NoTcpStage s
  moded : r.SPRAY = true → r.net.spray.isSome = true
  charted : r.SPRAY = true → ∀ plan, r.net.spray = some plan → Charted plan
  /-- A stage message has a channel of its own, with the lead time of its sender. -/
  ways : Ways r.image r.course r.net
  /-- The timer of a compute stage has 0 bytes. -/
  timers : EmptyTimers r.net
  /-- `fits` holds for each packet that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the pacing timer**, for `Open.pacing`. -/
theorem pacing_timer {m : Machine r} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : Loaded r)
    (staffed : Staffed r.net) (o : Clocking r) :
    Proves m choice .HostPacingTimer (Queues r.image (Paces r.HPCC r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (pacing_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes r.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer r.HPCC r.SPRAY) := Into.pacing m.enters
  have lane : r.SPRAY = false ∨ ∀ s ∈ r.net.host_states.val, NoTcpStage s := by
    cases is : r.SPRAY with
    | false => exact .inl rfl
    | true => exact .inr (o.lane is)
  exact spray_pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small calls o.apart
    (fun there => of_tabled ((still there).form o.swift)) (fun there _ _ => tokens there)
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2)
    o.separate o.recovers lane o.moded o.charted given.steady
    staffed o.ways
    (fun there => mapped.opener listed (still there)) (fun there => given.filled (still there)) given.one o.timers o.sized run m.buffer rfl rfl

end DispatchProof.Assembly
