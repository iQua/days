import Proof.Dispatch.Loaded
import Proof.Dispatch.PairSpares
import Proof.Dispatch.TcpTimeoutArm

/-! # The host timeout in the assembly

`retransmission` gives the arm for a run without Swift (`Loaded`): one body, `Timeout`,
for Go-back-N, selective repeat, HPCC and TCP. `Timing` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **What the host timeout still needs.** -/
structure Timing (r : Setting HeapT M A Y) : Prop where
  /-- With HPCC no host has selective records. -/
  apart : r.HPCC = true → r.net.host_states.val.any (·.roce_selective.isSome) = false
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  sprayer : Sprayer r.SPRAY r.net
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the host timeout**, for `Open.timeout`. -/
theorem retransmission (m : Machine r) {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) {t : Tables r.d r.image}
    (mapped : Mapped r t) (start : Loaded r) (o : Timing r) :
    Shares r choice .HostRetransmissionTimeout (Timeout r.image r.values.loaded) := by
  refine .of_arm ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)) (host_timeouts_lawful s)
    fun w run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes w.d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout r.HPCC r.SPRAY) := w.routed Into.timeout
  exact host_timeouts m.owned m.ids m.oracle m.distinct given.count calls (fun there _ _ => tokens there) o.apart listed given.steady any_spares
    o.sprayer (fun there => has_table (still there).form) given.one
    given.small (fun there => given.filled (still there))
    (fun there => mapped.sender listed (still there)) o.sized run w.buffer w.held w.rest

end DispatchProof.Assembly
