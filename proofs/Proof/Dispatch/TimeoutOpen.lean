import Proof.Dispatch.Flat
import Proof.Dispatch.PairSpares
import Proof.Dispatch.TcpTimeoutArm

/-! # The host timeout in the assembly

`flat_retransmission` gives the arm for a run without spraying and Swift: one body, `Timeout`,
for Go-back-N, selective repeat, HPCC and TCP. `retransmission` is `Open.timeout`, for the runs
of the first theorem. `Timing` lists what it still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **The arm of the host timeout**, for a run without spraying and Swift. -/
theorem flat_retransmission {m : Machine r} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) {t : Tables r.d r.image}
    (mapped : Mapped r t) (start : Loaded r) (flat : Flat r) (sized : ∀ t, Edges.Fits r.net t → r.fits t) :
    Proves m choice .HostRetransmissionTimeout (Timeout r.image) := by
  refine .of_arm ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)) (host_timeouts_lawful s)
    fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens := fun {x s p} (there : r.During x s) => start.token mapped run there (p := p)
  have calls : Routes r.d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout r.HPCC r.SPRAY) := Into.timeout m.enters
  rw [flat.spray] at calls
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [flat.spray]
  rw [facts] at run
  exact host_timeouts m.owned m.ids m.oracle m.distinct given.count calls (fun there _ _ => tokens there) flat.apart listed any_spares
    (fun there => flat.tabled (still there)) given.one
    given.small (fun there => given.filled (still there))
    (fun there => mapped.sender listed (still there)) sized run m.buffer rfl rfl

/-- **What the host timeout still needs.** `plain` says for which runs the arm is proved. -/
structure Timing (r : Setting HeapT M A Y) : Prop where
  plain : First r
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- **The arm of the host timeout**, for `Open.timeout`. -/
theorem retransmission {m : Machine r} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) {t : Tables r.d r.image}
    (mapped : Mapped r t) (start : r.Tokens) (o : Timing r) :
    Proves m choice .HostRetransmissionTimeout (Timeout r.image) :=
  flat_retransmission s given listed mapped start.loaded o.plain.flat o.sized

end DispatchProof.Assembly
