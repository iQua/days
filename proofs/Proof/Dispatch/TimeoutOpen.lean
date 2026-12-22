import Proof.Dispatch.Open
import Proof.Dispatch.TcpTimeoutArm

/-! # The host timeout in the assembly

`retransmission` gives `Open.timeout` for a run without HPCC, spraying and Swift: one
body, `Timeout`, for Go-back-N, selective repeat and TCP. `Timing` lists what it still
needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {selected : Into.Selected}

/-- **What the host timeout still needs.** `plain` says for which runs the arm is proved. -/
structure Timing (r : Setting HeapT M A Y) : Prop where
  plain : r.HPCC = false ∧ r.SPRAY = false
  calls : Routes r.d .HostRetransmissionTimeout
    (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false false)
  /-- A flow has one sender in the image. -/
  one : OneSender r.net
  /-- The hosts are in a table. Only a Swift host is stored alone. -/
  tabled : ∀ {x s}, r.During x s → ∃ t, x.hosts = .Table t
  /-- The token of a pending timer of a queue pair is stored. -/
  tokens : ∀ {x s} {a : Raw}, r.During x s → project r.values.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
    Ticks r.image a → ∃ e, packets x a.payload.val = some e ∧ e.descriptor.kind = .RocePacingTimer
  /-- A live timeout keeps what the run says of its queue pair. -/
  spares : ∀ {net flow pfc sel position g a new}, anyQp net flow pfc sel position g a (some new) →
    g.flow = flow → Counted sel g → Spares sel g new
  /-- Data of a flow passes the host of the flow's sender. -/
  starts : ∀ {x s h} {m : NodeDescriptor} {p f}, r.During x s → m ∈ r.image.nodes → m.kind = .host →
    (states x.hosts)[m.stateSlot]? = some h → r.values.identity p = some f → f.kind = .data →
    TcpTimeout.sends h f.flow = true → m.id ∈ r.course p
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostRetransmissionTimeout a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t

/-- **The arm of the host timeout**, for `Open.timeout`. -/
theorem retransmission {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) (o : Timing r) :
    Proves m choice .HostRetransmissionTimeout (Timeout r.image) := by
  refine .of_arm ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)) (host_timeouts_lawful s)
    fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.2]
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run sized
  exact host_timeouts m.owned m.ids m.oracle m.distinct given.count o.calls o.tokens listed o.spares o.tabled o.one
    given.small (fun there => given.filled (still there)) o.starts sized run m.buffer rfl rfl

end DispatchProof.Assembly
