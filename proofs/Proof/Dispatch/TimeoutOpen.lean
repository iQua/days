import Proof.Dispatch.Mapped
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
  plain : First r
  calls : Routes r.d .HostRetransmissionTimeout
    (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false false)
  /-- The run starts with the token of each queue pair. -/
  tokens : ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → ∃ u, r.values.loaded p = some u ∧ u.2.kind = .RocePacingTimer
  /-- A live timeout keeps what the run says of its queue pair. -/
  spares : ∀ {net flow pfc sel position g a new}, anyQp net flow pfc sel position g a (some new) →
    g.flow = flow → Counted sel g → Spares sel g new
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostRetransmissionTimeout a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t

/-- **The arm of the host timeout**, for `Open.timeout`. -/
theorem retransmission {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) 
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Timing r) :
    Proves m choice .HostRetransmissionTimeout (Timeout r.image) := by
  refine .of_arm ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)) (host_timeouts_lawful s)
    fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
  have tokens : ∀ {x s} {a : Raw}, r.During x s → project r.values.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
      Ticks r.image a → ∃ e, packets x a.payload.val = some e ∧ e.descriptor.kind = .RocePacingTimer := by
    intro x s a there _ _ (ticks : (r.image.packetIdentity a.payload.val).kind = _)
    obtain ⟨u, loaded, kind⟩ := o.tokens _ ticks
    have away : r.course a.payload.val = [] := by rw [mapped.course]; unfold Wiring.courseOf; rw [ticks]
    have now : SwitchArm.content x a.payload.val = some u :=
      run.tokens there _ u loaded away (by rw [ticks]; simp [Deferred])
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
    split at is
    · cases is
    · cases is; exact ⟨e, stored, kind⟩
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run sized
  exact host_timeouts m.owned m.ids m.oracle m.distinct given.count o.calls tokens listed o.spares
    (fun there => o.plain.tabled (still there)) given.one
    given.small (fun there => given.filled (still there))
    (fun there => mapped.sender listed (still there)) sized run m.buffer rfl rfl

end DispatchProof.Assembly
