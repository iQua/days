import Proof.Dispatch.Mapped
import Proof.Dispatch.Paces

/-! # The pacing timer of a host in the assembly

`pacing_timer` gives the arm of `HostPacingTimer` for a run without HPCC, spraying, Swift and
stages: Go-back-N, selective repeat, rate and DCQCN, in any mix. `Clocking` lists what it
still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {selected : Into.Selected}

/-- **What the pacing timer still needs.** `plain` says for which runs the arm is proved. -/
structure Clocking (r : Setting HeapT M A Y) : Prop where
  plain : First r
  calls : Routes r.d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer false false)
  /-- A pending pacing timer has the token of a queue pair, or the next packet of a rate or DCQCN source. -/
  carries : ∀ {x s} {a : Raw}, r.During x s → project r.values.marks a ∈ s.pending → a.kind = .PacingTimer →
    (r.image.packetIdentity a.payload.val).kind = .rocePacingTimer ∨
      ∃ e, packets x a.payload.val = some e ∧ e.descriptor.kind = .Data
  /-- No flow of the run is a stage of a collective. -/
  unstaged : ∀ {x s}, r.During x s → ∀ h ∈ states x.hosts, ∀ o ∈ h.stages.val, o = none
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostPacingTimer a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t

/-- **The arm of the pacing timer**, for `Open`. -/
theorem pacing_timer {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (start : r.Tokens)
    (o : Clocking r) : Proves m choice .HostPacingTimer (Queues r.image (Paces r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (pacing_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have tokens : ∀ {x s} {a : Raw}, r.During x s → project r.values.marks a ∈ s.pending → a.kind = .PacingTimer →
      ∃ e, packets x a.payload.val = some e ∧ (e.descriptor.kind = .RocePacingTimer ∨ e.descriptor.kind = .Data) :=
    fun there pending kind => (o.carries there pending kind).elim
      (fun ticks => (mapped.token start run there ticks).imp fun _ is => ⟨is.1, .inl is.2⟩)
      fun data => data.imp fun _ is => ⟨is.1, .inr is.2⟩
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run sized
  exact pacing_arm m.owned m.ids m.oracle m.distinct listed given.count given.small o.calls
    (fun there => o.plain.tabled (still there)) tokens
    (fun there at' one two same => (OneSender.still given.one (still there) at' at' one two same).2) o.unstaged
    (fun there => mapped.waits listed (still there)) (fun there => given.filled (still there)) sized run m.buffer rfl rfl

end DispatchProof.Assembly
