import Proof.Round.Whole
import Proof.Local.SwitchTxReady
import Proof.Dispatch.PortFacts

/-! # The port setting of a worker

The pool chooses the flag from the image. A turn uses the selected handler directly.
An LP of a plain run also keeps its ports plain through an adaptive routing decision. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Completion (same)
open DispatchProof.SwitchArm (atDeparture trimOf)
open DispatchProof.Sizes (Holds Holds.back Holds.back' Holds.bind Holds.pair Holds.fail Holds.pure)

/-- The port neither trims nor marks at departure. -/
def Plainly (u : image.SwitchQueueState) : Prop := atDeparture u.drop_mark = none ∧ trimOf u.pfc = none

/-- No port of the first switch trims or marks at departure. A worker has only this one. -/
def Plain (v : alloc.vec.Vec image.SwitchState) : Prop := ∀ s, v.val[0]? = some s → ∀ u ∈ s.queues.val, Plainly u

/-- **The state of a worker whose ports neither trim nor mark at departure.** -/
structure Untuned (l : State) : Prop where
  away : l.local_node ≠ none
  ports : Plain l.switch_states

/-- A routing decision can only write the sprayer. In particular it cannot
    enable marking or trimming between dispatch and admission. -/
theorem Untuned.routed {l : State} (U : Untuned l) (node : Node) (id : event.PayloadId) :
    Sizes.Holds (scalar.adaptive.TransitionState.adaptive_choice l node id) fun res => Untuned res.2 := by
  have install (v) : Sizes.Holds (scalar.TransitionState.install_spray_choice l id v) Untuned := by
    unfold scalar.TransitionState.install_spray_choice
    unwind <;> exact ⟨U.away, U.ports⟩
  unfold scalar.adaptive.TransitionState.adaptive_choice scalar.adaptive.TransitionState.choose_uplink
  unwind
  all_goals first
    | exact U
    | (have kept := install _ _ ‹scalar.TransitionState.install_spray_choice _ _ _ = _›
       exact ⟨kept.away, kept.ports⟩)

/-- The pool and the serial loop read the same image. A worker with a different
    private packet store still has exactly the serial port flag. -/
theorem workerPorts_eq {l : State} {im : image.SimulationImage} {PORTS T : Bool}
    (shared : l.image = im) (pool : workerPorts l.image = ok PORTS) (serial : workerPorts im = ok T) : PORTS = T := by
  rw [shared] at pool
  exact same (pool.symm.trans serial)

/-- The call with the pool's specialization is the call at the serial port flag.
    No equivalence is required for a dispatcher with a mismatched flag. -/
theorem Calls.lower {H S F PORTS T : Bool} {im : image.SimulationImage} {n : Node} {a : event.Event} {l l' : State} {cs}
    (shared : l.image = im) (pool : workerPorts l.image = ok PORTS) (serial : workerPorts im = ok T)
    (run : Calls H S F PORTS n a l l' cs) : Calls H S F T n a l l' cs :=
  workerPorts_eq shared pool serial ▸ run

end RoundProof
