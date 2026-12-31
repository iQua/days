import Proof.Dispatch.Mapped
import Proof.Dispatch.TimeoutRoute

/-! # The timer tokens of a run

In a run with HPCC the timer of a queue pair carries a RoCE or an HPCC token. `Loaded` says that
each token is there at the start, and `Loaded.token` that the run keeps it. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image}

/-- **Each timer token is loaded at the start**, and is one of RoCE, or of HPCC in a run with HPCC. -/
structure Loaded (r : Setting HeapT M A Y) : Prop where
  ordinary : OrdinaryImage r.net
  all : ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → ∃ u, r.values.loaded p = some u ∧ Token r.HPCC u.2.kind

/-- A token stays as it was loaded. -/
theorem Loaded.token (start : Loaded r) (o : Mapped r t) {arm : model.TransitionHandler} {body : Body Rows}
    {d : Driver A Rust Y} (run : InRun d r.image r.facts r.course r.values arm body r.During) {x : Rust} {s : MachineState Rows}
    (there : r.During x s) {p : Nat} (ticks : (r.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ e, packets x p = some e ∧ Token r.HPCC e.descriptor.kind := by
  obtain ⟨u, loaded, kind⟩ := start.all _ ticks
  have away : r.course p = [] := by rw [o.course]; unfold Wiring.courseOf; rw [ticks]
  have now : SwitchArm.content x p = some u := run.tokens there _ u loaded away (by rw [ticks]; simp [Deferred])
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
  split at is
  · cases is
  · cases is; exact ⟨e, stored, kind⟩

end DispatchProof.Assembly
