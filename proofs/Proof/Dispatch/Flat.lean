import Proof.Dispatch.Mapped
import Proof.Dispatch.TimeoutRoute

/-! # Runs with HPCC, without spraying and Swift

`Flat` says for which runs the two timer arms of a host are proved. It is `First` without its
condition on HPCC. In a run with HPCC the timer of a queue pair carries a RoCE or an HPCC
token (`Loaded`), and no host has selective records, because the validator refuses an image
with both (`validate_hpcc_state`). -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image}

/-- **Runs without spraying and Swift.** With HPCC no host has selective records. -/
structure Flat (r : Setting HeapT M A Y) : Prop where
  spray : r.SPRAY = false
  swift : Swiftless r.net
  apart : r.HPCC = true → r.net.host_states.val.any (·.roce_selective.isSome) = false

theorem First.flat (first : First r) : Flat r :=
  ⟨first.spray, first.swift, fun on => by rw [first.hpcc] at on; cases on⟩

theorem Flat.tabled (flat : Flat r) {x : Rust} (still : Still r.net x) : ∃ t, x.hosts = .Table t :=
  of_tabled (still.form flat.swift)

/-- **Each timer token is loaded at the start**, and is one of RoCE, or of HPCC in a run with HPCC. -/
def Loaded (r : Setting HeapT M A Y) : Prop :=
  ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → ∃ u, r.values.loaded p = some u ∧ Token r.HPCC u.2.kind

theorem Setting.Tokens.loaded (start : r.Tokens) : Loaded r := fun p ticks =>
  (start p ticks).imp fun _ is => ⟨is.1, .inl is.2⟩

/-- A token stays as it was loaded. -/
theorem Loaded.token (start : Loaded r) (o : Mapped r t) {arm : model.TransitionHandler} {body : Body Rows}
    (run : InRun r.d r.image r.facts r.course r.values arm body r.During) {x : Rust} {s : MachineState Rows}
    (there : r.During x s) {p : Nat} (ticks : (r.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ e, packets x p = some e ∧ Token r.HPCC e.descriptor.kind := by
  obtain ⟨u, loaded, kind⟩ := start _ ticks
  have away : r.course p = [] := by rw [o.course]; unfold Wiring.courseOf; rw [ticks]
  have now : SwitchArm.content x p = some u := run.tokens there _ u loaded away (by rw [ticks]; simp [Deferred])
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
  split at is
  · cases is
  · cases is; exact ⟨e, stored, kind⟩

end DispatchProof.Assembly
