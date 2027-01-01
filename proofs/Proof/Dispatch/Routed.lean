import Proof.Dispatch.Into
import Proof.Dispatch.ArrivalStep
import Proof.Dispatch.HostReady
import Proof.Dispatch.SwitchReady

/-! # Each arm is the call that the shipped dispatcher makes

The arms take `Routes` as a premise: for its transition, the driver calls the
handler that the arm is about. Here it follows from the extracted text of
`dispatch_selected`, for all nine transitions, and from `Enters`. `enters` and
`takes` prove `Enters` and `Takes` for a driver whose dispatcher is the shipped
one. `enters` is about a run without Swift. -/

namespace DispatchProof.Into

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm

variable {A Y : Type} {d : Driver A Rust Y} {HPCC SPRAY TRIM : Bool}

/-- `dispatch_selected` in a run without Swift. Such a run passes no list for HPCC. -/
def shipped (HPCC SPRAY TRIM : Bool) : Selected := fun x n h a blank => do
  let (r, y, out, _) ← scalar.TransitionState.dispatch_selected HPCC SPRAY TRIM x n h a blank none
  ok (r, y, out)

private theorem arm {x n a blank} {h : model.TransitionHandler}
    {m : Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (same : scalar.TransitionState.dispatch_selected HPCC SPRAY TRIM x n h a blank none =
      (do let (r, y, out) ← m; ok (r, y, out, none))) : shipped HPCC SPRAY TRIM x n h a blank = m := by
  rw [shipped, same]
  exact through

/-- A handler that takes no list for HPCC is the whole arm. -/
local macro "direct" enters:term : term => `(routes $enters fun _ _ _ _ => arm (by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch]
  exact bind_ok _ _))

/-- **The driver runs the common handlers**: each handler that a driver of `dispatch_selected` runs.
    It may fail on some calls. -/
def Routed {A Y : Type} (d : Driver A Rust Y) (HPCC SPRAY TRIM : Bool) : Prop :=
  ∀ {arm : model.TransitionHandler} {step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)},
    (∀ {d : Driver A Rust Y}, Enters d (shipped HPCC SPRAY TRIM) → Routes d arm step) → Routes d arm step

theorem host_ready (enters : Enters d (shipped HPCC SPRAY TRIM)) : Routes d .HostTxReady (HostArm.step HPCC SPRAY TRIM) :=
  routes enters fun _ _ _ _ => by
    simp [shipped, scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, HostArm.step]

/-- The dispatcher hands on that the transmitter of a switch did not fail, not its answer. -/
private theorem settles {T : Type} {m : Result (core.result.Result Bool scalar.ExecutionError × Rust × alloc.vec.Vec event.Event × T)} :
    (do
      let (r, y, out, _) ← (do
        let (r, y, out, list) ← m
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (core.result.Result.Ok (), y, out, list)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
            (core.convert.FromSame scalar.ExecutionError) residual
          ok (r1, y, out, list))
      ok (r, y, out)) = (do let (r, y, out, _) ← m; ok (SwitchReady.settled r, y, out)) := by
  refine (bind_assoc_eq m _ _).trans (congrArg (Bind.bind m) (funext fun out => ?_))
  obtain ⟨r, y, out, list⟩ := out
  cases r <;> simp [SwitchReady.settled, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

theorem switch_ready (enters : Enters d (shipped HPCC SPRAY TRIM)) : Routes d .SwitchTxReady (SwitchReady.step HPCC SPRAY TRIM) :=
  routes enters fun _ _ _ _ => by
    simp only [shipped, scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, SwitchReady.step, bind_ok]
    generalize scalar.switch.TransitionState.switch_tx_ready_with HPCC SPRAY TRIM _ _ _ _ none = m
    exact settles

theorem host_done (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .HostTxComplete (scalar.host.TransitionState.host_tx_complete SPRAY) := direct enters

theorem switch_done (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY) := direct enters

theorem packet_arrival (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .HostPacketArrival (scalar.host.TransitionState.host_packet_arrival SPRAY) := direct enters

theorem host_arrival (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY TRIM) := direct enters

theorem switch_arrival (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .SwitchRemoteArrival (Routing.arrive HPCC SPRAY TRIM) :=
  routes enters fun _ _ _ _ => arm (Routing.selected ..)

theorem timeout (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC SPRAY) := direct enters

theorem pacing (enters : Enters d (shipped HPCC SPRAY TRIM)) :
    Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY) := direct enters

/-- **`dispatch_into` clears the buffer and calls `dispatch_selected`** in a run without Swift. -/
theorem enters (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY false TRIM) :
    Enters d (shipped HPCC SPRAY TRIM) := fun x n h a old => by
  rw [ops]
  simp [scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into, alloc.vec.Vec.clear, shipped]

/-- **`take_timers_into` clears its buffer and calls `take_superseded_timers`**, with and without Swift. -/
theorem takes {SWIFT : Bool}
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) :
    Takes d := fun y prev => by
  rw [ops]
  simp only [scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into, alloc.vec.Vec.clear]
  exact (bind_ok _ _).trans pass

end DispatchProof.Into
