import Proof.Dispatch.OnSpec.SprayDispatch

/-! # The operations on flows and individual packet choices preserve the switch rows -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

def memories (x : scalar.TransitionState) := x.spray.map (·.switches)

theorem SprayMove.memory {now asks x y} (h : SprayMove now asks x y) : memories y = memories x := by
  cases h with
  | still _ eq => unfold memories; rw [eq]
  | inject packet r run =>
    have all : Sizes.Holds (scalar.TransitionState.spray_commit_injection x packet.flow packet.id now)
        fun res => memories res.2 = memories x := by
      unfold scalar.TransitionState.spray_commit_injection
      repeat' first | rfl | (dsimp only; unwind) | (unfold memories; rw [‹x.spray = some _›]; rfl)
    exact all _ run
  | note flow value r _ run =>
    have all : Sizes.Holds (scalar.TransitionState.spray_record_marked_feedback x flow now value)
        fun res => memories res.2 = memories x := by
      unfold scalar.TransitionState.spray_record_marked_feedback
      unwind <;> first | rfl | (unfold memories; rw [‹x.spray = some _›]; rfl)
    exact all _ run
  | label flow ack r _ run =>
    have all : Sizes.Holds (scalar.TransitionState.plb_ack x flow ack) fun res => memories res.2 = memories x := by
      unfold scalar.TransitionState.plb_ack
      unwind <;> first | rfl | (unfold memories; rw [‹x.spray = some _›]; rfl)
    exact all _ run
  | drop _ p _ run =>
    have all : Sizes.Holds (scalar.TransitionState.drop_spray_choice x p) fun res => memories res = memories x := by
      unfold scalar.TransitionState.drop_spray_choice
      unwind <;> first | rfl | (unfold memories; rw [‹x.spray = some _›]; rfl)
    exact all _ run
  | copy reply value _ _ run =>
    have all : Sizes.Holds (scalar.TransitionState.install_spray_choice x reply.id value) fun res => memories res = memories x := by
      unfold scalar.TransitionState.install_spray_choice
      unwind <;> first | rfl | (unfold memories; rw [‹x.spray = some _›]; rfl)
    exact all _ run

theorem SprayMoves.memory {now asks x y} (h : SprayMoves now asks x y) : memories y = memories x := by
  induction h with
  | refl => rfl
  | step _ move ih => exact move.memory.trans ih

theorem calls_memory {H M A Y : Type} {c : Containers H M A} {d : Driver A scalar.TransitionState Y}
    {HPCC SPRAY SWIFT TRIM : Bool}
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q x y old timers log last final} (calls : Calls c d q x y old timers log last final)
    (off : AdaptiveProof.Without x) : memories final = memories x := by
  induction calls with
  | done => rfl
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final _ _ target dispatch _ take _ _ _ ih =>
    rw [ops] at dispatch take
    have move := dispatch_moves (fun _ => off) dispatch
    obtain ⟨net, spray⟩ := taken_still take
    exact (ih (by unfold AdaptiveProof.Without; rw [net, move.net]; exact off)).trans (move.still net spray).memory

end DispatchProof.OnSpec
