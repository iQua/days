import Proof.Dispatch.OnSpec.AdaptiveStable

/-! # Each call from entry through the timer drain

Only a switch arrival can change an existing rank or the memory
table. In that case it can touch just this packet and its own row.
Host replies start independently of the incoming rank. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {body : Body Rows} {i : Nat} {v : Visit H M Rust} {x z : Rust}

def Effects (r : Setting H M A Y) (plan : spray.SprayImage) (swift : Bool)
    (frames : List (Frame Rows)) : Prop :=
  ∀ i v, r.log[i]? = some v →
    ∃ x node h f, frames[i]? = some f ∧ StartsAt r.d r.x₀ r.log i x ∧
      SprayCall swift r.d r.net plan x v node h f ∧
      (h = .HostRemoteArrival → ∀ packet, x.packet v.parent.payload = ok (.Ok packet) →
        Replies swift x node v.parent packet →
        Replied r.net plan v.parent.key.time_ns (Permits x node v.parent.payload) node packet 0#u32 x v.shown) ∧
      (∀ z, StartsAt r.d r.x₀ r.log (i+1) z → z.spray = v.shown.spray) ∧
      ∃ w asks, BeforeMoves plan x node h v.parent w ∧
        (w = x ∨ h = .SwitchRemoteArrival ∧ ∃ old k, Compared plan x w node v.parent.payload old k ∧
          choiceNow x v.parent.payload = some old ∧ choiceNow w v.parent.payload = some k ∧
          (∀ p, p ≠ v.parent.payload → choiceNow w p = choiceNow x p) ∧
          w.spray.map (·.departed) = x.spray.map (·.departed)) ∧
        memories v.shown = memories w ∧
        Fresh asks w ∧ Stable r.net plan v.parent.key.time_ns asks w v.shown ∧
        (∀ p k, Held v.shown p k → Held w p k ∨ k = 0#u32) ∧
        ∀ p k, choiceNow w p = some k → choiceNow v.shown p = some k ∨
          ∃ u z, Stable r.net plan v.parent.key.time_ns asks w u ∧ choiceNow u p = some k ∧
            Released u z p ∧ Stable r.net plan v.parent.key.time_ns asks z v.shown

theorem Network.drained (net : Network r plan) (row : r.log[i]? = some v)
    (next : StartsAt r.d r.x₀ r.log (i+1) z) : z.spray = v.shown.spray := by
  obtain ⟨_, _, _, at', take⟩ := next
  cases at'.symm.trans row
  obtain ⟨_, ops⟩ := net.ops
  rw [ops] at take
  exact (taken_still take).2

theorem Trail.effects (tr : Trail r plan swift frames)
    (ops : r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false true swift r.TRIM)
    (exec : Execution r.c r.d r.image body r.shape q before r.x₀ y last final r.log frames after) :
    Effects r plan swift frames := by
  intro i v row
  obtain ⟨x, node, h, f, logged, start, call⟩ := tr.calls i v row
  obtain ⟨z, _, s, here, _, sync, _⟩ := exec.told _ _ logged
  cases same_start tr.network.machine.takes here start
  obtain ⟨w, first, _, memory, _⟩ := call.steps
  obtain ⟨asks, rest⟩ := tr.network.rest sync call first
  refine ⟨_, node, h, f, logged, start, call, fun host _ => tr.network.answers ops call host,
    fun _ => tr.network.drained row, w, asks, first, ?_, memory, rest⟩
  rcases first.change with eq | ⟨remote, _, old, k, change⟩
  · exact .inl eq
  exact .inr ⟨remote, old, k, change, change.frame⟩

theorem at_end {c : Containers H M A} {d : Driver A Rust Y} {log : List (Visit H M Rust)} {old ts}
    (calls : Calls c d q x y old ts log last final) : StartsAt d x log log.length final := by
  induction calls with
  | done => rfl
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final
      _ _ _ _ _ take _ _ _ ih =>
    cases rest with
    | nil =>
      have same : final = next := ih
      subst final
      exact ⟨_, timers, requests, rfl, take⟩
    | cons v vs =>
      obtain ⟨u, timers, requests, logged, take⟩ := ih
      exact ⟨u, timers, requests, logged, take⟩

end DispatchProof.OnSpec.Adaptive
