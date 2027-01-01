import Proof.Dispatch.OnSpec.AdaptiveReplies

/-! # Separating fresh host answers from switch retirements

A switch never allocates a packet number. Restrict the permitted
steps of its three handlers so that they cannot install a reply.
A host may do so only at an unissued number. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {v : Visit H M Rust} {x w : Rust} {n : image.NodeDescriptor}
    {s : MachineState Rows} {swift : Bool} {frame : Frame Rows}
    {h : model.TransitionHandler}

def dropOnly : Asks := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, True⟩

theorem Network.atSwitch (net : Network r plan) (call : SprayCall swift r.d r.net plan x v n h frame)
    (first : BeforeMoves plan x n h v.parent w) (switch : n.kind = .Switch) :
    SprayMoves v.parent.key.time_ns dropOnly w v.shown := by
  obtain ⟨sw, ops⟩ := net.ops
  obtain ⟨old, ran⟩ := call.ran
  have here := congrArg Prod.fst (dispatch_target call.target).2.2.2
  cases h with
  | SwitchTxComplete =>
    cases first.same (by nofun)
    have route : ∃ blank : Children, blank.val = [] ∧
        scalar.switch.TransitionState.switch_tx_complete true x n v.parent blank = ok (.Ok (), v.shown, v.children) := by
      cases sw with
      | false => exact Into.switch_done (Into.enters ops) ran
      | true => exact Into.commonly (Into.enters_swift ops) Into.switch_done (.switch switch) ran
    obtain ⟨blank, _, done⟩ := route
    exact Moved.scalar.switch.TransitionState.switch_tx_complete x _ dropOnly true x n v.parent blank trivial .refl _ done
  | SwitchTxReady =>
    cases first.same (by nofun)
    have route : ∃ blank : Children, blank.val = [] ∧
        SwitchReady.step false true r.TRIM x n v.parent blank = ok (.Ok (), v.shown, v.children) := by
      cases sw with
      | false => exact Into.switch_ready (Into.enters ops) ran
      | true => exact Into.commonly (Into.enters_swift ops) Into.switch_ready (.switch switch) ran
    obtain ⟨blank, _, ready⟩ := route
    unfold SwitchReady.step at ready
    obtain ⟨⟨result, y, out, _⟩, start, ret⟩ := bound ready
    have same : y = v.shown := congrArg (fun a => a.2.1) (Completion.same ret)
    rw [← same]
    exact Moved.scalar.switch.TransitionState.switch_tx_ready_with x _ dropOnly false true r.TRIM x n
      v.parent blank none .refl _ start
  | SwitchRemoteArrival =>
    obtain ⟨z, blank, choose, run, _⟩ := split_call switch ops ran
    cases first with
    | idle away => exact (away rfl net.checked.policy).elim
    | switch _ _ chose =>
      cases Completion.same (choose.symm.trans chose)
      exact Moved.scalar.switch.TransitionState.switch_remote_arrival w _ dropOnly false true r.TRIM w n
        v.parent blank trivial .refl _ run
  | _ => simp [descriptor, switch, role, handler] at here

theorem Network.moves (net : Network r plan) (sync : Synced r.image r.shape x s)
    (call : SprayCall swift r.d r.net plan x v n h frame) (first : BeforeMoves plan x n h v.parent w) :
    ∃ asks, SprayMoves v.parent.key.time_ns asks w v.shown ∧
      (∀ d k, asks d k → (∀ j, ¬Held w d.id j) ∧ k = 0#u32) := by
  cases kind : n.kind with
  | Switch => exact ⟨dropOnly, net.atSwitch call first kind, fun _ _ => nofun⟩
  | Host =>
    have away : h ≠ .SwitchRemoteArrival := by
      rintro rfl
      have here := (dispatch_target call.target).2.2.2
      simp [descriptor, kind, role, handler] at here
    cases first.same (fun remote => (away remote).elim)
    obtain ⟨sw, ops⟩ := net.ops
    obtain ⟨_, run⟩ := call.ran
    rw [ops] at run
    refine ⟨Permits x n v.parent.payload,
      (dispatch_moves (fun remote => (away remote).elim) run).mono (call.table.permits _ _), ?_⟩
    intro d k given
    obtain ⟨number, zero⟩ := net.copy call.table.net given
    exact ⟨net.unused (v := v) sync call.target kind number, zero⟩

end DispatchProof.OnSpec.Adaptive
