import Proof.Local.RowsBbr

/-! # Installing TCP attempts and starting stages -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {S : Bool} {R : Owed} {g k : State} {node : Node} {parent : event.Event} {children : alloc.vec.Vec event.Event}

local notation "sender" => scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink
local notation "batch" => scalar.TransitionState.Insts.Days_executorScalarStageBatch

@[agree] theorem segments {now i} {ps : Slice Packet} (O : Owing R g k) :
    Follow (Steps fun _ _ x y => Owing R x y) (scalar.tcp.publish_loop S sender g node now ps i) (scalar.tcp.publish_loop S sender k node now ps i) := by
  refine scalar.tcp.publish_loop.fixpoint_induct S sender node now ps (fun f => ∀ g i k, Owing R g k → Follow (Steps fun _ _ x y => Owing R x y) (f g i)
    (scalar.tcp.publish_loop S sender k node now ps i)) Follow.loop₂' (fun f ih g i k B => ?_) g i k O
  rw [scalar.tcp.publish_loop]
  walk

@[agree] theorem install_attempts {plan} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.TransitionState.install_tcp_attempts S g node parent plan children) (scalar.host.TransitionState.install_tcp_attempts S k node parent plan children) := by
  unfold scalar.host.TransitionState.install_tcp_attempts scalar.tcp.publish
  walk

@[agree] theorem install_bbr {step} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.bbr.TransitionState.install_bbr S g node parent step children) (scalar.host.bbr.TransitionState.install_bbr S k node parent step children) := by
  unfold scalar.host.bbr.TransitionState.install_bbr
  walk

@[agree] theorem host_bbr {flow input} (O : Owing R g k) (visible : Heard (R.host (home node).val false) input) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.bbr.TransitionState.host_bbr S g node parent flow input children) (scalar.host.bbr.TransitionState.host_bbr S k node parent flow input children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr
  walk

@[agree] theorem ready {w} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.stage.Batch.ready batch g w) (scalar.stage.Batch.ready batch k w) := by
  show Follow _ (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _) (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _)
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready
  walk

@[agree] theorem activate_loop {w ordinal} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.stage.activate_loop S batch g w ordinal) (scalar.stage.activate_loop S batch k w ordinal) := by
  refine scalar.stage.activate_loop.fixpoint_induct S batch (fun f => ∀ g w i k, Owing R g k → Follow (Steps fun a b x y => a = b ∧ Side R x y) (f g w i)
    (scalar.stage.activate_loop S batch k w i)) Follow.loop₃' (fun f ih g w i k B => ?_) g w ordinal k O
  rw [scalar.stage.activate_loop]
  walk

@[agree] theorem finish_loop {C : Type} {next : core.ops.function.FnMut C Unit (Option scalar.PendingCollectiveProgress)} {w ordinal t} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.stage.finish_progress_loop batch next g w ordinal t) (scalar.stage.finish_progress_loop batch next k w ordinal t) := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct batch next (fun f => ∀ g w i t k, Owing R g k → Follow (Steps fun a b x y => a = b ∧ Side R x y) (f g w i t)
    (scalar.stage.finish_progress_loop batch next k w i t)) Follow.loop₄' (fun f ih g w i t k B => ?_) g w ordinal t k O
  rw [scalar.stage.finish_progress_loop]
  walk

@[agree] theorem activate_ready {causes} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.TransitionState.activate_ready_collectives S g node parent causes children) (scalar.host.TransitionState.activate_ready_collectives S k node parent causes children) := by
  unfold scalar.host.TransitionState.activate_ready_collectives scalar.host.TransitionState.publish_progress scalar.stage.activate scalar.stage.finish_progress
  walk

end LocalProof.Rows
