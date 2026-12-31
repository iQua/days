import Proof.Local.AheadCard

/-! # Stages, with and without the telemetry records that are on their way -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {W : Way} {g k : State} {node : Node} {net : image.SimulationImage} {parent : event.Event} {children : alloc.vec.Vec event.Event}

local notation "sender" => scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink
local notation "batch" => scalar.TransitionState.Insts.Days_executorScalarStageBatch

@[agree] theorem segments_follow {now i} {ps : Slice Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun _ _ x y => Beside W net x y) (scalar.tcp.publish_loop false sender g node now ps i) (scalar.tcp.publish_loop false sender k node now ps i) := by
  refine scalar.tcp.publish_loop.fixpoint_induct false sender node now ps (fun f => ∀ g i k, Beside W net g k → Follow (Steps fun _ _ x y => Beside W net x y) (f g i)
    (scalar.tcp.publish_loop false sender k node now ps i)) Follow.loop₂' (fun f ih g i k B => ?_) g i k ⟨A, whole, same'⟩
  obtain ⟨A, whole, same'⟩ := B
  have ih := fun g i k (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) => ih g i k ⟨A, whole, same'⟩
  rw [scalar.tcp.publish_loop]
  walk

@[agree] theorem install_attempts_follow {plan} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k')
      (scalar.host.TransitionState.install_tcp_attempts false g node parent plan children) (scalar.host.TransitionState.install_tcp_attempts false k node parent plan children) := by
  unfold scalar.host.TransitionState.install_tcp_attempts scalar.tcp.publish
  walk

@[agree] theorem install_bbr_follow {step} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k')
      (scalar.host.bbr.TransitionState.install_bbr false g node parent step children) (scalar.host.bbr.TransitionState.install_bbr false k node parent step children) := by
  unfold scalar.host.bbr.TransitionState.install_bbr
  walk

@[agree] theorem host_bbr_follow {flow input} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k')
      (scalar.host.bbr.TransitionState.host_bbr false g node parent flow input children) (scalar.host.bbr.TransitionState.host_bbr false k node parent flow input children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr
  walk

/-- Both calls have the same work. -/
@[reducible] def Working (W : Way) (net : image.SimulationImage) (x y : State × scalar.stage.Work) : Prop :=
  ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k'

@[agree] theorem ready_follow {w} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Working W net x y) (scalar.stage.Batch.ready batch g w) (scalar.stage.Batch.ready batch k w) := by
  show Follow _ (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _) (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _)
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready
  walk

@[agree] theorem activate_loop_follow {w ordinal} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Working W net x y) (scalar.stage.activate_loop false batch g w ordinal) (scalar.stage.activate_loop false batch k w ordinal) := by
  refine scalar.stage.activate_loop.fixpoint_induct false batch (fun f => ∀ g w i k, Beside W net g k → Follow (Steps fun a b x y => a = b ∧ Working W net x y) (f g w i)
    (scalar.stage.activate_loop false batch k w i)) Follow.loop₃' (fun f ih g w i k B => ?_) g w ordinal k ⟨A, whole, same'⟩
  obtain ⟨A, whole, same'⟩ := B
  have ih := fun g w i k (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) => ih g w i k ⟨A, whole, same'⟩
  rw [scalar.stage.activate_loop]
  walk

@[agree] theorem finish_loop_follow {C : Type} {next : core.ops.function.FnMut C Unit (Option scalar.PendingCollectiveProgress)} {w ordinal t} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Working W net x y) (scalar.stage.finish_progress_loop batch next g w ordinal t) (scalar.stage.finish_progress_loop batch next k w ordinal t) := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct batch next (fun f => ∀ g w i t k, Beside W net g k → Follow (Steps fun a b x y => a = b ∧ Working W net x y) (f g w i t)
    (scalar.stage.finish_progress_loop batch next k w i t)) Follow.loop₄' (fun f ih g w i t k B => ?_) g w ordinal t k ⟨A, whole, same'⟩
  obtain ⟨A, whole, same'⟩ := B
  have ih := fun g w i t k (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) => ih g w i t k ⟨A, whole, same'⟩
  rw [scalar.stage.finish_progress_loop]
  walk

@[agree] theorem activate_ready_follow {causes} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k')
      (scalar.host.TransitionState.activate_ready_collectives false g node parent causes children) (scalar.host.TransitionState.activate_ready_collectives false k node parent causes children) := by
  unfold scalar.host.TransitionState.activate_ready_collectives scalar.host.TransitionState.publish_progress scalar.stage.activate scalar.stage.finish_progress
  walk

end LocalProof
