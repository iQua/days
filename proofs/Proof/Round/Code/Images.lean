import Proof.Round.Code.Image

/-! # No handler changes the image -/

namespace RoundCode
open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Sizes (Holds)
set_option maxHeartbeats 0

namespace Image

theorem publish_loop {S : Bool} {im : image.SimulationImage} {g : scalar.TransitionState} {n : image.NodeDescriptor} {now : Std.U64}
    {ps : Slice image.PacketDescriptor} {i : Std.Usize} (h : g.image = im) :
    Holds (scalar.tcp.publish_loop S scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink g n now ps i) (Within.on im) := by
  refine scalar.tcp.publish_loop.fixpoint_induct S scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink n now ps
    (fun f => ∀ g i, g.image = im → Holds (f g i) (Within.on im)) ?_ (fun f ih g i h => ?_) g i h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · image_walk im

image_kept scalar.tcp.publish_loop by publish_loop

theorem activate_loop {S : Bool} {im : image.SimulationImage} {g : scalar.TransitionState} {w : scalar.stage.Work} {i : Std.U64} (h : g.image = im) :
    Holds (scalar.stage.activate_loop S scalar.TransitionState.Insts.Days_executorScalarStageBatch g w i) (Within.on im) := by
  refine scalar.stage.activate_loop.fixpoint_induct S scalar.TransitionState.Insts.Days_executorScalarStageBatch
    (fun f => ∀ g w i, g.image = im → Holds (f g w i) (Within.on im)) ?_ (fun f ih g w i h => ?_) g w i h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · image_walk im

theorem finish_progress_loop {T : Type} {next : core.ops.function.FnMut T Unit (Option scalar.PendingCollectiveProgress)} {im : image.SimulationImage}
    {g : scalar.TransitionState} {w : scalar.stage.Work} {i : Std.U64} {t : T} (h : g.image = im) :
    Holds (scalar.stage.finish_progress_loop scalar.TransitionState.Insts.Days_executorScalarStageBatch next g w i t) (Within.on im) := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct scalar.TransitionState.Insts.Days_executorScalarStageBatch next
    (fun f => ∀ g w i t, g.image = im → Holds (f g w i t) (Within.on im)) ?_ (fun f ih g w i t h => ?_) g w i t h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · image_walk im

end Image
image_kept scalar.stage.activate_loop by Image.activate_loop
image_kept scalar.stage.finish_progress_loop by Image.finish_progress_loop
keeps_image scalar.TransitionState.dispatch_selected
keeps_image scalar.TransitionState.dispatch_swift_selected
keeps_image scalar.TransitionState.install_hpcc_int

end RoundCode
