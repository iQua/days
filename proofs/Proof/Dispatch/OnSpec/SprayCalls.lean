import Proof.Dispatch.OnSpec.SprayMoves
import Aeneas

/-! # Each call of the dispatcher changes the sprayer only by `SprayMoves`

The four shipped functions that write the sprayer, the three loops over the activated stages and the segments, and then the dispatcher. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open Lean.Order

namespace Moved.scalar.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (self : RustTime.scalar.TransitionState)

theorem spray_commit_injection (packet : image.PacketDescriptor) (time : U64) (before : SprayMoves now x self)
    (eq : time = now) : Yields (self.spray_commit_injection packet.flow packet.id time) fun a => SprayMoves now x a.2 := by
  subst eq
  exact fun a run => .step before (.inject packet a.1 run)

theorem spray_record_marked_feedback (flow : event.FlowId) (time : U64) (value : U32) (before : SprayMoves now x self)
    (eq : time = now) : Yields (self.spray_record_marked_feedback flow time value) fun a => SprayMoves now x a.2 := by
  subst eq
  exact fun a run => .step before (.note flow value a.1 run)

theorem drop_spray_choice (payload : event.PayloadId) (before : SprayMoves now x self) :
    Yields (self.drop_spray_choice payload) fun a => SprayMoves now x a :=
  fun _ run => .step before (.drop payload run)

theorem install_spray_choice (payload : event.PayloadId) (value : U32) (before : SprayMoves now x self) :
    Yields (self.install_spray_choice payload value) fun a => SprayMoves now x a :=
  fun _ run => .step before (.copy payload value run)

end Moved.scalar.TransitionState

section
unseal Result
theorem Yields.admissible {α γ : Type} (P : α → Prop) (x : γ) : admissible (fun f : γ → Result α => Yields (f x) P) := by
  apply admissible_apply (fun _ (m : Result α) => Yields m P) x
  intro chain hc ih a eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) a rfl
end

variable {B : Type}

theorem publish_moves (SPRAY : Bool) (ops : scalar.tcp.SegmentSink B) (node : image.NodeDescriptor) (now : U64) (P : B → Prop)
    (send : ∀ b p, P b → Yields (ops.send SPRAY b node now p) fun a => P a.2) (packets : Slice image.PacketDescriptor) :
    ∀ b i, P b → Yields (scalar.tcp.publish_loop SPRAY ops b node now packets i) fun a => P a.2 := by
  refine scalar.tcp.publish_loop.fixpoint_induct SPRAY ops node now packets
    (fun loop => ∀ b i, P b → Yields (loop b i) fun a => P a.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b i before
    dsimp only
    refine .branch (.skip fun p => .bind _ (send b p before) ?_) (.ret before)
    rintro ⟨r, b'⟩ after
    refine .skip fun cf => ?_
    cases cf with
    | Continue => exact .skip fun j => ih _ _ after
    | Break => exact .skip fun _ => .ret after

/-- What each function of a stage batch keeps. -/
structure Batched (ops : scalar.stage.Batch B) (P : B → scalar.stage.Work → Prop) : Prop where
  ready : ∀ b w, P b w → Yields (ops.ready b w) fun a => P a.2.1 a.2.2
  prepare : ∀ b w f, P b w → Yields (ops.prepare b w f) fun a => P a.2.1 a.2.2
  record : ∀ b w c n first, P b w → Yields (ops.record b w c n first) fun a => P a.2.1 a.2.2
  publish : ∀ SPRAY b w p, P b w → Yields (ops.publish SPRAY b w p) fun a => P a.2.1 a.2.2

theorem activate_moves (SPRAY : Bool) {ops : scalar.stage.Batch B} {P : B → scalar.stage.Work → Prop} (keeps : Batched ops P) :
    ∀ b w n, P b w → Yields (scalar.stage.activate_loop SPRAY ops b w n) fun a => P a.2.1 a.2.2 := by
  refine scalar.stage.activate_loop.fixpoint_induct SPRAY ops
    (fun loop => ∀ b w n, P b w → Yields (loop b w n) fun a => P a.2.1 a.2.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b w n before
    dsimp only
    refine .bind _ (keeps.ready b w before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue o =>
    cases o with
    | none => exact .ret before
    | some cause =>
    refine .bind _ (keeps.prepare b w _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue p =>
    refine .bind _ (keeps.record b w _ _ _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .bind _ (keeps.publish SPRAY b w _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ => exact ih _ _ _ before

theorem finish_moves {F : Type} {ops : scalar.stage.Batch B} {P : B → scalar.stage.Work → Prop} (keeps : Batched ops P)
    (next : core.ops.function.FnMut F Unit (Option scalar.PendingCollectiveProgress)) :
    ∀ b w n f, P b w → Yields (scalar.stage.finish_progress_loop ops next b w n f) fun a => P a.2.1 a.2.2 := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct ops next
    (fun loop => ∀ b w n f, P b w → Yields (loop b w n f) fun a => P a.2.1 a.2.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b w n f before
    dsimp only
    refine .skip ?_
    rintro ⟨o, f⟩
    cases o with
    | none => exact .ret before
    | some cause =>
    refine .bind _ (keeps.record b w _ _ _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ => exact ih _ _ _ _ before

prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.record

theorem Moved.scalar.tcp.publish_loop (x : RustTime.scalar.TransitionState) (now : U64) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
    (node : image.NodeDescriptor) (time : U64) (packets : Slice image.PacketDescriptor) (i : Usize) (before : SprayMoves now x self) (eq : time = now) :
    Yields (RustTime.scalar.tcp.publish_loop SPRAY RustTime.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink self node time packets i)
      fun a => SprayMoves now x a.2 :=
  publish_moves SPRAY _ node time (SprayMoves now x) (fun _ _ before => Moved.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send
    (x := x) (now := now) _ _ _ _ _ before eq) packets self i before

prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish

/-- A stage batch keeps the claim: the state comes from `x` by `SprayMoves`, and the work has the event of the call. -/
theorem batched (x : RustTime.scalar.TransitionState) (now : U64) : Batched RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch
    (fun y w => SprayMoves now x y ∧ w.parent.key.time_ns = now) where
  ready _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready x now _ _ h.1 h.2
  prepare _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x now _ _ _ h.1 h.2
  record _ _ _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.record x now _ _ _ _ _ h.1 h.2
  publish _ _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish x now _ _ _ _ h.1 h.2

theorem Moved.scalar.stage.activate_loop (x : RustTime.scalar.TransitionState) (now : U64) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
    (work : RustTime.scalar.stage.Work) (n : U64) (before : SprayMoves now x self) (eq : work.parent.key.time_ns = now) :
    Yields (RustTime.scalar.stage.activate_loop SPRAY RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch self work n)
      fun a => SprayMoves now x a.2.1 ∧ a.2.2.parent.key.time_ns = now :=
  activate_moves SPRAY (batched x now) _ _ _ ⟨before, eq⟩

theorem Moved.scalar.stage.finish_progress {F : Type} (x : RustTime.scalar.TransitionState) (now : U64)
    (next : core.ops.function.FnMut F Unit (Option RustTime.scalar.PendingCollectiveProgress)) (self : RustTime.scalar.TransitionState)
    (work : RustTime.scalar.stage.Work) (n : U64) (f : F) (before : SprayMoves now x self) (eq : work.parent.key.time_ns = now) :
    Yields (RustTime.scalar.stage.finish_progress RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch next self work n f)
      fun a => SprayMoves now x a.2.1 ∧ a.2.2.parent.key.time_ns = now :=
  finish_moves (batched x now) next _ _ _ _ ⟨before, eq⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
prove_moves RustTime.scalar.TransitionState.dispatch_selected
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.TransitionState.dispatch_swift_selected

/-- **A call of the dispatcher changes the sprayer only by the four shipped functions**, and each injection and each note has the time
    of the event. -/
theorem dispatch_moves {HPCC SPRAY SWIFT : Bool} {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor}
    {handler : model.TransitionHandler} {a : event.Event} {old children : alloc.vec.Vec event.Event} {r}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).dispatch_into x node handler a old =
      ok (r, y, children)) : SprayMoves a.key.time_ns x y := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).dispatch_into x node handler a old)
      fun a' => SprayMoves a.key.time_ns x a'.2.1 := by
    change Yields (Std.bind _ _) _
    refine .skip fun _ => .branch ?_ ?_
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_swift_selected x _ _ _ _ _ _ .refl rfl) ?_
      rintro ⟨r, y, c⟩ h; exact .ret h
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_selected x _ _ _ _ _ _ _ _ _ .refl rfl) ?_
      rintro ⟨r, y, c, _⟩ h; exact .ret h
  exact ends _ run

/-- To take the timers of a call changes neither the image nor the sprayer. -/
theorem taken_still {HPCC SPRAY SWIFT : Bool} {x y : RustTime.scalar.TransitionState} {old new : alloc.vec.Vec scalar.SupersededTimer}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).take_timers_into x old = ok (y, new)) :
    y.image = x.image ∧ y.spray = x.spray := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).take_timers_into x old)
      fun a => a.1.image = x.image ∧ a.1.spray = x.spray := by
    refine .skip fun _ => .bind _ (?_ : Yields (RustTime.scalar.TransitionState.take_superseded_timers x _) fun a =>
      a.1.image = x.image ∧ a.1.spray = x.spray) ?_
    · refine .skip ?_
      rintro ⟨_, _⟩; exact .ret ⟨rfl, rfl⟩
    · rintro ⟨_, _⟩ h; exact .ret h
  exact ends _ run

end DispatchProof.OnSpec
