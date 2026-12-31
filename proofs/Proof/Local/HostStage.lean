import Proof.Local.HostBbr

/-! # A host starts the stages that are ready

A packet that arrives can complete a stage of a collective, and the host then starts the stages that
waited for it. A stage starts with TCP segments, a timer or a paced send. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- Both engines are after the same step, with the same children. -/
abbrev Alongside {γ : Type} (n : Node) (A : Owned) (o : State × State) (x y : State × γ) : Prop := Twin n A o x.1 y.1 ∧ x.2 = y.2

/-- Each planned packet belongs to the flow of its sender. -/
theorem planned {x g cursor sourced retry fill reserved plan g' cursor' sourced'}
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) : Flowed x.flow (alloc.vec.Vec.deref plan.packets).val := fun p mem => by
  obtain ⟨i, long, here⟩ := List.getElem_of_mem mem
  exact ((TcpMade.prepared run).1.each i p (List.getElem?_eq_some_iff.mpr ⟨by simpa using long, by simpa using here⟩)).2.1

@[agree] theorem plan_agree {flow now request retry} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Flowed flow (alloc.vec.Vec.deref a.packets).val ∧ Planned n o (alloc.vec.Vec.deref a.packets).val ∧ owns o.1.image n flow = true ∧ Twin n A o x y)
      (scalar.host.TransitionState.plan_tcp_attempts g n flow now request retry) (scalar.host.TransitionState.plan_tcp_attempts l n flow now request retry) := by
  unfold scalar.host.TransitionState.plan_tcp_attempts
  walk
  · exact planned ‹_›
  · exact fun p mem => planned ‹_› p mem ▸ ‹owns _ _ _ = _›

@[agree] theorem prepare_attempts_agree {flow now request} (T : Twin n A o g l) (own : owns o.1.image n flow = true ∨ request.retry = none) :
    Agree (Step fun a b x y => a = b ∧ Planned n o (alloc.vec.Vec.deref a.packets).val ∧ Twin n A o x y)
      (scalar.host.TransitionState.prepare_tcp_attempts g n flow now request) (scalar.host.TransitionState.prepare_tcp_attempts l n flow now request) := by
  unfold scalar.host.TransitionState.prepare_tcp_attempts
  rw [select_retry_agree T own]
  walk

@[agree] theorem start_tcp_agree {flow now} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Planned n o (alloc.vec.Vec.deref a.packets).val ∧ Twin n A o x y)
      (scalar.host.TransitionState.start_tcp g n flow now) (scalar.host.TransitionState.start_tcp l n flow now) := by
  unfold scalar.host.TransitionState.start_tcp
  have start : scalar.tcp.Request.START.retry = none := by unfold scalar.tcp.Request.START; rfl
  walk

/-- If a stage starts with TCP segments, their flow starts at `n`. -/
abbrev Opens (n : Node) (o : State × State) : scalar.stage.Publication → Prop
  | .Tcp plan => Planned n o (alloc.vec.Vec.deref plan.packets).val
  | .Bbr step => Planned n o (alloc.vec.Vec.deref step.plan.packets).val
  | _ => True

@[agree] theorem roce_stage_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Opens n o a ∧ Twin n A o x y)
      (scalar.host.TransitionState.start_roce_stage g n parent flow) (scalar.host.TransitionState.start_roce_stage l n parent flow) := by
  unfold scalar.host.TransitionState.start_roce_stage
  walk

@[agree] theorem compute_stage_agree {flow timer} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Opens n o a ∧ Twin n A o x y)
      (scalar.host.TransitionState.start_compute_stage g n parent flow timer) (scalar.host.TransitionState.start_compute_stage l n parent flow timer) := by
  unfold scalar.host.TransitionState.start_compute_stage
  walk

@[agree] theorem wrapped_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Opens n o a ∧ Twin n A o x y)
      (scalar.host.TransitionState.activate_wrapped_stage g n parent flow) (scalar.host.TransitionState.activate_wrapped_stage l n parent flow) := by
  unfold scalar.host.TransitionState.activate_wrapped_stage
  have start : scalar.tcp.Request.START.retry = none := by unfold scalar.tcp.Request.START; rfl
  walk <;> listed

@[agree] theorem emit_agree {emission} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.emit_from_host g n parent emission children) (scalar.host.TransitionState.emit_from_host l n parent emission children) := by
  unfold scalar.host.TransitionState.emit_from_host
  walk

@[agree] theorem stage_progress_agree {cause ordinal activated} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x y)
      (scalar.host.TransitionState.push_stage_progress g n parent cause ordinal activated) (scalar.host.TransitionState.push_stage_progress l n parent cause ordinal activated) := by
  unfold scalar.host.TransitionState.push_stage_progress
  walk; listed

local notation "sender" => scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink
local notation "batch" => scalar.TransitionState.Insts.Days_executorScalarStageBatch

@[agree] theorem segments_agree {S : Bool} {now i} {ps : Slice Packet} (T : Twin n A o g l) (host : n.kind = .Host) (all : Planned n o ps.val) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.tcp.publish_loop S sender g n now ps i) (scalar.tcp.publish_loop S sender l n now ps i) := by
  refine scalar.tcp.publish_loop.fixpoint_induct S sender n now ps (fun f => ∀ g i l, Twin n A o g l → Agree (Step fun _ _ x y => Twin n A o x y) (f g i)
    (scalar.tcp.publish_loop S sender l n now ps i)) Agree.loop₂' (fun f ih g i l T => ?_) g i l T
  rw [scalar.tcp.publish_loop]
  walk; exact all _ (member_slice ‹_›)

@[agree] theorem publish_attempts_agree {S : Bool} {plan} (T : Twin n A o g l) (host : n.kind = .Host) (all : Planned n o (alloc.vec.Vec.deref plan.packets).val) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.install_tcp_attempts S g n parent plan children) (scalar.host.TransitionState.install_tcp_attempts S l n parent plan children) := by
  unfold scalar.host.TransitionState.install_tcp_attempts scalar.tcp.publish
  walk

@[agree] theorem install_bbr_agree {S : Bool} {step : scalar.host.bbr.Step} (T : Twin n A o g l) (host : n.kind = .Host)
    (all : Planned n o (alloc.vec.Vec.deref step.plan.packets).val) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.bbr.TransitionState.install_bbr S g n parent step children) (scalar.host.bbr.TransitionState.install_bbr S l n parent step children) := by
  unfold scalar.host.bbr.TransitionState.install_bbr
  walk

@[agree] theorem host_bbr_agree {S : Bool} {flow input} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.bbr.TransitionState.host_bbr S g n parent flow input children) (scalar.host.bbr.TransitionState.host_bbr S l n parent flow input children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr
  walk

/-- Both engines have the same work for host `n`. -/
abbrev Works (n : Node) (A : Owned) (o : State × State) (x y : State × scalar.stage.Work) : Prop :=
  Twin n A o x.1 y.1 ∧ ∃ p c ch, x.2 = ⟨n, p, c, ch⟩ ∧ y.2 = ⟨n, p, c, ch⟩

@[agree] theorem ready_agree {p c ch} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Works n A o x y) (scalar.stage.Batch.ready batch g ⟨n, p, c, ch⟩) (scalar.stage.Batch.ready batch l ⟨n, p, c, ch⟩) := by
  show Agree _ (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _) (scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready _ _)
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready
  walk <;> listed

@[agree] theorem activate_loop_agree {S : Bool} {p c ch ordinal} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun a b x y => a = b ∧ Works n A o x y) (scalar.stage.activate_loop S batch g ⟨n, p, c, ch⟩ ordinal) (scalar.stage.activate_loop S batch l ⟨n, p, c, ch⟩ ordinal) := by
  refine scalar.stage.activate_loop.fixpoint_induct S batch (fun f => ∀ g w k l, Twin n A o g l ∧ w.node = n → Agree (Step fun a b x y => a = b ∧ Works n A o x y) (f g w k)
    (scalar.stage.activate_loop S batch l w k)) Agree.loop₃' (fun f ih g w k l h => ?_) g _ ordinal l ⟨T, rfl⟩
  obtain ⟨_, p, c, ch⟩ := w
  obtain ⟨T, rfl⟩ := h
  have ih := fun g p c ch k l (T : Twin _ A o g l) => ih g ⟨_, p, c, ch⟩ k l ⟨T, rfl⟩
  rw [scalar.stage.activate_loop]
  walk

@[agree] theorem finish_loop_agree {C : Type} {next : core.ops.function.FnMut C Unit (Option scalar.PendingCollectiveProgress)} {p c ch ordinal t} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Works n A o x y) (scalar.stage.finish_progress_loop batch next g ⟨n, p, c, ch⟩ ordinal t) (scalar.stage.finish_progress_loop batch next l ⟨n, p, c, ch⟩ ordinal t) := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct batch next (fun f => ∀ g w k t l, Twin n A o g l ∧ w.node = n → Agree (Step fun _ _ x y => Works n A o x y) (f g w k t)
    (scalar.stage.finish_progress_loop batch next l w k t)) Agree.loop₄' (fun f ih g w k t l h => ?_) g _ ordinal t l ⟨T, rfl⟩
  obtain ⟨_, p, c, ch⟩ := w
  obtain ⟨T, rfl⟩ := h
  have ih := fun g p c ch k t l (T : Twin _ A o g l) => ih g ⟨_, p, c, ch⟩ k t l ⟨T, rfl⟩
  rw [scalar.stage.finish_progress_loop]
  walk

/-- **Both engines start the same stages.** -/
@[agree] theorem activate_agree {S : Bool} {causes} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.activate_ready_collectives S g n parent causes children)
      (scalar.host.TransitionState.activate_ready_collectives S l n parent causes children) := by
  unfold scalar.host.TransitionState.activate_ready_collectives scalar.host.TransitionState.publish_progress scalar.stage.activate scalar.stage.finish_progress
  walk

end LocalProof
