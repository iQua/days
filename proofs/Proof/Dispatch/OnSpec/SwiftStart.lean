import Proof.Dispatch.SwiftImageWitness
import Proof.Swift.Scale

/-! # The first state of the run of one compiled image with Swift

`TransitionState::new` runs here on the image of [SwiftImageWitness.lean](../SwiftImageWitness.lean), on the extracted definitions. It
returns a state, and `new_starts` says that this is the state that the theorems about a run start from. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Small.Swift

/-- A vector is cloned one element after the other. -/
theorem vec_copied {T : Type} {c : core.clone.Clone T} {f : T → T} (each : ∀ a, c.clone a = ok (f a)) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok ⟨lit (v.slice.val.map f)⟩ := by
  have go : ∀ l : List T, ∃ h, List.clone c.clone l = ok ⟨l.map f, h⟩ := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons a l ih =>
      obtain ⟨h, ih⟩ := ih
      refine ⟨by simp, ?_⟩
      unfold List.clone at ih ⊢
      simp only [List.mapM_with_length, each, ih, bind_tc_ok]
      rfl
  obtain ⟨h, run⟩ := go v.slice.val
  unfold alloc.vec.CloneVec.clone Slice.clone
  simp only [run, bind_tc_ok, from_lit]

/-! The clone of a queue has the same packets. Only its wrap point may differ (`Cloned`), so `choose` gives it a name. -/

theorem host_ring (h : image.HostState) : ∃ n, image.HostState.Insts.CoreCloneClone.clone h =
    ok { h with queue := ⟨h.queue.contents, n⟩ } := by
  obtain ⟨⟨_, n⟩, run, rfl⟩ := Cloned.host h
  exact ⟨n, run⟩
theorem queue_ring (q : image.SwitchQueueState) : ∃ n, image.SwitchQueueState.Insts.CoreCloneClone.clone q =
    ok { q with queue := ⟨q.queue.contents, n⟩, pfc := q.pfc.map Cloned.copiedControl } := by
  obtain ⟨⟨_, n⟩, run, rfl⟩ := Cloned.queue q
  exact ⟨n, run⟩
noncomputable def hostRing (h : image.HostState) : Nat := (host_ring h).choose
noncomputable def queueRing (q : image.SwitchQueueState) : Nat := (queue_ring q).choose
noncomputable def hostCopy (h : image.HostState) : image.HostState := { h with queue := ⟨h.queue.contents, hostRing h⟩ }
noncomputable def queueCopy (q : image.SwitchQueueState) : image.SwitchQueueState :=
  { q with queue := ⟨q.queue.contents, queueRing q⟩, pfc := q.pfc.map Cloned.copiedControl }
theorem host_copied : ∀ h : image.HostState, image.HostState.Insts.CoreCloneClone.clone h = ok (hostCopy h) :=
  fun h => (host_ring h).choose_spec
theorem queue_copied : ∀ q : image.SwitchQueueState, image.SwitchQueueState.Insts.CoreCloneClone.clone q = ok (queueCopy q) :=
  fun q => (queue_ring q).choose_spec

noncomputable def switchCopy (s : image.SwitchState) : image.SwitchState :=
  { s with queues := ⟨lit (s.queues.slice.val.map queueCopy)⟩ }
theorem switch_copied (s : image.SwitchState) : image.SwitchState.Insts.CoreCloneClone.clone s = ok (switchCopy s) := by
  unfold image.SwitchState.Insts.CoreCloneClone.clone
  simp [vec_copied (c := image.SwitchQueueState.Insts.CoreCloneClone) queue_copied, lift, core.clone.impls.CloneU64.clone, switchCopy]
theorem hosts_copied (v : alloc.vec.Vec image.HostState) :
    alloc.vec.CloneVec.clone image.HostState.Insts.CoreCloneClone v = ok ⟨lit (v.slice.val.map hostCopy)⟩ := vec_copied host_copied v
theorem switches_copied (v : alloc.vec.Vec image.SwitchState) :
    alloc.vec.CloneVec.clone image.SwitchState.Insts.CoreCloneClone v = ok ⟨lit (v.slice.val.map switchCopy)⟩ := vec_copied switch_copied v

/-- A new vector is empty. -/
theorem bare (T : Type) (n : Usize) : (alloc.vec.Vec.with_capacity T n).slice.val = [] := rfl
theorem no_vec {T : Type} (n : Usize) : alloc.vec.Vec.with_capacity T n = ⟨lit []⟩ := by
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, vslice]

/-- The table of the flow scale is built. Its 130 entries are those of `Swift/Spec.lean`, so none is computed here. -/
theorem table_exists : ∃ rows,
    swift.build_scale_table_loop 66#u64 65536000#u64 0#u64 (Array.repeat 130#usize 0#u64) 0#usize = ok rows := by
  obtain ⟨t, run, _⟩ := SwiftProof.build_scale_table_refines 66#u64 65536000#u64 0#u64 (by decide) (by decide)
  rw [show RustSwift.swift.build_scale_table = swift.build_scale_table by with_unfolding_all rfl] at run
  unfold swift.build_scale_table at run
  obtain ⟨rows, run, _⟩ := Start.bound run
  exact ⟨rows, run⟩
noncomputable def rows : Array U64 130#usize := table_exists.choose
theorem table_built : swift.build_scale_table_loop 66#u64 (UScalar.ofNat 65536000 (by decide)) 0#u64
    (Array.repeat 130#usize 0#u64) 0#usize = ok rows :=
  table_exists.choose_spec

attribute [local congr] lazy
set_option maxHeartbeats 8000000
/-- The shipped constructor returns a state for this image. -/
theorem constructed : ∃ x, scalar.TransitionState.new compiled .Full = ok (.Ok x) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold scalar.TransitionState.new
    evaluate [bare, Sorted.of, sliceOf, core.slice.Slice.sort_unstable, alloc.vec.Vec.into_boxed_slice,
      alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.new,
      alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.is_empty,
      alloc.collections.btree.map.BTreeMapKVGlobal.new, core.result.Result.map_err, no_vec, table_built,
      hosts_copied, switches_copied, hostCopy, queueCopy, switchCopy,
      alloc.collections.btree.map.BTreeMap.is_empty]
    rfl

/-- **The engine starts with this image**: the constructor returns a state, and it is the `Starts` that the theorem
    about the run asks for. -/
theorem first_state : ∃ x, scalar.TransitionState.new compiled .Full = ok (.Ok x) ∧ Start.Starts compiled .Full x := by
  obtain ⟨x, run⟩ := constructed
  exact ⟨x, run, new_starts run⟩
end DispatchProof.Small.Swift
