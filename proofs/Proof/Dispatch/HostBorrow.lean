import Proof.Dispatch.HostChoice
import Proof.Dispatch.HostState
import Proof.Dispatch.SourceTick

/-! # The borrow of one queue pair

A handler that works on one flow of a host borrows that flow's first pair. `lent` says
what the borrow reads and writes, for every shape of the host store. The timeouts and the
arrival of feedback use it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- The host after the view `w` is written back at `position`. -/
def written (s : image.HostState) (position : Usize) (w : scalar.SourceView) : image.HostState :=
  { s with
    generators := s.generators.set position w.generator, next_payload_seq := w.next_payload_seq
    sourced_packets := w.sourced_packets, pfc := w.pfc, roce_selective := w.selective
    queue := w.port.queue
    tx_ready_pending := w.port.tx_ready_pending, next_origin_seq := w.port.next_origin_seq }

/-- What `flow_source_mut` lends, and what its write-back leaves. -/
structure Lent (x : Rust) (slot : Nat) (flow : event.FlowId) (position : Usize) (s : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState)
    (back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust) :
    Prop where
  state : (states x.hosts)[slot]? = some s
  index : (indices x.hosts)[slot]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  back : ∀ w, ∃ hs, back (.Ok (some (position, w))) = { x with hosts := hs } ∧
    indices hs = indices x.hosts ∧ states hs = (states x.hosts).set slot (written s position w)

theorem lent {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {position : Usize} {v : scalar.SourceView}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (whole : x.local_node = none)
    (run : scalar.TransitionState.flow_source_mut x node flow = ok (.Ok (some (position, v)), back)) :
    ∃ s i g, Lent x node.state_slot.val flow position s i g back ∧ v = SourceTick.view s g x.packets := by
  unfold scalar.TransitionState.flow_source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases o1 with
  | none => cases same run
  | some found =>
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨generatorAt, generatorPut⟩ := taken generator
  refine ⟨s, i, g, ⟨at' ▸ E.state, at' ▸ E.index, first, generatorAt, fun w => ⟨_, rfl, ?_, ?_⟩⟩, rfl⟩
  · rw [E.indexed]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
    exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)
  · rw [E.stored, at']
    have put : putGenerator w.generator = s.generators.set position w.generator :=
      alloc.vec.Vec.ext _ _ ((generatorPut w.generator).trans (by simp))
    simp only [written, ← put]

end DispatchProof.HostArm
