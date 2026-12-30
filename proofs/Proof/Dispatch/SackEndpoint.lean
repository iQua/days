import Proof.Dispatch.Arrival

/-! # Which TCP sender the endpoint probe finds

`sack_endpoint` reads the side tables of one host. A packet that joins the
host's queue changes none of them, in every form of the host store. So the
probe in `host_tcp_initial_send` and the later one in `start_tcp` agree. -/

namespace DispatchProof.TcpSend

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival

/-- The borrowed host is the one that a plain read finds, and a written host is read back. -/
theorem borrowed {hs : scalar.HostStore} {slot : Usize} {h : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (run : scalar.HostStore.entry_mut hs slot = ok (some (h, i), back)) :
    scalar.HostStore.state hs slot = ok (some h) ∧
      ∀ h' i', scalar.HostStore.state (back (some (h', i'))) slot = ok (some h') := by
  have reads : ∀ {ss : alloc.vec.Vec image.HostState} {h}, ss.val[slot.val]? = some h →
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice image.HostState) (alloc.vec.Vec.deref ss) slot = ok (some h) := by
    intro ss h at'
    simp [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref, at']
  cases hs <;> simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
  case Empty => cases same run
  case Local | LocalSwift =>
    split at run
    case isFalse => cases same run
    rename_i first
    cases same run
    exact ⟨by simp [scalar.HostStore.state, first], fun h' i' => by simp [scalar.HostStore.state, first]⟩
  all_goals
    split at run
    case isFalse => cases same run
    split at run
    case isFalse => cases same run
    obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
    obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
    cases same run
    obtain ⟨atA, writeA⟩ := SwitchArm.taken readA
    exact ⟨reads atA, fun h' i' => reads (by
      rw [writeA h', List.getElem?_set_self (List.getElem?_eq_some_iff.mp atA).1])⟩

/-- The probe reads the side tables of the host and nothing else. -/
theorem endpoint_queued {x y : Rust} {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {time : U64}
    (run : scalar.host.TransitionState.enqueue_source_packet x node packet time = ok (.Ok (), y))
    (flow : event.FlowId) (sender : Bool) :
    scalar.sack.TransitionState.sack_endpoint y node flow sender =
      scalar.sack.TransitionState.sack_endpoint x node flow sender := by
  unfold scalar.host.TransitionState.enqueue_source_packet at run
  obtain ⟨⟨r, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨q, _, run⟩ := bound run
  cases same run
  unfold scalar.TransitionState.port_mut at source
  obtain ⟨r, slot, source⟩ := bound source
  cases r with
  | Err e => cases same source
  | Ok k =>
  dsimp only at source
  obtain ⟨⟨o, entry⟩, read, source⟩ := bound source
  cases o with
  | none => cases same source
  | some e =>
  obtain ⟨h, i⟩ := e
  cases same source
  obtain ⟨before, after⟩ := borrowed read
  have here : scalar.TransitionState.host_state x node = ok (.Ok h) := by
    unfold scalar.TransitionState.host_state
    simp only [slot, before, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or]
  unfold scalar.sack.TransitionState.sack_endpoint
  rw [here]
  unfold scalar.TransitionState.host_state
  simp only [scalar.TransitionState.local_state_slot] at slot ⊢
  simp only [slot, after _ i, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or]

end DispatchProof.TcpSend
