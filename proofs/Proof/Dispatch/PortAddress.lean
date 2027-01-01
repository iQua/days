import Proof.Dispatch.SwitchReady

/-! # Both switch lookups address the owner's slot -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime Completion

theorem port_address {x : Rust} {node : image.NodeDescriptor} {payload : event.PayloadId}
    {a b : Usize} (whole : x.local_node = none)
    (run : scalar.TransitionState.switch_port x node payload = ok (.Ok (a, b))) :
    a.val = node.state_slot.val := by
  unfold scalar.TransitionState.switch_port at run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.switch_slot_and_state scalar.TransitionState.local_state_slot
    scalar.state_slot at look
  simp only [whole, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at look
  split at look
  swap
  · cases same look; stopped run
  obtain ⟨state, read, look⟩ := bound look
  cases same look
  kept run
  change (if alloc.vec.Vec.len state.queues = 1#usize then _ else _) = _ at run
  split at run
  · cases same run; simp
  unfold scalar.TransitionState.routed_port at run
  obtain ⟨r, _, run⟩ := bound run
  cases r
  swap
  · stopped run
  kept run
  obtain ⟨egress, _, run⟩ := bound run
  cases egress
  swap
  · stopped run
  kept run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  dsimp only at run
  split at run <;> cases same run
  simp

end DispatchProof.SwitchReady
