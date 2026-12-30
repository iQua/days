import Proof.Local.RowsPorts

/-! # Shared reads and scheduler selection with SACK replies in flight -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

/-- A handler returning the same auxiliary output along with its updated state. -/
@[reducible] def Side {α : Type} (R : Owed) (x y : State × α) : Prop :=
  ∃ g k r, x = (g, r) ∧ y = (k, r) ∧ Owing R g k

variable {S : Bool} {R : Owed} {g k : State}

@[agree] theorem flow {id : event.FlowId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.flow g id) (scalar.TransitionState.flow k id) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem link {id : event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.link g id) (scalar.TransitionState.link k id) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem route_target {flow : image.FlowDescriptor} {kind : image.PacketKind} {next : Option event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.route_target g flow kind next) (scalar.TransitionState.route_target k flow kind next) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem lp_behind {flow : image.FlowDescriptor} {kind : image.PacketKind} {route : Slice event.LinkId} {position : Std.Usize} {egress : event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.lp_behind g flow kind route position egress) (scalar.TransitionState.lp_behind k flow kind route position egress) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem next_lp {flow : image.FlowDescriptor} {kind : image.PacketKind} {route : Slice event.LinkId} {egress : event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.next_lp g flow kind route egress) (scalar.TransitionState.next_lp k flow kind route egress) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet {id : event.PayloadId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet g id) (scalar.TransitionState.packet k id) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_egress_link {packet : image.PacketDescriptor} {node : event.NodeId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_egress_link g packet node) (scalar.TransitionState.packet_egress_link k packet node) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_remote_target_for {packet : image.PacketDescriptor} {egress : event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_remote_target_for g packet egress) (scalar.TransitionState.packet_remote_target_for k packet egress) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_remote_target_for_mode {packet : image.PacketDescriptor} {egress : event.LinkId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_remote_target_for_mode S g packet egress) (scalar.TransitionState.packet_remote_target_for_mode S k packet egress) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem slot_state {n : Node} (O : Owing R g k) :
    Follow (Tries fun x y => ∃ s q, x = (home n, s) ∧ y = (home n, { s with queues := q }) ∧
      FilterQueues (R.port (home n).val) s.queues q ∧ g.switch_states.val[(home n).val]? = some s)
      (scalar.TransitionState.switch_slot_and_state g n) (scalar.TransitionState.switch_slot_and_state k n) := by
  unfold scalar.TransitionState.switch_slot_and_state
  walk

@[agree] theorem switch_state {n : Node} (O : Owing R g k) :
    Follow (Tries fun s y => ∃ q, y = { s with queues := q } ∧
      FilterQueues (R.port (home n).val) s.queues q ∧ g.switch_states.val[(home n).val]? = some s)
      (scalar.TransitionState.switch_state g n) (scalar.TransitionState.switch_state k n) := by
  unfold scalar.TransitionState.switch_state
  walk

@[agree] theorem scheduler_queue {n : event.NodeId} {p : Packet} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.scheduler_queue_of g n p) (scalar.TransitionState.scheduler_queue_of k n p) := by
  unfold scalar.TransitionState.scheduler_queue_of
  walk

@[agree] theorem fifo {kind key node i p} {q : image.SwitchQueueState} {F j} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.fifo_record g kind key node i q p)
      (scalar.TransitionState.fifo_record k kind key node i { q with pfc := filterLink F j q.pfc } p) := by
  unfold scalar.TransitionState.fifo_record
  walk

end LocalProof.Rows
