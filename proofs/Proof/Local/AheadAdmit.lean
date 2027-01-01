import Proof.Local.AheadServe
import Proof.Local.AheadPause

/-! # The arrival of a packet at a switch, with and without the telemetry records that are on their way

A switch that drops the packet takes its record from the table of the port. So the record of this packet must not be on its way. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage} {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem admit_credit_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.admit_credit true false g n parent packet i c)
      (scalar.switch.TransitionState.admit_credit true false k n parent packet i c) := by
  unfold scalar.switch.TransitionState.admit_credit
  walk

/-- A port that trims cuts the same packet. It does not touch the telemetry of the port. -/
@[agree] theorem trim_follow {F : Moving} {im q e bytes slot} {packet : Packet} {ps : Packets} (f : Full F (portRecords q.pfc)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ u ps', x = (u, ps') ∧ y = ({ u with pfc := thinControl F u.pfc }, ps') ∧ u.egress_link = q.egress_link ∧ Full F (portRecords u.pfc))
      (scalar.queue.trim im q e packet bytes slot ps) (scalar.queue.trim im { q with pfc := thinControl F q.pfc } e packet bytes slot ps) := by
  obtain ⟨_, _, _, _, kind⟩ := packet
  obtain ⟨link, _, _, _, _, _, _, _⟩ := q
  cases link <;> unfold scalar.queue.trim <;>
  walk

@[agree] theorem decide_follow {TRIM : Bool} {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.decide_arrival true false TRIM g n parent packet i c)
      (scalar.switch.TransitionState.decide_arrival true false TRIM k n parent packet i c) := by
  unfold scalar.switch.TransitionState.decide_arrival
  cases TRIM <;> walk

/-- The queues of a switch that a call only reads. A drop reads the switch again after it wrote to it, and the write belongs to the queues that it had borrowed. -/
structure Looked (F : PortSet) (v v' : alloc.vec.Vec image.SwitchQueueState) : Prop where
  out : Queues F v v'

theorem switch_look {F : Nat → PortSet} {v v' : alloc.vec.Vec image.SwitchState} {i : Usize} (S : Switches F v v') :
    Follow (Calls fun s y => ∃ q, y = { s with queues := q } ∧ Looked (F i.val) s.queues q) (alloc.vec.Vec.index one v i) (alloc.vec.Vec.index one v' i) := fun a run good => by
  obtain ⟨b, two, q, eq, Q, _⟩ := switch_follow S a run good
  exact ⟨b, two, q, eq, ⟨Q⟩⟩

theorem queue_look {F : PortSet} {v v' : alloc.vec.Vec image.SwitchQueueState} {c : Usize} (Q : Looked F v v') :
    Follow (Calls fun q y => y = { q with pfc := thinControl (F c.val) q.pfc }) (alloc.vec.Vec.index one v c) (alloc.vec.Vec.index one v' c) := fun a run good => by
  obtain ⟨b, two, eq, _⟩ := queue_follow Q.out a run good
  exact ⟨b, two, eq⟩

@[agree] theorem drop_follow {C : Bool} {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => Beside W net x y) (scalar.switch.TransitionState.drop_arrival true false C g i c packet)
      (scalar.switch.TransitionState.drop_arrival true false C k i c packet) := by
  unfold scalar.switch.TransitionState.drop_arrival
  have reads := @switch_look
  have looks := @queue_look
  walk <;> first
    | (simp only [control]; done)
    | (rename Full _ (portRecords _) => f; simp only [control] at f; first | exact f.sorted | exact (f.has _ _ (by assumption)).1 | exact (f.has _ _ (by assumption)).2)

@[agree] theorem credit_arrival_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_credit_remote_arrival true false g n parent packet i c children)
      (scalar.switch.TransitionState.switch_credit_remote_arrival true false k n parent packet i c children) := by
  unfold scalar.switch.TransitionState.switch_credit_remote_arrival
  walk

@[agree] theorem queued_follow {TRIM : Bool} {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : ∀ c, W.port (home n).val c packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.queued_arrival true false TRIM g n parent packet children)
      (scalar.switch.TransitionState.queued_arrival true false TRIM k n parent packet children) := by
  unfold scalar.switch.TransitionState.queued_arrival
  cases TRIM <;> walk <;> exact own _

@[agree] theorem switch_arrival_follow {TRIM : Bool} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ c, W.port (home n).val c parent.payload.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_remote_arrival true false TRIM g n parent children)
      (scalar.switch.TransitionState.switch_remote_arrival true false TRIM k n parent children) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival
  cases TRIM <;> walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans (own _)

end LocalProof
