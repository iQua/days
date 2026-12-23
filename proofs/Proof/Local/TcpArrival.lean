import Proof.Local.HostStage
import Proof.Dispatch.HostReplies

/-! # TCP packets arrive at a host -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {p : Packet} {DCTCP : Bool}

/-- **A data packet of TCP arrives at a host.** -/
@[agree] theorem data_arrival_agree {header} (T : Twin n A o g l) (mine : A p.id.val) (out : p.id.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_tcp_data_arrival false DCTCP g n parent p header children)
      (scalar.host.TransitionState.host_tcp_data_arrival false DCTCP l n parent p header children) := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival
  walk
  · listed
  · apply Borrow.out (out := out)
    · assumption
    · rfl
    · exact ⟨_, rfl, by listed⟩
    · rfl

/-- An acknowledgment completes the pairs of a stage in both engines. -/
@[agree] theorem pair_agree {ack number origin bytes causes} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.complete_pair g n ack number origin bytes causes) (scalar.host.TransitionState.complete_pair l n ack number origin bytes causes) := by
  unfold scalar.host.TransitionState.complete_pair
  walk <;> listed

/-- **An acknowledgment of TCP arrives at a host.** -/
@[agree] theorem ack_arrival_agree {header} (T : Twin n A o g l) (mine : A p.id.val) (out : p.id.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_tcp_ack_arrival false DCTCP g n parent p header children)
      (scalar.host.TransitionState.host_tcp_ack_arrival false DCTCP l n parent p header children) := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival
  walk

/-- A packet of TCP. -/
inductive Tcp : image.PacketKind → Prop
  | data {h} : Tcp (.TcpData h)
  | ack {h} : Tcp (.TcpAck h)

/-- The packet that arrived is the same in both engines. -/
theorem Twin.arrived (T : Twin n A o g l) {id : event.PayloadId} (mine : A id.val) {y} (here : packets l id.val = some y) :
    (∃ x, packets g id.val = some x ∧ x.descriptor = y.descriptor) ∧ y.descriptor.id = id := by
  obtain ⟨x, h, C⟩ := (T.held id.val).copy y here
  refine ⟨⟨x, h, (C.exact ((T.moved id.val).idle mine y here)).1⟩, ?_⟩
  unfold packets StoreProof.specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.lstore _ r i)

/-- **A TCP packet arrives at a host.** -/
theorem tcp_arrival_agree {HPCC : Bool} (T : Twin n A o g l) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (tcp : ∀ y, packets l parent.payload.val = some y → Tcp y.descriptor.kind) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_remote_arrival HPCC false g n parent children) (scalar.host.TransitionState.host_remote_arrival HPCC false l n parent children) := by
  rintro ⟨_, g', c⟩ ⟨_, l', c'⟩ serial local' _ _ rfl rfl
  obtain ⟨y, here⟩ := HostArm.arrival_stored T.lstore local'
  obtain ⟨⟨x, there, same⟩, key⟩ := T.arrived mine here
  have mine : A y.descriptor.id.val := by rw [key]; exact mine
  have out : y.descriptor.id.val ∉ waiting l := by rw [key]; exact out
  cases kind : y.descriptor.kind <;> have one := kind ▸ tcp y here <;> cases one
  · obtain ⟨f, look, _, one⟩ := HostArm.tcp_data_routed T.store there (by rw [same]; exact kind) serial
    obtain ⟨f', look', _, two⟩ := HostArm.tcp_data_routed T.lstore here kind local'
    rw [T.net, ← same] at look'
    cases Completion.same (look.symm.trans look')
    rw [same] at one
    exact data_arrival_agree T mine out _ _ one two _ _ rfl rfl
  · obtain ⟨f, look, _, one⟩ := HostArm.tcp_ack_routed T.store there (by rw [same]; exact kind) serial
    obtain ⟨f', look', _, two⟩ := HostArm.tcp_ack_routed T.lstore here kind local'
    rw [T.net, ← same] at look'
    cases Completion.same (look.symm.trans look')
    rw [same] at one
    exact ack_arrival_agree T mine out _ _ one two _ _ rfl rfl

/-- **An arrival of a TCP packet at host `n` does the same on the state of its worker**: the same events, the
    same records, and the worker's state is still the part of the serial state. `fresh`: the worker took the
    packet with the count 0. `out`: a packet that arrives does not wait at the host. -/
theorem tcp_arrival_same {HPCC : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (free : g.spray = none)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (tcp : ∀ y, packets l parent.payload.val = some y → Tcp y.descriptor.kind)
    (serial : scalar.host.TransitionState.host_remote_arrival HPCC false g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival HPCC false l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (· = parent.payload.val) (g, l) g' l' :=
  (tcp_arrival_agree (P.twin free (· = parent.payload.val) fun _ h => h ▸ fresh) rfl out tcp _ _ serial local' _ _ rfl rfl).symm

/-- **An arrival of a TCP packet at another host keeps the part of `n`.** -/
theorem tcp_arrival_elsewhere {m : Node} {k k' : State} {HPCC : Bool} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (free : g.spray = none) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (tcp : ∀ y, packets k parent.payload.val = some y → Tcp y.descriptor.kind)
    (serial : scalar.host.TransitionState.host_remote_arrival HPCC false g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival HPCC false k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (tcp_arrival_same Q free fresh out tcp serial local').2.keeps P free apart share fun _ h => h ▸ away

end LocalProof
