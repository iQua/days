import Proof.Local.AheadStage
import Proof.Local.Chosen
import Proof.Local.Carried

/-! # The start of a transmission at a host, with and without the telemetry records that are on their way

The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into an outbox. Everything else is the same. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage}

/-- None of the packets that wait at the host has a record on its way there. -/
def Waited (W : Way) (n : Node) (g : State) : Prop :=
  ∀ s, (HostArm.states g.hosts)[(home n).val]? = some s → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = none

@[agree] theorem take_follow {p : event.PayloadId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val p.val = none) :
    Follow (Steps fun a b x y => a = b ∧ (∀ r, a = some r → r.payload.val = p.val) ∧ Beside W net x y) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int k n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk <;> first | contradiction | exact ‹∀ r : hpcc.HpccPacketInt, _ → r.payload.val = _› _ ‹_›

@[agree] theorem send_follow {S : core.result.Result event.NodeId scalar.ExecutionError} {packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = none) :
    Follow (Steps fun _ _ x y => Mailed W net x y ∧ Going S packet y.2)
      (scalar.host.TransitionState.send_host_int true g n S packet none) (scalar.host.TransitionState.send_host_int true k n S packet (some fresh)) := by
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  have stays : Mails net W W fresh.val := .none
  have empty (s packet) : Going s packet (some fresh) := .fresh
  walk <;> (rename_i h; exact h _ rfl)

/-- The host serves a packet that waits there. -/
theorem took {F : core.ops.function.Fn (packet_store.PacketStore scalar.ResidentPacket) event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    {C : Type} {G : core.ops.function.Fn C (event.FlowId × image.PacketKind) Fetch} {c : C} {q : Library.Ids} {at' link busy pending sets credit t r q' busy' pending' credit'}
    (run : scalar.pfc.host.ready Library.queueOps alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G at' link q busy pending sets credit t c =
      ok (.Ok r, q', busy', pending', credit')) : Picks r (· ∈ q.contents) := by
  have ⟨_, _, _, P⟩ := host_ready_agree (F := F) (G := G) (t := t) (t' := t) (fun _ _ => fun _ _ x y _ _ i j => by cases same (x.symm.trans y); cases i; cases j; rfl) _ _ run run _ _ rfl rfl
  exact fun e p h => (P e p h).2.1

@[agree] theorem service_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) (own : Waited W n g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ StoreProof.StoreInv StoreProof.payloadOf x.packets ∧ Picks a (W.host (home n).val ·.val = none))
      (scalar.host.TransitionState.host_service true g n (home n)) (scalar.host.TransitionState.host_service true k n (home n)) := by
  unfold scalar.host.TransitionState.host_service
  walk <;> first | exact store | exact fun _ p h => own _ (‹Given _ _ _ _ _ _ _ _›.one.state) p (took ‹scalar.pfc.host.ready _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ p h)

/-- **The start of a transmission at a host, on two serial states**: the state `g`, and `k`, which is `g` without the records that are on their way.
    The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into the outbox. Everything else is the same, and `k'` is again
    `g'` without the records on their way, to which that record belongs now. -/
@[agree] theorem host_ready_follow {parent : event.Event} {children : alloc.vec.Vec event.Event} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) (own : Waited W n g) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.host.TransitionState.host_tx_ready true false g n parent children none) (scalar.host.TransitionState.host_tx_ready true false k n parent children (some fresh)) := by
  unfold scalar.host.TransitionState.host_tx_ready
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk <;> first
    | exact ‹Picks _ _› _ _ rfl
    | exact Going.told ‹Going _ _ _› (emit_carries ‹_›)

end LocalProof
