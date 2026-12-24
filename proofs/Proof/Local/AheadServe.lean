import Proof.Local.Chosen
import Proof.Local.Carried

/-! # The start of a transmission at a switch, with and without the telemetry records that are on their way

The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into an outbox. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage} {F : Moving} {parent : event.Event} {port : scalar.switch.SwitchPort}

/-! ## The telemetry of a port -/

@[agree] theorem int_drop_follow {int : hpcc.SwitchIntState} {packet : Packet} {first} (f : Full F int.live_int.val) (own : F packet.id.val = none) :
    Follow (Steps fun _ _ x y => y = thinInt F x ∧ Full F x.live_int.val) (scalar.hpcc.switch_int_drop int packet first) (scalar.hpcc.switch_int_drop (thinInt F int) packet first) := by
  unfold scalar.hpcc.switch_int_drop
  walk

@[agree] theorem int_dequeue_follow {at' : event.NodeId} {int : hpcc.SwitchIntState} {packet : Packet} {waiting now first} (f : Full F int.live_int.val) (own : F packet.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ (∀ r, a = some r → r.payload.val = packet.id.val) ∧ y = thinInt F x ∧ Full F x.live_int.val)
      (scalar.hpcc.switch_int_dequeue at' int packet waiting now first) (scalar.hpcc.switch_int_dequeue at' (thinInt F int) packet waiting now first) := by
  unfold scalar.hpcc.switch_int_dequeue
  walk <;> first | contradiction | (cases ‹some _ = some _›; first | rfl | exact ‹∀ r : hpcc.HpccPacketInt, _ = some r → r.payload.val = packet.id.val› _ (taken ‹_›))

@[agree] theorem hpcc_drop_follow {i c : Usize} {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => Beside W net x y) (scalar.switch.TransitionState.switch_hpcc_drop g i c packet) (scalar.switch.TransitionState.switch_hpcc_drop k i c packet) := by
  unfold scalar.switch.TransitionState.switch_hpcc_drop
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem hpcc_dequeue_follow {at' t : event.NodeId} {packet : Packet} {now : U64} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (own : W.port port.state_slot.val port.queue_slot.val packet.id.val = none) :
    Follow (Steps fun _ _ (x y : State × Option Outgoing) => Mailed W net x y ∧ Going (.Ok t) packet y.2)
      (scalar.switch.TransitionState.switch_hpcc_dequeue g at' port t packet now none) (scalar.switch.TransitionState.switch_hpcc_dequeue k at' port t packet now (some fresh)) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := packet
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue
  have stays : Mails net W W fresh.val := .none
  have empty (s packet) : Going s packet (some fresh) := .fresh
  cases kind <;> walk <;> first | exact ‹Going _ _ _› | (rename_i h; exact h _ rfl)

@[asks] theorem metered {int : Option hpcc.SwitchIntState} : core.option.Option.is_some (int.map (thinInt F)) = core.option.Option.is_some int := by cases int <;> rfl

@[agree] theorem launch_follow {packet : Packet} {t : core.result.Result event.NodeId scalar.ExecutionError} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (own : W.port port.state_slot.val port.queue_slot.val packet.id.val = none) :
    Follow (Steps fun a b (x y : State × Option Outgoing) => a = b ∧ Mailed W net x y ∧ ∀ c, Announces b c → Announced y.2 c)
      (scalar.switch.TransitionState.launch true g n parent port packet t none) (scalar.switch.TransitionState.launch true k n parent port packet t (some fresh)) := by
  unfold scalar.switch.TransitionState.launch
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk <;> exact Going.told ‹Going _ _ _› ‹_›

/-! ## The service -/

/-- None of the packets that wait at the port `c` of the switch in slot `i` has a record on its way there. -/
def Quiet (W : Way) (i c : Nat) (g : State) : Prop :=
  ∀ s u, g.switch_states.val[i]? = some s → s.queues.val[c]? = some u → ∀ p ∈ u.queue.contents, W.port i c p.val = none

/-- The packet that the port serves has no record on its way there. -/
abbrev Clear (F : Moving) (r : Option scalar.switch.ServedPacket) : Prop := ∀ v, r = some v → F v.packet.id.val = none

theorem Quiet.lent {i c : Usize} {v' : alloc.vec.Vec image.SwitchState} {w' : alloc.vec.Vec image.SwitchQueueState} {s u b b' d d'} (own : Quiet W i.val c.val g)
    (S : Site g.switch_states v' i s b b') (B : Bay s.queues w' c u d d') {p : event.PayloadId} (mem : p ∈ u.queue.contents) : W.port i.val c.val p.val = none :=
  own _ _ S.here B.here p mem

/-- The scan for the first packet that may leave finds one that waits there. -/
@[agree] theorem first_eligible_follow {slot at' : Usize} {u : image.SwitchQueueState} {pfc} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries fun a b => a = b ∧ ∀ j p, a.1 = some (j, p) → p ∈ u.queue.contents)
      (scalar.switch.TransitionState.pfc_first_eligible g n slot at' u pfc) (scalar.switch.TransitionState.pfc_first_eligible k n slot at' u pfc) := by
  rintro r run ⟨⟨a, m⟩, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq⟩ := switch_pfc_first_eligible_follow A whole same' _ run ⟨_, rfl⟩
  cases i
  exact ⟨b, two, _, b', rfl, j, eq, fun j p is => by dsimp only at is; subst is; exact List.mem_of_getElem? (eligible_place run)⟩

@[agree] theorem serve_first_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve_first true false g n parent port) (scalar.switch.TransitionState.serve_first true false k n parent port) := by
  unfold scalar.switch.TransitionState.serve_first
  walk <;> first | contradiction | (
            cases ‹some _ = some _›
            exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans (own _ _ ‹_› ‹_› _ (‹∀ j p, _ = some (j, p) → p ∈ _› _ _ rfl)))

@[agree] theorem serve_head_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve_head false g parent port) (scalar.switch.TransitionState.serve_head false k parent port) := by
  unfold scalar.switch.TransitionState.serve_head
  walk <;> first | contradiction | (
            cases ‹some _ = some _›
            exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans
              (own.lent ‹_› ‹_› (List.mem_of_head? (read_head ‹alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head _ = _›))))

@[agree] theorem eligible_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ ∀ v ∈ a.packets.val, W.port port.state_slot.val port.queue_slot.val v.id.val = none)
      (scalar.switch.TransitionState.eligible_packets true g port) (scalar.switch.TransitionState.eligible_packets true k port) := by
  unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
  walk <;> exact offered_from (P := fun a => W.port port.state_slot.val port.queue_slot.val a.id.val = none)
    (fun p mem a run => (congrArg _ (congrArg UScalar.val (read_id store run))).trans (own _ _ ‹_› ‹_› p mem)) ‹_› _ ‹_›

@[agree] theorem serve_round_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve_round_robin true false g n parent port) (scalar.switch.TransitionState.serve_round_robin true false k n parent port) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  walk <;> first | contradiction | (cases ‹some _ = some _›; exact ‹∀ v ∈ (_ : List Packet), W.port port.state_slot.val port.queue_slot.val v.id.val = none› _ (service_from ‹_›))

@[agree] theorem serve_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve true false g n parent port) (scalar.switch.TransitionState.serve true false k n parent port) := by
  unfold scalar.switch.TransitionState.serve
  walk

/-! ## The handler -/

/-- The records of a service leave the packets as they are. -/
@[agree] theorem observe_store_follow {slot : Usize} {packet : Packet} {plan row} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ StoreProof.StoreInv StoreProof.payloadOf x.packets)
      (scalar.switch.TransitionState.observe_service g n parent slot packet plan row) (scalar.switch.TransitionState.observe_service k n parent slot packet plan row) := by
  rintro ⟨r, x⟩ run ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, B⟩ := switch_observe_service_follow A whole same' _ run ⟨a, rfl⟩
  obtain ⟨_, rfl⟩ := SwitchReady.observed run
  exact ⟨b, two, a', b', i, j, eq, B, store⟩

variable {children : alloc.vec.Vec event.Event}

@[agree] theorem credit_ready_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.switch.TransitionState.switch_credit_tx_ready true false g n parent port children none)
      (scalar.switch.TransitionState.switch_credit_tx_ready true false k n parent port children (some fresh)) := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk <;> first
    | exact own.lent ‹_› ‹_› (credit_from ‹_›)
    | exact ‹∀ c, Announces _ c → Announced _ c› _ ‹_›

@[agree] theorem switch_ready_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ c, Quiet W (home n).val c g) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.switch.TransitionState.switch_tx_ready_with true false g n parent children none)
      (scalar.switch.TransitionState.switch_tx_ready_with true false k n parent children (some fresh)) := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk <;> first
    | exact own _
    | exact ‹Clear _ _› _ rfl
    | exact ‹∀ c, Announces _ c → Announced _ c› _ ‹_›

end LocalProof
