import Proof.Local.Chosen
import Proof.Local.Carried
import Proof.Local.SwitchHandover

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

/-- The telemetry of a port with SACK is an option. What the last call left in it still has all records on their way. -/
macro "kept_full" : tactic => `(tactic| first
  | exact (‹Full _ _› : Full _ _).sorted
  | exact ((‹Full _ _› : Full _ _).has _ _ ‹_›).1
  | exact ((‹Full _ _› : Full _ _).has _ _ ‹_›).2)

@[agree] theorem hpcc_drop_follow {i c : Usize} {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => Beside W net x y) (scalar.switch.TransitionState.switch_hpcc_drop g i c packet) (scalar.switch.TransitionState.switch_hpcc_drop k i c packet) := by
  unfold scalar.switch.TransitionState.switch_hpcc_drop
  walk <;> kept_full

set_option maxHeartbeats 1600000 in
@[agree] theorem hpcc_dequeue_follow {at' t : event.NodeId} {packet : Packet} {now : U64} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (own : W.port port.state_slot.val port.queue_slot.val packet.id.val = none) :
    Follow (Steps fun _ _ (x y : State × Option Outgoing) => Mailed W net x y ∧ Going (.Ok t) packet y.2)
      (scalar.switch.TransitionState.switch_hpcc_dequeue g at' port t packet now none) (scalar.switch.TransitionState.switch_hpcc_dequeue k at' port t packet now (some fresh)) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := packet
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue
  have stays : Mails net W W fresh.val := .none
  have empty (s packet) : Going s packet (some fresh) := .fresh
  cases kind <;> walk <;> first | exact ‹Going _ _ _› | kept_full | (rename_i h; exact h _ rfl)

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
  ∀ s u, g.switch_states.val[i]? = some s → s.queues.val[c]? = some u → ∀ p ∈ Completion.waitingPackets u, W.port i c p.val = none

/-- The packet that the port serves has no record on its way there. -/
abbrev Clear (F : Moving) (r : Option scalar.switch.ServedPacket) : Prop := ∀ v, r = some v → F v.packet.id.val = none

theorem Quiet.lent {i c : Usize} {v' : alloc.vec.Vec image.SwitchState} {w' : alloc.vec.Vec image.SwitchQueueState} {s u b b' d d'} (own : Quiet W i.val c.val g)
    (S : Site g.switch_states v' i s b b') (B : Bay s.queues w' c u d d') {p : event.PayloadId} (mem : p ∈ u.queue.contents) : W.port i.val c.val p.val = none :=
  own _ _ S.here B.here p (List.mem_append_right _ mem)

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
            exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans (own _ _ ‹_› ‹_› _ (List.mem_append_right _ (‹∀ j p, _ = some (j, p) → p ∈ _› _ _ rfl))))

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
    (fun p mem a run => (congrArg _ (congrArg UScalar.val (read_id store run))).trans (own _ _ ‹_› ‹_› p (List.mem_append_right _ mem))) ‹_› _ ‹_›

@[agree] theorem serve_round_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve_round_robin true false g n parent port) (scalar.switch.TransitionState.serve_round_robin true false k n parent port) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  walk <;> first | contradiction | (cases ‹some _ = some _›; exact ‹∀ v ∈ (_ : List Packet), W.port port.state_slot.val port.queue_slot.val v.id.val = none› _ (service_from ‹_›))

/-- The headers of cut packets leave first. The head of their queue is one of the packets that wait. -/
@[agree] theorem serve_high_follow {p : event.PayloadId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (free : W.port port.state_slot.val port.queue_slot.val p.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ W.port port.state_slot.val port.queue_slot.val a.packet.id.val = none)
      (scalar.switch.TransitionState.serve_high false g parent port p) (scalar.switch.TransitionState.serve_high false k parent port p) := by
  unfold scalar.switch.TransitionState.serve_high
  walk <;> exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans free

theorem trim_state_kept {F : Moving} {q : image.SwitchQueueState} :
    Follow (Calls fun x y => x = y ∧ q.trim_state = ok x) (image.SwitchQueueState.trim_state q) (image.SwitchQueueState.trim_state { q with pfc := thinControl F q.pfc }) := fun a run good => by
  obtain ⟨b, two, rfl⟩ := trim_state_follow a run good
  exact ⟨_, two, rfl, run⟩

@[agree] theorem serve_follow {TRIM : Bool} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Quiet W port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ Clear (W.port port.state_slot.val port.queue_slot.val) a)
      (scalar.switch.TransitionState.serve true false TRIM g n parent port) (scalar.switch.TransitionState.serve true false TRIM k n parent port) := by
  unfold scalar.switch.TransitionState.serve
  have reads := fun F q => @trim_state_kept F q
  walk <;> first
    | exact own _ _ ‹_› ‹_› _ (header_waits ‹_› ‹_›)
    | (cases ‹some _ = some _›; assumption)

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

@[agree] theorem put_sack_follow {id row} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.sack.TransitionState.put_sack g n id row) (scalar.sack.TransitionState.put_sack k n id row) := by
  unfold scalar.sack.TransitionState.put_sack scalar.sack.TransitionState.live_sack
  walk <;> (rename Full _ (portRecords _) => f; simp only [control] at f; first | exact f.sorted | exact (f.has _ _ (by assumption)).1 | exact (f.has _ _ (by assumption)).2)

@[agree] theorem take_sack_follow {id bit} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.sack.TransitionState.take_sack g n id bit) (scalar.sack.TransitionState.take_sack k n id bit) := by
  unfold scalar.sack.TransitionState.take_sack scalar.sack.TransitionState.live_sack
  walk <;> (rename Full _ (portRecords _) => f; simp only [control] at f; first | exact f.sorted | exact (f.has _ _ (by assumption)).1 | exact (f.has _ _ (by assumption)).2)

@[agree] theorem forward_sack_follow {target : core.result.Result event.NodeId scalar.ExecutionError} {p : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.sack.TransitionState.forward_sack g n target p) (scalar.sack.TransitionState.forward_sack k n target p) := by
  unfold scalar.sack.TransitionState.forward_sack
  walk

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

/-- The mark at departure keeps the number of the packet. -/
@[agree] theorem marked_kept {x y : State} {p : Packet} {q : event.PayloadId} (A : Ahead W x y) (whole : x.local_node = none) (same' : x.image = net) :
    Follow (Steps fun a b x y => a = b ∧ a.id = p.id ∧ Beside W net x y) (scalar.record.marked scalar.TransitionState.Insts.Days_executorScalarRecordSink x q p)
      (scalar.record.marked scalar.TransitionState.Insts.Days_executorScalarRecordSink y q p) := by
  rintro ⟨r, x'⟩ run ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, B⟩ := marked_follow A whole same' _ run ⟨a, rfl⟩
  cases i
  refine ⟨b, two, a, b', rfl, j, eq, ?_, B⟩
  unfold scalar.record.marked at run
  obtain ⟨⟨o, back⟩, _, run⟩ := bound run
  cases o <;> cases same run
  rfl

@[agree] theorem mark_leaving_follow {packet : Packet} {policy} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' d, x = (g', d) ∧ y = (k', d) ∧ d.id = packet.id ∧ Beside W net g' k')
      (scalar.switch.TransitionState.mark_leaving g parent port packet policy) (scalar.switch.TransitionState.mark_leaving k parent port packet policy) := by
  unfold scalar.switch.TransitionState.mark_leaving
  walk <;> first | assumption | rfl

@[agree] theorem switch_ready_follow {TRIM : Bool} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ c, Quiet W (home n).val c g) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.switch.TransitionState.switch_tx_ready_with true false TRIM g n parent children none)
      (scalar.switch.TransitionState.switch_tx_ready_with true false TRIM k n parent children (some fresh)) := by
  rw [switches_as, switches_as]
  unfold switchOf closes
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  cases TRIM <;> simp only [HostArm.SackTable.carries_eq, bind_ok, if_true, Bool.false_eq_true, if_false] <;> walk <;> first
    | exact own _
    | exact (congrArg _ (congrArg UScalar.val ‹_ = _›)).trans (‹Clear _ _› _ rfl)
    | exact ‹Clear _ _› _ rfl
    | exact ‹∀ c, Announces _ c → Announced _ c› _ ‹_›

end LocalProof
