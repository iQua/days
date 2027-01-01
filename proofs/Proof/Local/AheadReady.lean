import Proof.Local.AheadStage
import Proof.Local.AheadServe
import Proof.Local.HostReady

/-! # The start of a transmission at a host, with and without the telemetry records that are on their way

The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into an outbox. Everything else is the same.

The call also takes the record of its own packet, so this record must not be on its way. For a packet of the queue that is known. The frame of a
sender is new, and no record is on its way for a packet that the packet table does not have. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)
open StoreProof (StoreInv payloadOf)

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage}

local notation "sink" => scalar.TransitionState.Insts.Days_executorScalarRecordSink

/-- None of the packets that wait at the host has a record on its way there. -/
def Lies (W : Way) (n : Node) (hs : scalar.HostStore) : Prop :=
  ∀ s, (HostArm.states hs)[(home n).val]? = some s → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = none

/-- None of the packets that wait at the host has a record on its way there, and none that the packet table does not have. -/
structure Waited (W : Way) (n : Node) (g : State) : Prop where
  idle : Lies W n g.hosts
  fresh : ∀ p, packets g p = none → W.host (home n).val p = none

theorem Lies.stored {hs hs' : scalar.HostStore} {s v : image.HostState} {j j' : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore}
    (G : Given W.host hs hs' (home n) s j b b') (own : ∀ p ∈ v.queue.contents, W.host (home n).val p.val = none) : Lies W n (b (some (v, j'))) := fun u here p mem => by
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp G.one.state
  rw [G.one.stored, List.getElem?_set_self fits] at here
  cases here; exact own p mem

theorem Lies.lent {hs hs' : scalar.HostStore} {s : image.HostState} {j : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore}
    (I : Lies W n hs) (G : Given W.host hs hs' (home n) s j b b') : ∀ p ∈ s.queue.contents, W.host (home n).val p.val = none := I _ G.one.state

/-! ## The choice -/

/-- The card chooses the same. -/
theorem host_choice_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (I : Lies W n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs, x = { g with hosts := hs } ∧ Beside W net { g with hosts := hs } y ∧ Lies W n hs)
      (scalar.host.TransitionState.host_choice g n (home n)) (scalar.host.TransitionState.host_choice k n (home n)) := by
  unfold scalar.host.TransitionState.host_choice
  walk <;> (have G := ‹Given _ _ _ _ _ _ _ _›; have L := I.lent G; exact Lies.stored G L)

theorem next_round_follow {p : event.PayloadId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (I : Lies W n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs, x = { g with hosts := hs } ∧ Beside W net { g with hosts := hs } y ∧ Lies W n hs)
      (scalar.host.TransitionState.next_round g n (home n) p) (scalar.host.TransitionState.next_round k n (home n) p) := by
  unfold scalar.host.TransitionState.next_round
  walk <;> (have G := ‹Given _ _ _ _ _ _ _ _›; have L := I.lent G; exact Lies.stored G L)

/-! ## The frame of a sender -/

theorem build_frame_follow {parent : event.Event} {place kind : Usize} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} (A : Ahead W g k)
    (whole : g.local_node = none) (same' : g.image = net) (I : Lies W n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs timers k' r, x = ({ g with hosts := hs, superseded_timers := timers }, r) ∧ y = (k', r) ∧ Beside W net { g with hosts := hs, superseded_timers := timers } k' ∧ (W.host (home n).val a.id.val = none → Lies W n hs))
      (scalar.host.pair.TransitionState.build_frame g n parent place kind rows children) (scalar.host.pair.TransitionState.build_frame k n parent place kind rows children) := by
  unfold scalar.host.pair.TransitionState.build_frame scalar.host.TransitionState.supersede
  walk <;> (
    have G := ‹Given _ _ _ _ _ _ _ _›
    have new := ‹W.host _ _ = none›
    have L := I.lent G
    refine Lies.stored G fun p mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact new
    · exact L p mem)

theorem publish_follow {rows : scalar.host.RoceRows} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls fun x y => ∃ rows, x = { g with mechanism_transitions := rows } ∧ Beside W net { g with mechanism_transitions := rows } y)
      (scalar.host.pair.TransitionState.publish_rows g rows) (scalar.host.pair.TransitionState.publish_rows k rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

/-- A packet enters the table, and it was not there. -/
theorem insert_follow {packet : Packet} {time : Option U64} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreInv payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ ∃ ps, x = { g with packets := ps } ∧ Beside W net { g with packets := ps } y ∧ StoreInv payloadOf ps ∧ packets g packet.id.val = none)
      (scalar.TransitionState.insert_packet g packet time) (scalar.TransitionState.insert_packet k packet time) := by
  unfold scalar.TransitionState.insert_packet
  walk <;> first
    | exact (absent 0#u64 store ‹_›).1
    | exact (stepped (StoreProof.shipped_enter_returned _ store packet time 0#u64 ‹_›) ‹_›).1

theorem observe_kept {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ x.hosts = g.hosts ∧ x.packets = g.packets) (scalar.record.observe sink g packet) (scalar.record.observe sink k packet) := by
  unfold scalar.record.observe
  walk <;> rfl

theorem sourced_kept {at' : event.NodeId} {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ x.hosts = g.hosts ∧ x.packets = g.packets)
      (scalar.record.sourced sink g at' packet) (scalar.record.sourced sink k at' packet) := by
  unfold scalar.record.sourced
  have := @observe_kept W
  walk <;> assumption

/-- **A host builds the next frame of a sender.** The packet waits at the front of the queue then, and no record is on its way for it. -/
theorem host_frame_follow {parent : event.Event} {place kind : Usize} {children : alloc.vec.Vec event.Event} (A : Ahead W g k)
    (whole : g.local_node = none) (same' : g.image = net) (store : StoreInv payloadOf g.packets) (own : Waited W n g) :
    Follow (Steps fun a b x y => a = b ∧ x.2 = y.2 ∧ Beside W net x.1 y.1 ∧ StoreInv payloadOf x.1.packets ∧ Lies W n x.1.hosts)
      (scalar.host.pair.TransitionState.host_frame false g n parent place kind children) (scalar.host.pair.TransitionState.host_frame false k n parent place kind children) := by
  have I := own.idle
  unfold scalar.host.pair.TransitionState.host_frame
  have := @build_frame_follow W
  have := @publish_follow W
  have := @insert_follow W
  have := @sourced_kept W
  walk
  exact ‹W.host _ _ = none → Lies _ _ _› (own.fresh _ ‹packets _ _ = none›)

/-! ## The service -/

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

/-- The packet leaves the queue. No record is on its way for it. -/
theorem service_follow {position : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (I : Lies W n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ x.packets = g.packets ∧ W.host (home n).val a.2.val = none)
      (scalar.host.TransitionState.host_service g n (home n) position) (scalar.host.TransitionState.host_service k n (home n) position) := by
  unfold scalar.host.TransitionState.host_service
  walk <;> exact I.lent ‹_› _ ((take_took ‹_›).2 _ rfl).2.1

theorem start_follow {at' : event.NodeId} {p : event.PayloadId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreInv payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y ∧ a.id = p) (scalar.TransitionState.start_transmission g at' p) (scalar.TransitionState.start_transmission k at' p) := by
  unfold scalar.TransitionState.start_transmission
  walk <;> exact started_id store ‹_›

set_option maxHeartbeats 400000 in
theorem serve_follow_host {C : Bool} {parent : event.Event} {position : Usize} {children : alloc.vec.Vec event.Event} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (store : StoreInv payloadOf g.packets) (I : Lies W n g.hosts) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (HostArm.serve true false C g n parent (home n) position children none) (HostArm.serve true false C k n parent (home n) position children (some fresh)) := by
  unfold HostArm.serve
  have := @service_follow W
  have := @start_follow W
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk <;> first
    | exact Going.told ‹Going _ _ _› (emit_carries ‹_›)
    | (rw [‹scalar.TransitionState.packets _ = g.packets›]; exact store)

/-! ## The start -/

/-- **The start of a transmission at a host, on two serial states**: the state `g`, and `k`, which is `g` without the records that are on their way.
    The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into the outbox. Everything else is the same, and `k'` is again
    `g'` without the records on their way, to which that record belongs now. -/
@[agree] theorem host_ready_follow {C : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net)
    (store : StoreInv payloadOf g.packets) (own : Waited W n g) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.host.TransitionState.host_tx_ready true false C g n parent children none) (scalar.host.TransitionState.host_tx_ready true false C k n parent children (some fresh)) := by
  rw [starts_as, starts_as]
  unfold startOf
  have I := own.idle
  have := @host_choice_follow W
  have := @next_round_follow W
  have := @host_frame_follow W
  have := @serve_follow_host W
  have wait (hs) (L : Lies W n hs) : Waited W n { g with hosts := hs } := ⟨L, own.fresh⟩
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  walk
  exact own.fresh _ ‹_›

end LocalProof
