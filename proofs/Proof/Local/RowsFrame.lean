import Proof.Local.RowsArrival
import Proof.Local.HostReady

/-! # Queued packets and freshly built frames at a ready host -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)
open StoreProof (StoreInv payloadOf)

variable {S : Bool} {R : Owed} {g k : State} {n : Node}

local notation "sink" => scalar.TransitionState.Insts.Days_executorScalarRecordSink

/-- None of the packets that wait at the host has a row on its way there. -/
def Lies (R : Owed) (n : Node) (hs : scalar.HostStore) : Prop :=
  ∀ s, (HostArm.states hs)[(home n).val]? = some s → ∀ p ∈ s.queue.contents, R.at n p.val = none

/-- None of the packets that wait at the host has a row on its way there, and none that the packet table does not have. -/
structure Waited (R : Owed) (n : Node) (g : State) : Prop where
  idle : Lies R n g.hosts
  fresh : ∀ p, packets g p = none → R.at n p = none

theorem Lies.stored {hs hs' : scalar.HostStore} {s v : image.HostState} {j j' : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore}
    (G : HostLoan hs hs' (home n) s j b b') (own : ∀ p ∈ v.queue.contents, R.at n p.val = none) : Lies R n (b (some (v, j'))) := fun u here p mem => by
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp G.left.state
  rw [G.left.stored, List.getElem?_set_self fits] at here
  cases here; exact own p mem

theorem Lies.lent {hs hs' : scalar.HostStore} {s : image.HostState} {j : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore}
    (I : Lies R n hs) (G : HostLoan hs hs' (home n) s j b b') : ∀ p ∈ s.queue.contents, R.at n p.val = none := I _ G.left.state

/-! ## The choice -/

/-- The card chooses the same. -/
theorem host_choice (O : Owing R g k) (I : Lies R n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs, x = { g with hosts := hs } ∧ Owing R { g with hosts := hs } y ∧ Lies R n hs)
      (scalar.host.TransitionState.host_choice g n (home n)) (scalar.host.TransitionState.host_choice k n (home n)) := by
  unfold scalar.host.TransitionState.host_choice
  walk; (have G := ‹HostLoan _ _ _ _ _ _ _›; have L := I.lent G; exact Lies.stored G L)

theorem next_round {p : event.PayloadId} (O : Owing R g k) (I : Lies R n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs, x = { g with hosts := hs } ∧ Owing R { g with hosts := hs } y ∧ Lies R n hs)
      (scalar.host.TransitionState.next_round g n (home n) p) (scalar.host.TransitionState.next_round k n (home n) p) := by
  unfold scalar.host.TransitionState.next_round
  walk <;> (have G := ‹HostLoan _ _ _ _ _ _ _›; have L := I.lent G; exact Lies.stored G L)

/-! ## The frame of a sender -/

theorem build_frame {parent : event.Event} {place kind : Usize} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} (O : Owing R g k)
    (I : Lies R n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ ∃ hs timers k' r, x = ({ g with hosts := hs, superseded_timers := timers }, r) ∧ y = (k', r) ∧ Owing R { g with hosts := hs, superseded_timers := timers } k' ∧ (R.at n a.id.val = none → Lies R n hs))
      (scalar.host.pair.TransitionState.build_frame g n parent place kind rows children) (scalar.host.pair.TransitionState.build_frame k n parent place kind rows children) := by
  unfold scalar.host.pair.TransitionState.build_frame scalar.host.TransitionState.supersede
  walk <;> (
    have G := ‹HostLoan _ _ _ _ _ _ _›
    have new := ‹R.at _ _ = none›
    have L := I.lent G
    refine Lies.stored G fun p mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact new
    · exact L p mem)

theorem publish {rows : scalar.host.RoceRows} (O : Owing R g k) :
    Follow (Calls fun x y => ∃ rows, x = { g with mechanism_transitions := rows } ∧ Owing R { g with mechanism_transitions := rows } y)
      (scalar.host.pair.TransitionState.publish_rows g rows) (scalar.host.pair.TransitionState.publish_rows k rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

/-- A packet enters the table, and it was not there. -/
theorem insert_fresh {packet : Packet} {time : Option U64} (O : Owing R g k) (store : StoreInv payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ ∃ ps, x = { g with packets := ps } ∧ Owing R { g with packets := ps } y ∧ StoreInv payloadOf ps ∧ packets g packet.id.val = none)
      (scalar.TransitionState.insert_packet g packet time) (scalar.TransitionState.insert_packet k packet time) := by
  unfold scalar.TransitionState.insert_packet
  walk <;> first
    | exact (absent 0#u64 store ‹_›).1
    | exact (stepped (StoreProof.shipped_enter_returned _ store packet time 0#u64 ‹_›) ‹_›).1

theorem observe_kept {packet : Packet} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ x.hosts = g.hosts ∧ x.packets = g.packets) (scalar.record.observe sink g packet) (scalar.record.observe sink k packet) := by
  unfold scalar.record.observe
  walk

theorem sourced_kept {at' : event.NodeId} {packet : Packet} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ x.hosts = g.hosts ∧ x.packets = g.packets)
      (scalar.record.sourced sink g at' packet) (scalar.record.sourced sink k at' packet) := by
  unfold scalar.record.sourced
  have := @observe_kept R
  walk

/-- Spray and PLB commit their choice in a separate store. -/
theorem spray_kept {flow payload now} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ ∃ v, x = { g with spray := v } ∧ Owing R { g with spray := v } y)
      (scalar.TransitionState.spray_commit_injection g flow payload now)
      (scalar.TransitionState.spray_commit_injection k flow payload now) := by
  unfold scalar.TransitionState.spray_commit_injection
  walk

set_option maxHeartbeats 650000 in
/-- **A host builds the next frame of a sender.** The packet waits at the front of the queue then, and no row is on its way for it. -/
theorem host_frame {parent : event.Event} {place kind : Usize} {children : alloc.vec.Vec event.Event} (O : Owing R g k)
    (store : StoreInv payloadOf g.packets) (own : Waited R n g) :
    Follow (Steps fun a b x y => a = b ∧ x.2 = y.2 ∧ Owing R x.1 y.1 ∧ StoreInv payloadOf x.1.packets ∧ Lies R n x.1.hosts)
      (scalar.host.pair.TransitionState.host_frame S g n parent place kind children) (scalar.host.pair.TransitionState.host_frame S k n parent place kind children) := by
  have I := own.idle
  unfold scalar.host.pair.TransitionState.host_frame
  have := @build_frame R
  have := @publish R
  have := @insert_fresh R
  have := @sourced_kept R
  have := @spray_kept R
  walk
  all_goals exact ‹R.at _ _ = none → Lies _ _ _› (own.fresh _ ‹packets _ _ = none›)


end LocalProof.Rows
