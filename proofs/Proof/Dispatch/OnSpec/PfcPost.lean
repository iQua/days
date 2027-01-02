import Proof.Dispatch.OnSpec.PfcProjection
import Proof.Dispatch.OnSpec.DepthLine

/-! # Comparing a successor with the installed switch port

The queue discipline need not append a packet at the tail. Compare
payload and length for the busy packet and up to permutation for base
waiters. Compare the physical queue in full order, including the flow,
class and incoming link. The counters and cursor belong to the switch
and are shared by its ports. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptivePfcSpec (State)
open RailSpec (Node)
open PfcControl.SwitchRole (Traffic)

def DifferentPort (before after : State) (out : Node) : Prop :=
  ∀ n, n ≠ out → after.base.port n = before.base.port n ∧ after.waiting n = before.waiting n ∧
    after.held n = before.held n ∧ after.monitor n = before.monitor n

def sizes (line : List Traffic) := line.map fun t => (t.payload, t.bytes)
def lengthsOf (packets : List QueueSpec.Packet) := packets.map fun x => (x.payload, x.bytes)

structure Matches (st : State) (via : HostArm.Paths) (n : Node) (v : View) : Prop where
  parallel : (sizes (st.waiting n)).Perm (lengthsOf (st.base.port n).waiting)
  physical : ∃ q, v.privateState.rest.queues = [q] ∧ st.waiting n = waiting via q v ∧
    st.held n = held q ∧ st.monitor n = monitor q
  service : (st.base.port n).busy.map (fun x => (x.payload, x.bytes)) =
    v.committedService.head?.map (fun id => (id, sizeOfCopy v.privateState.serving.head?.join))
  ready : (st.base.port n).ready = v.privateState.wake
  dropped : (st.base.port n).dropped = v.privateState.rest.dropped.val
  departed : (st.base.port n).departed = v.privateState.departed
  cursor : st.cursor = v.privateState.cursor

/-- The part of a landing observed at one port, after the side records
    have been written and the full waiting interval has been spliced in. -/
structure Applied (v w : View) (a : Raw) (b : Landing Kept) : Prop where
  ids : w.serviceQueue = b.queue a v.serviceQueue
  line : w.privateState.waiting = b.waiting v.privateState.waiting
  busy : w.committedService = v.committedService
  serving : w.privateState.serving = v.privateState.serving
  wake : w.privateState.wake = b.wake
  fields : ∀ q, b.rest.queues = [q] → w.privateState.rest.queues = [q]
  net : w.privateState.rest.net = v.privateState.rest.net
  dropped : w.privateState.rest.dropped = b.rest.dropped
  departed : w.privateState.departed = v.privateState.departed
  cursor : w.privateState.cursor = v.privateState.cursor + b.rows.length

variable {st : State} {n : Node} {q u : image.SwitchQueueState} {via : HostArm.Paths}
    {a : Raw} {v w : View} {b : Landing Kept}

theorem busy (q : image.SwitchQueueState) (v : View) :
    (queue q v).busy.map (·.payload) = v.committedService.head? := by
  simp only [queue, Option.map_map, Function.comp_def, packet, Option.map_id_fun', id_eq]

theorem service_size (q : image.SwitchQueueState) (v : View) :
    (queue q v).busy.map (fun x => (x.payload, x.bytes)) =
      v.committedService.head?.map (fun id => (id, sizeOfCopy v.privateState.serving.head?.join)) := by
  simp only [queue, Option.map_map, Function.comp_def, packet]

theorem Reads.matches (read : Reads st via n q v) (one : v.privateState.rest.queues = [q])
    (cursor : st.cursor = v.privateState.cursor) : Matches st via n v := by
  refine ⟨?_, ⟨q, one, read.traffic, read.controllers, read.cells⟩, ?_, ?_, ?_, ?_, cursor⟩
  · rw [read.traffic, read.port, sizes, lengthsOf, same_packets]
  · rw [read.port, service_size]
  all_goals rw [read.port]; rfl

theorem traffic_egress {net : image.SimulationImage} (same : u.egress_link = q.egress_link) :
    traffic via net u = traffic via net q := by
  funext c
  simp only [traffic, incoming, same]

theorem Applied.kept (apply' : Applied v w a b) (no : b.place = none)
    (same : u.egress_link = q.egress_link) : waiting via u w = waiting via q v := by
  rw [waiting, waiting, apply'.net, traffic_egress same]
  simp only [copies, apply'.ids, apply'.line, Landing.queue, Landing.waiting, no]

theorem Applied.joined {i : Nat} (apply' : Applied v w a b) (kept : b.place = some i)
    (same : u.egress_link = q.egress_link) (within : i ≤ v.serviceQueue.length)
    (length : v.privateState.waiting.length = v.serviceQueue.length) :
    waiting via u w = (waiting via q v).insertIdx i
      (traffic via v.privateState.rest.net q (a.payload.val, b.seen)) := by
  rw [waiting, waiting, apply'.net, traffic_egress same]
  simp only [copies, apply'.ids, apply'.line, Landing.queue, Landing.waiting, kept]
  have splice : ∀ (xs : List Nat) (ys : List Seen) (j : Nat), j ≤ xs.length → ys.length = xs.length →
      (xs.insertIdx j a.payload.val).zip (ys.insertIdx j b.seen) =
        (xs.zip ys).insertIdx j (a.payload.val, b.seen) := by
    intro xs ys j
    induction j generalizing xs ys with
    | zero => intros; rfl
    | succ j ih =>
      cases xs <;> cases ys <;> simp only [List.length_nil, List.length_cons] <;> intros
      all_goals first | omega | rw [List.insertIdx_succ_cons, List.insertIdx_succ_cons,
        List.zip_cons_cons, List.zip_cons_cons, List.insertIdx_succ_cons, ih _ _ (by omega) (by omega)]
  rw [splice _ _ _ within length, List.map_insertIdx]

end DispatchProof.OnSpec.Adaptive.Pause
