import Proof.Dispatch.AdmissionPort

/-! # Reconstructing the new switch row on admission -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open scoped HostArm

variable {bits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)}
    {orders : Option scalar.PfcClassOrders} {net : image.SimulationImage} {slot i : Nat}
    {s u : image.SwitchState} {q q' : image.SwitchQueueState}
    {a : Raw} {l : Landing Kept} {x : Rust} {v : alloc.vec.Vec U64} {b : U64}

theorem _root_.DispatchProof.SwitchReady.port_tag (j : Usize) : UScalar.cast .U64 j = (⟨BitVec.ofNat _ j.val⟩ : U64) := by
  apply UScalar.eq_of_val_eq
  rw [slot_back]
  exact (Nat.mod_eq_of_lt (by have h := (UScalar.cast .U64 j : U64).bv.isLt; rw [← UScalar.val, slot_back] at h; exact h)).symm

theorem side_same (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (records : recordsOf q'.pfc = recordsOf q.pfc) (options : optionsOf q'.pfc = optionsOf q.pfc) :
    recordsOf (u.queues.val.head?.bind (·.pfc)) = recordsOf (s.queues.val.head?.bind (·.pfc)) ∧
      replies u = replies s := by
  simp only [replies, List.head?_eq_getElem?, update]
  cases i with
  | zero =>
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found]
    exact ⟨records, options⟩
  | succ i => rw [List.getElem?_set_ne (Nat.succ_ne_zero _)]; exact ⟨rfl, rfl⟩

theorem landing_ports (update : u.queues.val = s.queues.val.set i q')
    (busy : q'.in_service = q.in_service) (wakes : q'.tx_ready_pending = l.wake)
    (contents : (waitingPackets q').map (·.val) = l.queue a ((waitingPackets q).map (·.val))) :
    (row bits bytes' orders net slot u).ports =
      (row bits bytes orders net slot s).ports.set i (l.enqueue a (portRow bits slot q)) := by
  simp only [row, update, List.map_set]
  apply congrArg
  simp only [portRow, Landing.enqueue, busy, wakes, contents]

theorem local_counters (found : s.queues.val[i]? = some q)
    (read : x.switch_queue_bytes.val[slot]? = some v) (at' : v.val[i]? = some b) :
    let k := localPort bits x slot i s
    k.net = x.image ∧ k.arrived = s.arrived_packets ∧ k.dropped = s.dropped_packets ∧
      ∃ w, counter s i (some v) = some w ∧ k.bytes = some w ∧ w.val[0]? = some b := by
  simp only [localPort, atPort_eq found, read]
  obtain ⟨w, eq, first⟩ := counter_at s found at'
  exact ⟨trivial, trivial, trivial, w, eq, eq, first⟩

/-- Updating a table entry is local even when it creates a fresh order. -/
theorem order_put {orders' : Option scalar.PfcClassOrders} {o : Option Order}
    (found : s.queues.val[i]? = some q) (set : orderAt orders' slot i = o) :
    atPort (row bits bytes orders' net slot s) i =
      { atPort (row bits bytes orders net slot s) i with order := o } := by
  rw [atPort_eq found, atPort_eq found, set]

theorem joined_port {j : Nat} {records : SideRecords}
    (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (phys : u.physical_switch = s.physical_switch) (drops : u.dropped_packets = s.dropped_packets)
    (byte : counter u i bytes'.val[slot]? = some v)
    (stored : recordsOf q'.pfc = recordsOf q.pfc) (opts : replies u = replies s)
    (within : j ≤ ((waitingPackets q).map (·.val)).length)
    (contents : (waitingPackets q').map (·.val) = ((waitingPackets q).map (·.val)).insertIdx j a.payload.val)
    (carried : recordIn (recordsOf q.pfc) a.payload.val = records.1 ∧ replyIn (replies s) a.payload.val = records.2) :
    let k := atPort (row bits bytes orders net slot s) i
    atPort (row bits bytes' orders net slot u) i =
      { k with queues := [erase q'], arrived := u.arrived_packets, bytes := some v
               records := brought k.records a.payload.val records.1
               options := brought k.options a.payload.val records.2 } := by
  rw [atPort_eq found, atPort_eq (next_port found update)]
  simp only [phys, drops, byte, contents, stored, opts, ← carried.1, ← carried.2]
  congr 1
  · exact table_joins (table := recordIn (recordsOf q.pfc)) within
  · exact table_joins (table := replyIn (replies s)) within

theorem dropped_port (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (phys : u.physical_switch = s.physical_switch) (same : bytes'.val[slot]? = bytes.val[slot]?)
    (control : recordsOf q'.pfc = recordsOf q.pfc) (opts : replies u = replies s) (contents : waitingPackets q' = waitingPackets q) :
    let k := atPort (row bits bytes orders net slot s) i
    atPort (row bits bytes' orders net slot u) i =
      { k with queues := [erase q'], arrived := u.arrived_packets, dropped := u.dropped_packets } := by
  rw [atPort_eq found, atPort_eq (next_port found update)]
  have size : u.queues.val.length = s.queues.val.length := by simp [update]
  simp only [phys, counter, size, same, contents, control, opts]

end DispatchProof.SwitchArrive
