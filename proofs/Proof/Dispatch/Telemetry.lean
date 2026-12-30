import Proof.Dispatch.HostState
import Proof.Dispatch.CompletionArm

/-! # The HPCC records of a queue

`SwitchState.lean` shows a record in the row of the LP where its packet is
queued. While the packet is in flight the record already lies in the table of
the target LP, and no row shows it. `InRun.flying` says that each arriving
packet finds it there. This file has the laws of the records that a row shows. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-! ## The records of a queue -/

/-- The records after a packet left the queue. -/
def without {V : Type} (records : Nat → Option V) (packet : Seen) : Nat → Option V :=
  match packet with
  | none => records
  | some seen => fun p => if p = seen.2.id.val then none else records p

private theorem waiting_erase {V : Type} {queue : List Nat} {i : Nat} {before after : Nat → Option V}
    {packet : Option Nat × image.PacketDescriptor} (at' : queue[i]? = some packet.2.id.val)
    (unique : queue.Nodup) (others : ∀ p, p ≠ packet.2.id.val → after p = before p) :
    (fun p => if p ∈ queue.eraseIdx i then after p else none) =
      without (fun p => if p ∈ queue then before p else none) (some packet) := by
  funext p
  obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp at'
  have rest : queue.eraseIdx i = queue.erase packet.2.id.val := by
    rw [← here]; exact (List.Nodup.erase_getElem unique i fits).symm
  simp only [without, rest, unique.mem_erase_iff]
  by_cases same : p = packet.2.id.val
  · simp [same]
  · simp [same, others p same]

/-- The served packet takes its record along. The other records stay. -/
theorem shown_erase {queue : List Nat} {i : Nat} {before after : List hpcc.HpccPacketInt}
    {packet : Option Nat × image.PacketDescriptor} (at' : queue[i]? = some packet.2.id.val)
    (unique : queue.Nodup)
    (others : ∀ p, p ≠ packet.2.id.val → recordIn after p = recordIn before p) :
    shown (queue.eraseIdx i) after = without (shown queue before) (some packet) :=
  waiting_erase at' unique others

/-- The SACK reply is visible for exactly as long as its ACK waits. -/
theorem visible_erase {queue : List Nat} {i : Nat} {before after : ReplyTable}
    {packet : Option Nat × image.PacketDescriptor} (at' : queue[i]? = some packet.2.id.val)
    (unique : queue.Nodup)
    (others : ∀ p, p ≠ packet.2.id.val → replyIn after p = replyIn before p) :
    visible (queue.eraseIdx i) after = without (visible queue before) (some packet) :=
  waiting_erase at' unique others

/-- A record of a packet that is not queued is not shown. -/
theorem shown_congr {queue : List Nat} {before after : List hpcc.HpccPacketInt}
    (same : ∀ p ∈ queue, recordIn after p = recordIn before p) :
    shown queue after = shown queue before := by
  funext p
  simp only [shown]
  split
  · rename_i mem; exact same p mem
  · rfl

/-- The flow control of a host does not depend on its records. -/
theorem unrecorded_link (port : Option image.HostPfcState) :
    unrecorded port = port.map fun link => { link with extra := match link.extra with
      | some (.Hpcc hpcc) => some (.Hpcc { hpcc with live_int := alloc.vec.Vec.new _ })
      | some (.CreditHpcc credit hpcc) =>
        some (.CreditHpcc credit { hpcc with live_int := alloc.vec.Vec.new _ })
      | extra => extra } := by
  rcases port with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> rfl

end DispatchProof.HostArm
