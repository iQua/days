import Proof.Dispatch.Clock
import Proof.Sp.Spec

/-! # The service order of a switch queue

Strict priority and WFQ keep their queue in service order, and find the place of a new
packet by bisection. FIFO, DRR and WRR put it at the tail. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime
open Model Completion

/-- The strict priority of a packet. -/
def levelOf (table : alloc.vec.Vec U64) (d : image.PacketDescriptor) : Nat :=
  SpSpec.priority (table.val.map UScalar.val) d.flow.val

/-- How many packets wait in the high FIFO of a port. The port serves them first. -/
def headers (kept : Kept) : Nat :=
  match kept.queues with
  | [q] => (high q.pfc).length
  | _ => 0

/-- The packets behind the high FIFO. The discipline of the port orders these. -/
def behind (kept : Kept) (waiting : List Seen) : List Seen := waiting.drop (headers kept)

theorem behind_all {kept : Kept} (none' : headers kept = 0) (waiting : List Seen) : behind kept waiting = waiting := by
  rw [behind, none', List.drop_zero]

theorem behind_same {kept kept' : Kept} (same : headers kept' = headers kept) (waiting : List Seen) :
    behind kept' waiting = behind kept waiting := by rw [behind, behind, same]

/-- **The queue `waiting` is in the order in which its discipline serves it.** -/
def InOrder (kept : Kept) (waiting : List Seen) : Prop :=
  ∀ q, kept.queues = [q] → match q.scheduler with
    | .StaticPriority table => SpSpec.Ordered (levelOf table) (descriptors waiting)
    | .WeightedFairQueue wfq => WfqSpec.Ordered (WfqProof.tags Library.tag wfq.packet_finish_times)
        ((descriptors waiting).map fun d => d.id.val)
    | _ => True

end DispatchProof.SwitchArm
