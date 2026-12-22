import Proof.Dispatch.HostState
import Proof.Dispatch.CompletionArm

/-! # The HPCC record of a packet in flight

`SwitchState.lean` shows a record in the row of the LP where its packet is
queued. While the packet is in flight the record already lies in the table of
the target LP, and no row shows it. `carried p n` names the record with which
packet `p` arrives at LP `n`. A packet visits an LP once, so one value is
enough for a run. It is `none` for a packet that carries no record: every
packet that is not an HPCC packet, and HPCC data on its way to its first
switch. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- The record that each packet brings to each LP: `carried packet lp`. -/
abbrev Carried := Nat → Nat → Option Hops

/-- The record of packet `p` in the table of LP `n`, queued there or not. -/
def held (x : Rust) (n : NodeDescriptor) (p : Nat) : Option Hops :=
  match n.kind with
  | .host => (states x.hosts)[n.stateSlot]?.bind fun s => recordIn (HostArm.recordsOf s.pfc) p
  | .switch => x.switch_states.val[n.stateSlot]?.bind fun s =>
      recordIn (SwitchArm.recordsOf (s.queues.val.head?.bind (·.pfc))) p

/-- **The records in flight.** For every pending arrival the target LP holds
    the record that the packet carries. An arm that receives a packet reads
    its record from here. It is a part of `reached`. -/
def Flying (image : SimulationImage (family (Role Kept))) (carried : Carried) (x : Rust)
    (s : MachineState (family (Role Kept))) : Prop :=
  ∀ e ∈ s.pending, Arrives e → ∀ n ∈ image.nodes, n.id = e.target →
    held x n e.payload = carried e.payload n.id

/-- **What an arm that sends a packet takes as a premise**: `carried` is the
    record that the call left at the target. `Continues` cannot give this,
    because it needs the finished body, and the body names the record. In a
    real run it holds by the choice of `carried`. -/
def Hands {A Y : Type} (d : Driver A Rust Y) (image : SimulationImage (family (Role Kept)))
    (marks : Mark) (arm : model.TransitionHandler) (carried : Carried) (reached : Reached Kept) : Prop :=
  ∀ {x y : Rust} {s : MachineState (family (Role Kept))} {n a old out}, reached x s →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending →
    d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    ∀ c ∈ out.val, c.kind = .RemoteArrival ∨ c.kind = .PacketArrival →
      ∀ m ∈ image.nodes, m.id = c.target.val → held y m c.payload.val = carried c.payload.val m.id

/-! ## The records of a queue -/

/-- The records after a packet left the queue. -/
def without (records : Nat → Option Hops) (packet : Seen) : Nat → Option Hops :=
  match packet with
  | none => records
  | some seen => fun p => if p = seen.2.id.val then none else records p

/-- The served packet takes its record along. The other records stay. -/
theorem shown_erase {queue : List Nat} {i : Nat} {before after : List hpcc.HpccPacketInt}
    {packet : Option Nat × image.PacketDescriptor} (at' : queue[i]? = some packet.2.id.val)
    (unique : queue.Nodup)
    (others : ∀ p, p ≠ packet.2.id.val → recordIn after p = recordIn before p) :
    shown (queue.eraseIdx i) after = without (shown queue before) (some packet) := by
  funext p
  obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp at'
  have rest : queue.eraseIdx i = queue.erase packet.2.id.val := by
    rw [← here]; exact (List.Nodup.erase_getElem unique i fits).symm
  simp only [shown, without, rest, unique.mem_erase_iff]
  by_cases same : p = packet.2.id.val
  · simp [same]
  · simp [same, others p same]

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
