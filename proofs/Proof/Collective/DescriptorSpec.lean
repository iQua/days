/-!
# The shared fields of a flow descriptor

Lowering gives every flow of a scenario, collective stages included, one descriptor: its identity,
the image nodes of its two hosts, the priority its packets carry and the priority of its
receiver's feedback. This file defines those fields from the definitions below. The route and
the feedback route are the routing policy's (ShortestPath, SimAI ECMP or fat-tree ECMP), proved
in their own rows; the policies set them after the shared fields and change nothing else.

* **Priority.** IEEE 802.1Q-2022, clause 6.9.3 ("Priority Code Point encoding") and 9.6 ("VLAN
  Tag Control Information"): every frame carries a 3-bit priority, `0 … 7`; priority-based
  flow control pauses and resumes each priority on its own (IEEE 802.1Q-2022, clause 36,
  "Priority-based Flow Control (PFC)").
* **Feedback.** DCQCN (Y. Zhu et al., "Congestion Control for Large-Scale RDMA Deployments",
  SIGCOMM 2015, §3.1 "Algorithm", the NP algorithm, and §3.3 "Discussion"): the receiver
  (notification point) answers marked data with congestion notification packets (CNPs), which
  the NIC sends on a configured priority of its own (NVIDIA DOCA-Host, formerly MLNX_OFED,
  "DCQCN CC Parameters", notification point parameter `cnp_802p_prio`). A RoCEv2
  reliable-connection queue pair acknowledges data with ACK and NACK packets (InfiniBand Trade
  Association, *InfiniBand Architecture Specification*, volume 1, chapter 9 (transport), and
  its *Annex A17: RoCEv2*, 2014), which Days lets ride a priority of their own.
* **Days' semantics.** `docs/content/docs/components/flows.mdx` ("Lowering creates a
  `FlowDescriptor` with a stable `FlowId`, source and target `NodeId` values, priority, a
  directed data route, and a reverse feedback route"); `docs/content/docs/configuration/flows.mdx`,
  the `cnp_priority` row (an unreliable DCQCN flow's CNP class, default `priority`) and the
  `feedback_priority` row (a queue pair's ACK and NACK class, default `priority`).

## Differences from the standard

* A flow's identity is its position in the canonical flow order, `0, 1, 2, …`; the standards
  name no flow identities.
* A flow has one data priority. Every packet but receiver feedback rides it, TCP ACKs included.
  There is no DSCP and no per-packet priority mapping.
* Feedback rides one class per flow: a DCQCN flow's CNP class, a queue pair's ACK and NACK
  class, otherwise the data priority.
* A flow that does not cross the fabric (a compute stage, or a collective message between two
  GPUs of one server, which lowers to an NVLink notification) has no feedback packets; its
  feedback class is its data priority.
-/

namespace DescriptorSpec

/-- The feedback a flow's traffic names: none of its own (constant-rate or TCP traffic), a
DCQCN flow's CNPs on class `p`, or a queue pair's ACKs and NACKs on class `p`. -/
inductive Feedback
  | data
  | cnp (p : Nat)
  | ack (p : Nat)
  deriving DecidableEq, Repr

/-- One flow, as its descriptor sees it: its two hosts, its data priority, whether it crosses
the fabric, and the feedback its traffic names. -/
structure Flow where
  source : Nat
  target : Nat
  priority : Nat
  routed : Bool
  feedback : Feedback
  deriving DecidableEq, Repr

/-- A descriptor's shared fields. -/
structure Fields where
  id : Nat
  source : Nat
  target : Nat
  priority : Nat
  feedback : Nat
  deriving DecidableEq, Repr

/-- The class a flow's receiver feedback rides. -/
def feedbackClass (f : Flow) : Nat :=
  if f.routed then
    match f.feedback with
    | .cnp p => p
    | .ack p => p
    | .data => f.priority
  else f.priority

/-- The descriptor of flow `i`, given each host's image node. -/
def describe (node : Nat → Nat) (i : Nat) (f : Flow) : Fields :=
  ⟨i, node f.source, node f.target, f.priority, feedbackClass f⟩

/-- Every flow's descriptor, in canonical order: flow `i` gets identity `i`. -/
def descriptors (node : Nat → Nat) (flows : List Flow) : List Fields :=
  (List.range flows.length).zipWith (fun i f => describe node i f) flows

/-- The identities are dense: descriptor `i` has identity `i`. -/
theorem descriptors_dense (node : Nat → Nat) (flows : List Flow) (i : Nat)
    (h : i < flows.length) :
    ((descriptors node flows)[i]'(by simp [descriptors, h])).id = i := by
  simp [descriptors, describe]

theorem descriptors_length (node : Nat → Nat) (flows : List Flow) :
    (descriptors node flows).length = flows.length := by
  simp [descriptors]

end DescriptorSpec
