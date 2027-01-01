import Proof.Adaptive.LoadSpec

/-! # One packet at a switch before the queue acts -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open StoreProof (StoreInv storeMap payloadOf)
open RailSpec (Node)

/-- Data, retries and a shortened data packet continue towards the receiver.
Replies have their own choice on the way back. -/
def forward : image.PacketKind → Bool
  | .Data | .TcpData _ | .RoceData _ | .RoceTrimmed _ | .SwiftData _ | .HpccData _
  | .FalconData _ => true
  | _ => false

/-- A switch has one global number even when a worker holds only its own row. -/
structure Arrival where
  x : State
  node : image.NodeDescriptor
  id : event.PayloadId
  plan : spray.SprayImage
  runtime : scalar.SprayRuntime
  slot : Usize
  st : adaptive.AdaptiveState
  ends : Ends

def Arrival.sw (a : Arrival) (ports : Node → QueueSpec.Port) :=
  asSwitch a.node.state_slot ports a.st

def Arrival.hops (a : Arrival) := candidates a.plan.fabric a.node.state_slot a.ends.last

/-- The image, process ownership and packet store locate this packet's row,
including for feedback. The memory is read from the live runtime. -/
structure Located (a : Arrival) : Prop where
  plan : a.x.image.spray = some a.plan
  policy : a.plan.config.mode = .Adaptive
  switch : a.node.kind = .Switch
  owner : (a.x.local_node = none ∧ a.slot = UScalar.cast .Usize a.node.state_slot) ∨
    (a.x.local_node = some a.node ∧ a.slot = 0#usize)
  runtime : a.x.spray = some a.runtime
  record : a.runtime.switches.val[a.slot.val]? = some a.st
  packets : StoreInv payloadOf a.x.packets
  packet : ∃ r flow, storeMap payloadOf a.x.packets a.id.val = some r ∧
    a.plan.flows.val[(UScalar.cast .Usize r.descriptor.flow).val]? = some flow ∧
    (a.ends.src, a.ends.dst) =
      (if forward r.descriptor.kind then
        (UScalar.cast .Usize flow.src_slot, UScalar.cast .Usize flow.dst_slot)
       else (UScalar.cast .Usize flow.dst_slot, UScalar.cast .Usize flow.src_slot))
  attached : a.ends.attached a.plan.fabric

def entryId (e : scalar.SprayPacketEntry) : U64 := e.payload

def Ranks (a : Arrival) (rank : U32) : Prop :=
  StoreInv entryId a.runtime.packets ∧
  storeMap entryId a.runtime.packets a.id.val = some { payload := a.id, value := rank }

/-- All candidate links of this process have a queue with its own counters.
A direct hop needs none of these premises. -/
structure Comparing (a : Arrival) (ep : EndsOf) (ports : Node → QueueSpec.Port)
    (rank : U32) (hop : Nat) : Prop extends Located a where
  /-- Only routed traffic participates in a comparison. -/
  routed : ∀ d, a.x.packet a.id = ok (.Ok d) → d.kind.is_control_frame = ok false
  wiring : Wiring a.plan.fabric ep
  many : 1 < a.hops.length
  valid : (a.sw ports).valid (model a.plan.fabric)
  room : a.st.decisions.val + 1 < SeededSpec.word
  pending : Pending a.plan.fabric a.ends a.node.state_slot rank hop
  ranks : Ranks a rank
  queues : ∀ (p : U32), p.val ∈ a.hops → ∀ l,
    ep l = (.switch a.node.state_slot.val, .switch p.val) →
    AtPort a.x a.slot l (ports (.switch p.val))

/-- Equality on the entire state, with two writes. The store's abstract map
keeps the entry of every other payload, even across a change of storage. -/
def Changed (a : Arrival) (y : State) (st : adaptive.AdaptiveState) (rank : U32) : Prop :=
  ∃ packets, StoreInv entryId packets ∧
    storeMap entryId packets = (storeMap entryId a.runtime.packets).put a.id.val
      { payload := a.id, value := rank } ∧
    y = { a.x with spray := some { a.runtime with
      packets, switches := a.runtime.switches.set a.slot st } }

def Chosen (a : Arrival) (ep : EndsOf) (ports : Node → QueueSpec.Port)
    (rank : U32) (hop : Nat) (y : State) : Prop :=
  ∃ (p : U32) (st : adaptive.AdaptiveState) (r : U32),
    (a.sw ports).select a.x.image.seed.val a.hops =
      some (p.val, asSwitch a.node.state_slot ports st) ∧
    st.memory = some p ∧ st.decisions.val = a.st.decisions.val + 1 ∧
    Refined a.plan.fabric ep a.ends a.node.state_slot rank p r hop ∧ Changed a y st r

def ChoiceClaim : Prop :=
  ∀ {a ep ports rank hop}, Comparing a ep ports rank hop →
    ∃ y, scalar.adaptive.TransitionState.choose_uplink a.x a.node a.id = ok (.Ok (), y) ∧
      scalar.adaptive.TransitionState.adaptive_choice a.x a.node a.id = ok (.Ok (), y) ∧
      Chosen a ep ports rank hop y

/-- A host hop or one next switch. No spare decision number is needed. -/
def DirectClaim : Prop :=
  ∀ {a : Arrival}, Located a → Shape a.plan.fabric →
    (a.node.state_slot = a.ends.last ∨ a.hops.length = 1) →
    scalar.adaptive.TransitionState.choose_uplink a.x a.node a.id = ok (.Ok (), a.x) ∧
    scalar.adaptive.TransitionState.adaptive_choice a.x a.node a.id = ok (.Ok (), a.x)

def Without (x : State) : Prop :=
  ∀ plan, x.image.spray = some plan → plan.config.mode ≠ .Adaptive

def WithoutClaim : Prop :=
  ∀ {x : State} (n : image.NodeDescriptor) (id : event.PayloadId), Without x →
    scalar.adaptive.TransitionState.adaptive_choice x n id = ok (.Ok (), x)

end AdaptiveProof
