import Proof.Pfc.ReceptionModel

/-! Inputs reconstructed at three exclusive Scalar cuts. The generated
receiver sees real descriptors, the eight controller sets and the fields
of its owning egress. CI compares this projection to the Rust snapshots
before applying the witness theorems. -/

namespace PfcControl.Reception.Witness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics

structure WaitingAt where
  payload : Nat
  kind : String
  flow : Nat
  bytes : Nat
  data : Nat
  feedback : Nat
  deriving DecidableEq, Repr

structure ParkedAt where
  position : Nat
  count : Nat
  stages : Nat
  flow : Nat
  priority : Nat
  data : Nat
  token : Nat
  anchor : Nat
  interval : Nat
  blocked : Bool
  armed : Bool
  window : Bool
  «variable» : Bool
  next : Nat
  una : Nat
  sent : Nat
  total : Nat
  controllerArmed : Bool
  increaseArmed : Bool
  decreasePending : Bool
  deriving DecidableEq, Repr

structure Capture where
  host : Bool
  node : Nat
  slot : Nat
  link : Nat
  stop : Nat
  now : Nat
  phase : Nat
  controller : Nat
  seq : Nat
  payload : Nat
  frameFlow : Nat
  frameBytes : Nat
  priority : Nat
  pause : Bool
  fifo : Bool
  cursor : Nat
  busy : Option Nat
  ready : Bool
  holders : List (List Nat)
  waiting : List WaitingAt
  parked : List ParkedAt
  deriving DecidableEq, Repr

def class3 {A : Type} (other held : A) : Sets A :=
  Aeneas.Std.Array.from [other, other, other, held, other, other, other, other] rfl

/-- These cuts use priority three. The other sets are empty, including
the set for class zero of the competing FIFO data flow. -/
structure Input where
  owner : NodeDescriptor
  key : EventKey
  link : LinkId
  payload : PayloadId
  pause : Bool
  stop : U64
  cursor : U64
  busy : Option PayloadId
  held : OrderedSet
  waiting : List (FlowDescriptor × PacketDescriptor)
  allocated : waiting.length ≤ Usize.max
  fifo : Bool

namespace Input

variable (i : Input)

def slot : Usize := UScalar.cast .Usize i.owner.state_slot
def event : Event := ⟨i.key, i.owner.id, .RemoteArrival, i.payload⟩
def header : PfcHeader := ⟨i.link, 3#u8, i.pause⟩
def control : PacketDescriptor := ⟨i.payload, 0#u64, 64#u64, false, .Pfc i.header⟩
def packets := Model.packets (i.control :: i.waiting.map Prod.snd)
def ring : Slice PayloadId :=
  Slice.from (i.waiting.map fun (_, d) => d.id) (by simpa using i.allocated)
def sets : Sets OrderedSet := class3 BoundedSet.empty i.held
def mask : Pfc.PauseMask := ({} : Pfc.PauseMask).insert 3 (i.held.values.map (·.val))
def port : Port := ⟨i.mask, i.waiting.map Switch.waiter, i.busy.map (·.val), false, i.cursor.val⟩
def frame : Frame := ⟨i.owner.id.val, i.key.time_ns.val, i.key.origin_node.val,
  i.key.origin_seq.val, i.payload.val, ⟨i.link.val, 3, i.pause⟩⟩

def capture (parked : List ParkedAt) : Capture :=
  let host := match i.owner.kind with | .Host => true | .Switch => false
  let waiting := i.waiting.map fun (f, d) =>
    let kind := match d.kind with | .Data => "data" | _ => "other"
    WaitingAt.mk d.id.val kind d.flow.val d.size_bytes.val f.priority.val f.feedback_priority.val
  ⟨host, i.owner.id.val, i.slot.val, i.header.controlled_link.val, i.stop.val,
    i.event.key.time_ns.val, i.event.key.phase.val, i.event.key.origin_node.val,
    i.event.key.origin_seq.val, i.event.payload.val, i.control.flow.val, i.control.size_bytes.val,
    i.header.priority.val, i.header.pause, i.fifo, i.cursor.val, i.busy.map (·.val), i.port.ready,
    i.sets.val.map (fun s => s.values.map (·.val)), waiting, parked⟩

theorem resident (id : PayloadId) (same : id.val = i.frame.payload) :
    (i.packets id).isSome := by
  have eq : id = i.payload := UScalar.eq_of_val_eq same
  simp [packets, Model.packets, eq, control]

theorem wire (phase : i.key.phase = 0#u16) : Control i.event i.header i.frame := by
  refine ⟨?_, rfl, rfl, rfl, by change 3 < 8; decide⟩
  simp only [EventProof.wire, EventProof.key, event, phase]
  rfl

theorem state : State OrderedSet.ids i.sets i.busy false i.cursor i.port := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro j h
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [port, sets, class3, mask, Std.HashMap.getD_insert, OrderedSet.ids, BoundedSet.empty]

theorem room (small : i.held.values.length < Usize.max) :
    (i.port.mask.getD i.frame.header.priority []).length < Usize.max := by
  simpa [port, mask, frame] using small

end Input

end PfcControl.Reception.Witness
