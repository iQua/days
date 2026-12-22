import Proof.Pfc.ReceptionSwitch
import Proof.Pfc.PortStatePositions

/-! Concrete operations for cut witnesses. The journal and packet table
are the storage projection itself. One switch slot owns a checked optional
egress. Its keys are bounded slices and its controller sets store words in
ascending order. -/

namespace PfcControl.Reception.Model

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open Switch.Storage (bounded bounded_rings)

def sink (B : Type) : pfc.reception.Sink (Projection B) where
  mode t := ok (if t.full then .Full else .Summary)
  push t row := ok (t.append [row])
  extend t rows := ok (t.append rows.val)
  terminal t id := ok
    ((if (t.packets id).isSome then .Ok () else .Err (.UnknownPacket id)), t.consume id)

theorem sink_ops (B : Type) : SinkOps (sink B) id :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨_, rfl, rfl⟩, fun _ _ _ => ⟨_, rfl, rfl⟩,
    fun _ _ => ⟨_, rfl, rfl⟩⟩

abbrev PortData := Egress OrderedSet (Slice U64)
abbrev Store := Bank OrderedSet (Slice U64)

def packets (ds : List PacketDescriptor) : Packets :=
  fun i => (ds.find? (·.id == i)).map (fun d => ⟨d, none, 0#u64, false⟩)

def flows (ds : List FlowDescriptor) (i : FlowId) : Option FlowDescriptor :=
  ds.find? (·.id == i)

private def borrow {A : Type} (slot s q : Usize) (t : Store) (get : PortData → A) : Result A :=
  if slot = s ∧ q = 0#usize then
    match t.owner with
    | some e => ok (get e)
    | none => fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

private def emptyRings : Sets (Slice U64) :=
  Aeneas.Std.Array.from (List.replicate 8 (Slice.new U64)) (by simp)

def ops (slot : Usize) (table : List FlowDescriptor) :
    pfc.reception.SwitchStore Store OrderedSet (Slice U64) where
  SinkInst := sink _
  ControllersInst := OrderedSet.ops
  orderLaneInst := bounded
  count t s := if slot = s then ok (if t.owner.isSome then 1#usize else 0#usize)
    else fail .arrayOutOfBounds
  link t s q := borrow slot s q t (·.link)
  read t s q := borrow slot s q t (·.port)
  write t s q := borrow slot s q t fun e =>
    (e.fields, fun w => { t with owner := some (e.store w) })
  packet t i := ok (match t.packets i with
    | none => .Err (.UnknownPacket i)
    | some x => .Ok x.descriptor)
  flow _ i := ok (match flows table i with
    | none => .Err (.UnknownFlow i)
    | some x => .Ok x)
  order t s q := borrow slot s q t (·.keys)
  empty_keys _ := ok emptyRings
  install t s q o := borrow slot s q t fun e => { t with owner := some { e with keys := some o } }
  note t _ _ _ _ := ok t

theorem switch_ops (slot : Usize) (table : List FlowDescriptor) :
    SwitchOps (ops slot table) id slot (flows table) Slice.val := by
  refine ⟨sink_ops _, bounded_rings, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_,
    fun _ _ _ => ⟨_, rfl, rfl⟩⟩
  · intro t
    simp [ops]
  · intro t e owner
    change t.owner = some e at owner
    simp [ops, borrow, owner]
  · intro t e owner
    change t.owner = some e at owner
    simp [ops, borrow, owner]
  · intro t e owner
    change t.owner = some e at owner
    exact ⟨fun w => { t with owner := some (e.store w) }, by simp [ops, borrow, owner],
      fun _ _ => rfl⟩
  · intro t e owner
    change t.owner = some e at owner
    simp [ops, borrow, owner]
  · intro t
    refine ⟨emptyRings, rfl, fun p h => ⟨Slice.new U64, ?_, rfl⟩⟩
    simp only [emptyRings, Array.from_val, List.getElem?_replicate, h, ↓reduceIte]
  · intro t e o owner
    change t.owner = some e at owner
    exact ⟨{ t with owner := some { e with keys := some o } }, by simp [ops, borrow, owner], rfl⟩

/-- Immutable host descriptor reads use the same projected packet table
as the terminal operation. -/
def reader {T A B : Type} (get : T → A → B) : core.ops.function.Fn T A B :=
  ⟨⟨⟨fun t i => ok (get t i)⟩, fun t i => ok (get t i, t)⟩, fun t i => ok (get t i)⟩

def read : PacketRead Packets :=
  reader fun xs i => match xs i with
    | none => .Err (.UnknownPacket i)
    | some x => .Ok x.descriptor

def flow : FlowRead (List FlowDescriptor) :=
  reader fun xs i => match flows xs i with
    | none => .Err (.UnknownFlow i)
    | some x => .Ok x

/-- The class of a resident packet, from both tables. -/
def look : Switch.ClassRead (Packets × List FlowDescriptor) :=
  let label (t : Packets × List FlowDescriptor) (i : PayloadId) :
      Result (core.result.Result Usize ExecutionError) := do
    match ← read.call t.1 i with
    | .Err e => ok (.Err e)
    | .Ok d =>
      match ← flow.call t.2 d.flow with
      | .Err e => ok (.Err e)
      | .Ok f =>
        let p ← f.packet_priority d.kind
        ok (.Ok (core.convert.num.FromUsizeU8.from p))
  ⟨⟨⟨label⟩, fun t i => do let r ← label t i; ok (r, t)⟩, label⟩

def priority : Host.Priority (List FlowDescriptor) :=
  reader fun xs i => match flows xs i with
    | none => .Err (.UnknownFlow i)
    | some x => .Ok x.priority

theorem closures (xs : Packets) (fs : List FlowDescriptor) :
    Closures look (xs, fs) priority fs read xs flow fs where
  classes packet found := by
    change (do match ← read.call xs _ with | .Err e => _ | .Ok d => _) = _
    simp only [packet, found, bind_ok]
  priority {id f} found := by
    simp only [flow, reader, priority] at found ⊢
    cases h : flows fs id <;> simp_all

end PfcControl.Reception.Model
