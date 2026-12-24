import Proof.Pfc.ReceptionChildren
import Proof.Pfc.OrderView

/-! Storage at a switch owner. Validation admits zero or one egress per
switch LP. Link matching, the PFC check, controller and FIFO operations
are left to the extracted caller. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open LeanGuard.Days.Semantics

structure Egress (S K : Type) where
  link : Option LinkId
  port : pfc.reception.PortRead S
  keys : Option (PfcClassOrder K)

variable {T S K : Type}

def Egress.fields (e : Egress S K) : pfc.reception.PortWrite S :=
  ⟨e.port.sets, e.port.ready, e.port.cursor⟩

def Egress.store (e : Egress S K) (w : pfc.reception.PortWrite S) : Egress S K :=
  { e with port := { e.port with sets := w.sets, ready := w.ready, cursor := w.cursor } }

abbrev Bank (S K : Type) := Projection (Option (Egress S K))

/-- Only the collection, descriptor, observation and field operations.
A borrow of the fields cannot create or remove the control structure.
Its two queue slices and any order map entry survive the write. -/
structure SwitchOps (ops : pfc.reception.SwitchStore T S K) (view : T → Bank S K)
    (slot : Usize) (flows : FlowId → Option FlowDescriptor) (contents : K → List U64) : Prop where
  sink : SinkOps ops.SinkInst view
  rings : Switch.Storage.Rings ops.orderLaneInst contents
  count : ∀ t, ops.count t slot = ok (if (view t).owner.isSome then 1#usize else 0#usize)
  link : ∀ t e, (view t).owner = some e → ops.link t slot 0#usize = ok e.link
  read : ∀ t e, (view t).owner = some e → ops.read t slot 0#usize = ok e.port
  write : ∀ t e, (view t).owner = some e → ∃ back, ops.write t slot 0#usize = ok (e.fields, back) ∧
    ∀ w, w.sets.isSome = e.port.sets.isSome →
      view (back w) = { view t with owner := some (e.store w) }
  packet : ∀ t id, ops.packet t id = ok (match (view t).packets id with
    | none => .Err (.UnknownPacket id)
    | some x => .Ok x.descriptor)
  flow : ∀ t id, ops.flow t id = ok (match flows id with
    | none => .Err (.UnknownFlow id)
    | some x => .Ok x)
  order : ∀ t e, (view t).owner = some e → ops.order t slot 0#usize = ok e.keys
  empty : ∀ t, ∃ ks, ops.empty_keys t = ok ks ∧
    ∀ p : Nat, p < 8 → ∃ k, ks.val[p]? = some k ∧ contents k = []
  install : ∀ t e o, (view t).owner = some e → ∃ u, ops.install t slot 0#usize o = ok u ∧
    view u = { view t with owner := some { e with keys := some o } }
  note : ∀ t node reads, ∃ u, ops.note t node slot 0#usize reads = ok u ∧ view u = view t

/-- The auxiliary order, when present, agrees with the physical queue.
A control event can spend origin numbers but never inserts data here. -/
def Indexed (contents : K → List U64) (order : Option (PfcClassOrder K))
    (xs : List Waiting) (cursor : U64) : Prop :=
  ∀ o ∈ order, ∃ es, Switch.Storage.Table contents o es cursor ∧ es.map Prod.snd = xs

variable {ops : pfc.reception.SwitchStore T S K} {view : T → Bank S K}
  {slot : Usize} {flows : FlowId → Option FlowDescriptor} {contents : K → List U64}
  {order : Option (PfcClassOrder K)} {xs : List Waiting} {cursor : U64}

theorem Indexed.advance (h : Indexed contents order xs cursor) (after : U64)
    (later : cursor.val ≤ after.val) : Indexed contents order xs after := by
  intro o present
  obtain ⟨es, table, same⟩ := h o present
  exact ⟨es, ⟨table.valid.advance after later, table.read⟩, same⟩

/-- Packets resident in either slice, in physical order. The length
bound follows from the nonzero element size of the payload deque. -/
structure Residents (flows : FlowId → Option FlowDescriptor) (before : Packets)
    (ring : Slice PayloadId × Slice PayloadId) (xs : List Waiting) : Prop where
  deque : xs.length < 2 ^ 63
  fits : xs.length ≤ Usize.max
  entries : ∃ packets : List (FlowDescriptor × PacketDescriptor),
    ring.1.val ++ ring.2.val = packets.map (fun (_, d) => d.id) ∧
    packets.map Switch.waiter = xs ∧
    (∀ x ∈ packets, x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8) ∧
    ∀ x ∈ packets, (∃ r, before x.2.id = some r ∧ r.descriptor = x.2) ∧
      flows x.2.flow = some x.1

abbrev switchClass (ops : pfc.reception.SwitchStore T S K) : Switch.ClassRead T :=
  pfc.reception.prepare.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError ops

variable {t : T} {ring : Slice PayloadId × Slice PayloadId}

theorem Residents.rows (lib : SwitchOps ops view slot flows contents)
    (queue : Residents flows (view t).packets ring xs) :
    Switch.Rows (switchClass ops) t ring.1 ring.2 xs := by
  obtain ⟨packets, ids, rfl, classes, descriptors⟩ := queue.entries
  apply Switch.Resident.rows (packets := packets)
  refine ⟨ids, by simpa using queue.fits, classes, ?_⟩
  intro x h
  obtain ⟨⟨r, found, descriptor⟩, flow⟩ := descriptors x h
  change pfc.reception.packet_class ops t x.2.id = _
  simp only [pfc.reception.packet_class, lib.packet, found, descriptor, lib.flow, flow,
    core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]

end PfcControl.Reception
