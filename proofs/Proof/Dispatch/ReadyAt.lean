import Proof.Dispatch.SwitchReadyBase
import Proof.Dispatch.PortSplice

/-! # Embedding a switch service in the complete row

The local rows have the same cursor and departure count as the whole
node. Splicing the new port into the old node preserves every other
transmission. The counter proof uses multiplicities, so another LP
can still be transmitting the same packet. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

def localRow (r : Row Kept) (j : Nat) (p : PortRow) : Row Kept :=
  .one p.queue p.busy p.sent p.wake r.departed r.cursor (atPort r j)

def fieldsOf (r : Row Kept) : PortRow := ⟨r.queue, r.busy, r.sent, r.wake⟩

structure Installed (bits : SentBits) (x y : Rust) (slot j : Nat) (R N : Row Kept) (p : PortRow)
    (L K : Row Kept) : Prop extends Moved bits x y slot R N where
  found : R.ports[j]? = some p
  input : L = localRow R j p
  ports : N.ports = R.ports.set j (fieldsOf K)
  rest : N.rest = putPort R j K.rest
  output : atPort N j = K.rest
  cursor : N.cursor = K.cursor
  departed : N.departed = K.departed

abbrev ReadyAt (bits : SentBits) (HPCC SPRAY TRIM : Bool) (policy : Policy) (x y : Rust)
    (node : image.NodeDescriptor) (a : Raw) (blank out : alloc.vec.Vec event.Event)
    (slot j : Nat) (R N : Row Kept) (p : PortRow) (L K : Row Kept) :=
  TookOn ⟨BitVec.ofNat _ j⟩ (Installed bits x y slot j R N p L K) bits HPCC SPRAY TRIM
    policy x y node a blank out slot L K

variable {bits : SentBits} {HPCC SPRAY TRIM : Bool} {policy : Policy} {x y : Rust}
  {node : image.NodeDescriptor} {a : Raw} {blank out : alloc.vec.Vec event.Event}
  {slot j : Nat} {R N L K : Row Kept} {p : PortRow}

theorem TookOn.relocate {tag : U64} {P Q : Prop}
    (T : TookOn tag P bits HPCC SPRAY TRIM policy x y node a blank out slot L K) (place : Q) :
    TookOn tag Q bits HPCC SPRAY TRIM policy x y node a blank out slot L K := by
  cases T with
  | idle _ free nothing after packets none records silent =>
    exact .idle place free nothing after packets none records silent
  | serve _ free picks at' fits after stored named store frame novel table lengths source choice path arrives departs
      started prior send records handed sacked settled wrote =>
    exact .serve place free picks at' fits after stored named store frame novel table lengths source choice path arrives
      departs started prior send records handed sacked settled wrote

theorem fields_one (one : R.layout = none) : R.ports = [fieldsOf R] := by
  obtain ⟨w, shape⟩ := R.singleton one
  obtain ⟨q, b, s, r, _⟩ := R.single shape
  rw [shape, fieldsOf, q, b, s, r]

theorem Took.one (T : Took bits HPCC SPRAY TRIM policy x y node a blank out slot R N)
    (one : R.layout = none) :
    ReadyAt bits HPCC SPRAY TRIM policy x y node a blank out slot 0 R N (fieldsOf R) R N := by
  have next : N.layout = none := by
    cases T with
    | idle _ _ _ after => rw [after]; rfl
    | serve _ _ _ _ _ after => rw [after]; rfl
  have placed : Installed bits x y slot 0 R N (fieldsOf R) R N := by
    refine ⟨T.moved, by rw [fields_one one]; rfl, ?_, by rw [fields_one one, fields_one next]; rfl,
      by rw [putPort_one one], by rw [atPort_one next], rfl, rfl⟩
    rw [localRow, atPort_one one]
    exact (R.single (fields_one one)).2.2.2.2.2.2
  exact T.relocate placed

theorem Installed.waits (M : Installed bits x y slot j R N p L K) : L.queue ⊆ R.queue := by
  rw [M.input]
  exact fun _ mem => port_mem M.found mem

theorem Installed.count (M : Installed bits x y slot j R N p L K) (free : L.busy = none) (id : Nat) :
    N.committed.count id = R.committed.count id + if K.busy = some id then 1 else 0 := by
  rw [M.input] at free
  change p.busy = none at free
  obtain ⟨l, r, _, split, write⟩ := PortRow.focus M.found
  rw [Row.committed_eq, Row.committed_eq, M.ports, write, split]
  simp only [PortRow.committed, fieldsOf, List.filterMap_append, List.filterMap_cons, free]
  cases K.busy with
  | none => simp
  | some b => by_cases eq : b = id <;> simp [eq] ; omega

theorem Installed.shorter (M : Installed bits x y slot j R N p L K) (short : ∀ id ∈ K.queue, id ∈ L.queue) :
    N.queue ⊆ R.queue := by
  rw [M.input] at short
  obtain ⟨l, r, _, split, write⟩ := PortRow.focus M.found
  rw [Row.queue, Row.queue, M.ports, write, split]
  simp only [PortRow.waiting_eq, List.flatMap_append, List.flatMap_cons, fieldsOf]
  intro id mem
  simp only [List.mem_append] at mem ⊢
  exact mem.imp_right fun h => h.imp_left (short id)

theorem ReadyAt.real (T : ReadyAt bits HPCC SPRAY TRIM policy x y node a blank out slot j R N p L K)
    (real : Real (hostStorage bits) x)
    (apart : ∀ p, Added policy x y node a L p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage bits).rows x k → p ∉ r.wire) : Real (hostStorage bits) y :=
  T.preserves real T.moved.toMoved T.moved.waits (T.moved.shorter T.shorter) (T.moved.count T.free) apart

/-- The next LP is clear for the packet carried by this link. -/
def AheadAt (bits : SentBits) (sprayed : Bool) (x : Rust) (node : image.NodeDescriptor) : Prop :=
  ∀ {r : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {way : Option spray.DecodedPath} {link : image.LinkDescriptor} {t : event.NodeId} {k : Kept},
    ((hostStorage bits).rows x .switch)[node.state_slot.val]? = some r → r.queue[i]? = some payload.val →
    packets x payload.val = some e → e.descriptor.id = payload → HostArm.decodes sprayed x e.descriptor = ok way →
    k.net = x.image → wayOut way k e.descriptor = some (link, t) → link.source = node.id →
    ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent bits x (descriptor n) payload.val

theorem AheadAt.one (clear : AheadAt bits SPRAY x node) : Ahead bits SPRAY x node := by
  intro r i payload e way l t old pos stored named decode path source
  exact clear (k := r.rest) old pos stored named decode (by obtain ⟨_, rfl⟩ := row_of old; rfl) path source

end DispatchProof.SwitchReady
