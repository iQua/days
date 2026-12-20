import Proof.Wfq.Lookup
import Proof.Wfq.Observation

/-! Listing at either a cut or selection. The descriptor callback is a
read on a specified payload. No callback chooses a tag or a position. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace LeanGuard.Days.Semantics alloc.vec

abbrev Reader (R : Type) := core.ops.function.Fn R PayloadId Description

variable {A T R : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {t : T} {read : Reader R} {ctx : R} {descriptor : Nat → Packet} {classOf : Nat → Nat}

def Describes (get : Lookup T) (t : T) (descriptor : Nat → Packet) (classOf : Nat → Nat)
    (id : PayloadId) (p : PacketDescriptor) (c : U8) : Prop :=
  p.id = id ∧ packet p = descriptor id.val ∧ c.val = classOf id.val ∧ Bound get t id.val

def ShowsPacket (get : Lookup T) (t : T) (descriptor : Nat → Packet) (classOf : Nat → Nat)
    (read : Reader R) (ctx : R) (id : PayloadId) : Prop :=
  ∃ p c, read.call ctx id = ok (.Ok (p,c)) ∧ Describes get t descriptor classOf id p c

def rows (get : Lookup T) (t : T) (descriptor : Nat → Packet) (classOf : Nat → Nat)
    (ids : List PayloadId) :=
  WfqSpec.listing (tags get t) descriptor classOf (ids.map UScalar.val)

private theorem one (ex : Exact a) (map : Table table get) (node : NodeId)
    {id : PayloadId} {p : PacketDescriptor} {c : U8}
    (h : Describes get t descriptor classOf id p c) :
    ∃ r, wfq.listed a table t p c node = ok (.Ok r) ∧
      listed r = ⟨descriptor id.val, classOf id.val, (tags get t id.val).getD 0⟩ := by
  obtain ⟨r, run, eq⟩ := listed_refines ex map p c node (h.1.symm ▸ h.2.2.2)
  exact ⟨r, run, by rw [eq, h.1, h.2.1, h.2.2.1]⟩

private theorem append_loop (ex : Exact a) (map : Table table get)
    (node : NodeId) (block : Slice PayloadId)
    (all : ∀ id ∈ block.val, ShowsPacket get t descriptor classOf read ctx id)
    (acc : Vec (WfqQueuedPacket Q)) (i : Usize)
    (fits : acc.val.length + (block.val.drop i.val).length ≤ Usize.max) :
    ∃ out, wfq.append_loop a table read t node block ctx acc i = ok (.Ok (), out) ∧
      out.val.map listed = acc.val.map listed ++
        rows get t descriptor classOf (block.val.drop i.val) := by
  rw [wfq.append_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i done
    exact ⟨acc, rfl, by simp [List.drop_eq_nil_of_le (le_of_not_gt done), rows, WfqSpec.listing]⟩
  case isTrue =>
    rename_i more
    obtain ⟨p, c, found, fact⟩ := all _ (List.getElem_mem more)
    obtain ⟨r, make, entry⟩ := one ex map node fact
    rw [List.drop_eq_getElem_cons more, List.length_cons] at fits
    obtain ⟨v, push, added⟩ := Protocols.success (Vec.push_spec acc r (by omega))
    obtain ⟨j, add, inc⟩ := increment more
    obtain ⟨out, run, value⟩ := append_loop ex map node block all v j
      (by rw [added, inc, List.length_append, List.length_singleton]; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [read_slice (List.getElem?_eq_getElem more), bind_ok, found, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch, make, push, add, run]
    · rw [value, added, inc, List.drop_eq_getElem_cons more]
      simp only [rows, WfqSpec.listing, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, entry]
termination_by block.val.length - i.val
decreasing_by omega

private theorem halves (ex : Exact a) (map : Table table get) (node : NodeId)
    (left right : Slice PayloadId) (start : Vec (WfqQueuedPacket Q))
    (all : ∀ id ∈ left.val ++ right.val, ShowsPacket get t descriptor classOf read ctx id)
    (fits : start.val.length + left.val.length + right.val.length ≤ Usize.max) :
    ∃ v out, wfq.append a table read t node left ctx start = ok (.Ok (), v) ∧
      wfq.append a table read t node right ctx v = ok (.Ok (), out) ∧
      out.val.map listed =
        start.val.map listed ++ rows get t descriptor classOf (left.val ++ right.val) := by
  obtain ⟨v, first, veq⟩ := append_loop ex map node left
    (fun id h => all id (List.mem_append_left _ h)) start 0#usize
    (by simp; omega)
  rw [show (0#usize).val = 0 by rfl, List.drop_zero] at veq
  have size := congrArg List.length veq
  simp only [List.length_map, List.length_append, rows, WfqSpec.listing] at size
  obtain ⟨out, second, eq⟩ := append_loop ex map node right
    (fun id h => all id (List.mem_append_right _ h)) v 0#usize
    (by simp; omega)
  exact ⟨v, out, first, second, by simp [eq, veq, rows, WfqSpec.listing]⟩

def selectedIds (selected : Option (PacketDescriptor × U8)) : List PayloadId :=
  selected.toList.map (fun x => x.1.id)

theorem listing_refines (ex : Exact a) (map : Table table get) (node : NodeId)
    (left right : Slice PayloadId) (selected : Option (PacketDescriptor × U8))
    (all : ∀ id ∈ left.val ++ right.val, ShowsPacket get t descriptor classOf read ctx id)
    (head : ∀ x ∈ selected, Describes get t descriptor classOf x.1.id x.1 x.2)
    (fits : (selectedIds selected ++ (left.val ++ right.val)).length ≤ Usize.max) :
    ∃ out, wfq.listing a table read t node selected (left, right) ctx = ok (.Ok out) ∧
      out.val.map listed = rows get t descriptor classOf
        (selectedIds selected ++ (left.val ++ right.val)) := by
  simp only [List.length_append] at fits
  obtain ⟨n, add, nv⟩ := Protocols.success
    (Usize.add_spec (x := left.len) (y := right.len)
      (by rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length]; omega))
  simp only [Slice.len_val, Slice.length] at nv
  cases selected with
  | none =>
    change 0 + _ ≤ _ at fits
    obtain ⟨_, capacity, _⟩ := Protocols.success (Usize.add_spec (x := n) (y := 0#usize)
      (by change n.val + 0 ≤ _; omega))
    obtain ⟨v, out, first, second, eq⟩ := halves ex map node left right (Vec.new _) all
      (by change 0 + _ + _ ≤ _; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [wfq.listing, add, bind_ok, lift, core.option.Option.is_some, Option.isSome,
        core.convert.num.FromUsizeBool.from, Bool.false_eq_true, ite_false, capacity,
        Vec.with_capacity, first, uncurry, core.result.Result.Insts.CoreOpsTry.branch, second]
    · exact eq
  | some x =>
    obtain ⟨p, c⟩ := x
    have desc : Describes get t descriptor classOf p.id p c := head (p,c) rfl
    obtain ⟨r, make, entry⟩ := one ex map node desc
    change 1 + _ ≤ _ at fits
    obtain ⟨_, capacity, _⟩ := Protocols.success (Usize.add_spec (x := n) (y := 1#usize)
      (by change n.val + 1 ≤ _; omega))
    obtain ⟨start, push, sv⟩ := Protocols.success (Vec.push_spec (Vec.new _) r
      (by change 0 < Usize.max; omega))
    change start.val = [r] at sv
    obtain ⟨v, out, first, second, eq⟩ := halves ex map node left right start all
      (by rw [sv, List.length_singleton]; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [wfq.listing, add, bind_ok, lift, core.option.Option.is_some, Option.isSome,
        core.convert.num.FromUsizeBool.from, ite_true, capacity, make,
        Vec.with_capacity, push, first, uncurry, core.result.Result.Insts.CoreOpsTry.branch, second]
    · simp [eq, sv, entry, selectedIds, rows, WfqSpec.listing]

/-- A waiting or in-service packet on a cut is backed by the first
matching imported descriptor. The chosen tag has the same payload key. -/
def Imported (get : Lookup T) (t : T) (descriptor : Nat → Packet) (classOf : Nat → Nat)
    (packets : Slice PacketDescriptor) (flows : Slice FlowDescriptor) (monitored : Bool)
    (id : PayloadId) : Prop :=
  ∃ p, Located packets.val flows.val monitored id p (classOf id.val) ∧
    packet p = descriptor id.val ∧ Bound get t id.val

variable {packets : Slice PacketDescriptor} {flows : Slice FlowDescriptor} {monitored : Bool}

theorem Imported.shows {id : PayloadId}
    (h : Imported get t descriptor classOf packets flows monitored id) :
    ShowsPacket get t descriptor classOf (BuiltinFn _ _) (wfq.lookup packets flows monitored) id := by
  obtain ⟨p, loc, desc, bound⟩ := h
  obtain ⟨same, c, found, value⟩ := Located.read loc
  exact ⟨p, c, found, same, desc, value, bound⟩

theorem startup_listing (ex : Exact a) (map : Table table get) (node : NodeId)
    (left right : Slice PayloadId)
    (all : ∀ id ∈ left.val ++ right.val, Imported get t descriptor classOf packets flows monitored id)
    (fits : (left.val ++ right.val).length ≤ Usize.max) :
    ∃ out, wfq.listing a table (BuiltinFn _ _) t node none (left, right)
        (wfq.lookup packets flows monitored) = ok (.Ok out) ∧
      out.val.map listed = rows get t descriptor classOf (left.val ++ right.val) :=
  listing_refines ex map node left right none (fun id h => (all id h).shows)
    (by simp) fits

theorem startup_service (ex : Exact a) (map : Table table get) (node : NodeId)
    {id : PayloadId} (h : Imported get t descriptor classOf packets flows monitored id) :
    ∃ p c r, wfq.lookup packets flows monitored id = ok (.Ok (p,c)) ∧
      p.id = id ∧ wfq.listed a table t p c node = ok (.Ok r) ∧
      listed r = ⟨descriptor id.val, classOf id.val, (tags get t id.val).getD 0⟩ := by
  obtain ⟨p, c, read, desc⟩ := h.shows
  obtain ⟨r, run, eq⟩ := one ex map node desc
  exact ⟨p, c, r, read, desc.1, run, eq⟩

end WfqProof
