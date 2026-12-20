import Proof.Wfq.Mask
import Proof.Wfq.Service
import Proof.Pfc.AdmissionClass

/-! Interpret an actual checkpoint resident. The validating read is
bound to the same flow and packet classifier as live egress service. -/
namespace WfqProof.History

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open WfqSpec alloc.vec

abbrev Read (R : Type) := core.ops.function.Fn R PayloadId (PacketDescriptor × U8)

variable {A T R : Type} {a : scalar.wfq.Arithmetic A Q Nat} {table : scalar.wfq.Tags T Q}
  {get : Lookup T} {s : State T} {read : Read R} {ctx : R}
  {desc : PayloadId → PacketDescriptor} {flow : PayloadId → FlowDescriptor}

structure Input (get : Lookup T) (s : State T) (read : Read R) (ctx : R)
    (desc : PayloadId → PacketDescriptor) (flow : PayloadId → FlowDescriptor)
    (id : PayloadId) : Prop where
  same : (desc id).id = id
  owner : (flow id).id = (desc id).flow
  bound : Bound get s.packet_finish_times id.val
  classes : (flow id).priority.val < 8 ∧ (flow id).feedback_priority.val < 8
  fields : read.call ctx id = (do
    let priority ← (flow id).packet_priority (desc id).kind
    ok (desc id, priority))

def resident (get : Lookup T) (s : State T) (desc : PayloadId → PacketDescriptor)
    (flow : PayloadId → FlowDescriptor) (id : PayloadId) : Resident :=
  let c := WfqProof.classId s (desc id)
  ⟨c, PfcControl.Admission.packetClass (flow id) (desc id).kind,
    decide ((tags get s.packet_finish_times id.val).getD 0 < (clock s).finishTimes.getD c 0)⟩

structure AtSlot (n : Nat) (x : Resident) (i : Usize) (p : U8) : Prop where
  index : i.val = x.classId
  key : p.val = x.priority
  fits : i.val < n
  small : p.val < 8

theorem resident_refines (ex : Exact a) (map : Table table get) (valid : Valid s)
    {id : PayloadId} (h : Input get s read ctx desc flow id) :
    let x := resident get s desc flow id
    ∃ i p, wfq.resident a table read s id ctx = ok (i, p, x.older) ∧
      AtSlot s.weights.val.length x i p := by
  obtain ⟨p, classify, pv, _, which⟩ :=
    PfcControl.Admission.packet_priority_refines (flow id) (desc id).kind
  have small : p.val < 8 := by
    rcases which with rfl | rfl
    · exact h.classes.1
    · exact h.classes.2
  obtain ⟨r, run, eq⟩ := modulo (desc id).flow (n := s.weights.len)
    (by simpa only [Vec.len_val, Vec.length] using valid.classes)
  rw [Vec.len_val, Vec.length] at eq
  let i := UScalar.cast .Usize r
  have value : i.val = WfqProof.classId s (desc id) := by
    simpa [WfqProof.classId, weights, LeanGuard.Days.Semantics.packetClass, packet, i] using eq
  have fits : i.val < s.weights.val.length := eq.trans_lt (Nat.mod_lt _ valid.classes)
  have bound : i.val < s.finish_times.val.length := fits.trans_eq valid.finishes.symm
  have entry : s.finish_times.val[i.val]? = some s.finish_times.val[i.val] :=
    List.getElem?_eq_getElem bound
  have last : (clock s).finishTimes.getD (WfqProof.classId s (desc id)) 0 =
      rat s.finish_times.val[i.val] := by
    simp [clock, List.getD, ← value, entry]
  obtain ⟨tag, found, good, finish⟩ := h.bound.tag
  refine ⟨i, p, ?_, value, pv, fits, small⟩
  simp only [wfq.resident, h.fields, classify, bind_ok, uncurry, lift, run, map.read, found,
    core.option.Option.expect, Result.ofOption, WfqProof.index entry,
    ex.less good (valid.good _ (List.getElem_mem bound)),
    resident, last, finish, i]

/-- Once a waiting class reaches its maximum, no later member of that
class is older. This follows from physical order, even at equal tags. -/
def Coherent (xs : List Resident) :=
  xs.Pairwise (fun x y => x.classId = y.classId → y.older = true → x.older = true)

theorem coherent {ids : List PayloadId}
    (order : Ordered (tags get s.packet_finish_times) (ids.map UScalar.val))
    (desc : PayloadId → PacketDescriptor) (flow : PayloadId → FlowDescriptor) :
    Coherent (ids.map (resident get s desc flow)) := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (List.pairwise_map.mp order)
  intro x y le same older
  simp only [resident, decide_eq_true_eq] at same older ⊢
  rw [same]
  exact lt_of_le_of_lt le older

/-- One more waiter gives a point update of the independently defined
whole-list mask. A waiting maximum cancels any in-service contribution. -/
theorem skipped_append (busy : Option Resident) (xs : List Resident) (x : Resident)
    (order : ∀ y ∈ xs, y.classId = x.classId → x.older = true → y.older = true) (c : Nat) :
    skipped busy (xs ++ [x]) c =
      if x.classId = c then
        (if x.older then skipped busy xs c ||| WfqSpec.bit x.priority else 0)
      else skipped busy xs c := by
  by_cases same : x.classId = c
  · subst c
    cases older : x.older with
    | false => simp [skipped, older]
    | true =>
      have no : xs.any (fun y => y.classId == x.classId && !y.older) = false := by
        rw [List.any_eq_false]
        intro y mem
        by_cases eq : y.classId = x.classId
        · simp [order y mem eq older]
        · simp [eq]
      simp [skipped, no, older, List.filter_append, List.foldl_append]
  · simp [skipped, same, List.filter_append, List.foldl_append]

/-- Exactly one byte per class, in increasing class order. -/
def Encodes (xs : List U8) (n : Nat) (f : Nat → Mask) : Prop :=
  xs.map mask = (List.range n).map f

theorem Encodes.entry {xs : List U8} {n : Nat} {f : Nat → Mask}
    (h : Encodes xs n f) {i : Usize} (lt : i.val < n) :
    ∃ m, xs[i.val]? = some m ∧ mask m = f i.val := by
  have atI : (xs.map mask)[i.val]? = some (f i.val) := by
    rw [h, List.getElem?_map, List.getElem?_range lt]
    rfl
  rw [List.getElem?_map] at atI
  exact Option.map_eq_some_iff.mp atI

theorem Encodes.write {xs : List U8} {n : Nat} {f g : Nat → Mask}
    (h : Encodes xs n f) (i : Usize) (m : U8)
    (eq : ∀ c, g c = if i.val = c then mask m else f c) :
    Encodes (xs.set i.val m) n g := by
  unfold Encodes at h ⊢
  rw [List.map_set, h]
  apply List.ext_getElem
  · simp
  · intro c h₁ h₂
    simp [List.getElem_set, eq]

end WfqProof.History
