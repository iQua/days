import Proof.Pairing.Funs
import Proof.Words
import LeanGuard.Days.EcmpEventLog
import Batteries.Tactic.OpenPrivate

namespace PairingProof

open Aeneas Aeneas.Std Result RustPairing RustPairing.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog

abbrev Rack := alloc.vec.Vec Usize
abbrev Grid := alloc.vec.Vec Rack
abbrev Coord := Usize × Usize
abbrev Table := List (Usize × Coord)
abbrev Positions := _root_.Std.HashMap Nat (Nat × Nat)
abbrev Nats := _root_.Array Nat
abbrev Matrix := _root_.Array Nats
abbrev Pairs := _root_.Array (Nat × Nat)

abbrev structural :=
  HostAttachments.structural_flow_pairs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultPairUsizeUsizeString.call_mut
abbrev sample :=
  HostAttachments.sample_flow_pairs_from.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize.call_mut
abbrev differs :=
  HostAttachments.attachment_grid.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1VecUsizeBool.call_mut
abbrev locate :=
  HostAttachments.grid_positions.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5UsizePairUsizePairUsizeUsize.call_mut

def hosts (r : Rack) : Nats := (r.val.map UScalar.val).toArray
def matrix (g : Grid) : Matrix := (g.val.map hosts).toArray
def pair (p : Coord) := (p.1.val, p.2.val)

def positions : Table → Positions
  | [] => {}
  | (x, p) :: xs => (positions xs).insert x.val (pair p)

def lookup : Table → Usize → Option Coord
  | [], _ => none
  | (x, p) :: xs, q => if x.val = q.val then some p else lookup xs q

def index (t : Table) (q : Usize) :=
  RustPairing.alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
    RustPairing.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (core.borrow.Borrow.Blanket Usize) core.cmp.OrdUsize core.cmp.OrdUsize t q

theorem map_index (t : Table) (q : Usize) :
    index t q = (match lookup t q with | some p => ok p | none => fail .panic) ∧
    (positions t).get? q.val = (lookup t q).map pair := by
  unfold index RustPairing.alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
  induction t with
  | nil => simp [RustPairing.alloc.collections.btree.map.indexBy, positions, lookup]
  | cons entry t ih =>
    obtain ⟨x, p⟩ := entry
    simp only [RustPairing.alloc.collections.btree.map.indexBy, core.borrow.Borrow.Blanket.borrow,
      bind_ok, core.cmp.impls.OrdUsize.cmp, beq_iff_eq, Nat.compare_eq_eq,
      positions, _root_.Std.HashMap.get?_insert, lookup]
    split
    · simp
    · exact ih

theorem location (sw ord host : Usize) :
    locate sw (ord, host) = ok ((host, (sw, ord)), sw) := rfl

theorem width (row : Rack) (ordinals : Usize) :
    differs ordinals row = ok (!((hosts row).size == ordinals.val), ordinals) := by
  simp [differs, HostAttachments.attachment_grid.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1VecUsizeBool.call_mut,
    hosts, bne, UScalar.eq_equiv]

theorem vector {α : Type} (v : alloc.vec.Vec α) (k : Usize) (bound : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok v.val[k.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, run, rfl⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v k bound)
  exact run

theorem host_value (v : Rack) (i : Nat) (h : i < v.val.length) :
    (hosts v)[i]! = v.val[i].val := by
  rw [getElem!_pos (hosts v) i (show i < (hosts v).size by simpa [hosts] using h)]
  simp [hosts]

theorem rack_value (g : Grid) (i : Nat) (h : i < g.val.length) :
    (matrix g)[i]! = hosts g.val[i] := by
  rw [getElem!_pos (matrix g) i (show i < (matrix g).size by simpa [matrix] using h)]
  simp [matrix]

theorem cycle (i off n : Usize) (nz : n.val ≠ 0) (safe : i.val + off.val ≤ Usize.max) :
    ∃ sum idx, i + off = ok sum ∧ sum % n = ok idx ∧ idx.val = (i.val + off.val) % n.val := by
  obtain ⟨sum, add, value⟩ := Protocols.success (Usize.add_spec safe)
  obtain ⟨idx, rem, mod⟩ := Protocols.success (Usize.rem_spec sum nz)
  exact ⟨sum, idx, add, rem, by rw [mod, value]⟩

end PairingProof
