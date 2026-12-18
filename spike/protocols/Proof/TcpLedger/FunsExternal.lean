module
public import Proof.TcpLedger.Types
@[expose] public section

namespace RustTcpLedger

open Aeneas.Std Result

/-- The observable result of searching an ordered map. The caller's borrow
    and ordering functions both run, with the usual Aeneas error semantics. -/
structure Cut (K V : Type) where
  lower : List (K × V)
  found : Option (K × V)
  upper : List (K × V)

def locate {K V Q : Type} (borrow : core.borrow.Borrow K Q)
    (order : core.cmp.Ord Q) (q : Q) : List (K × V) → Result (Cut K V)
  | [] => ok ⟨[], none, []⟩
  | (k, v) :: xs => do
    let u ← borrow.borrow k
    let cmp ← order.cmp u q
    match cmp with
    | .lt =>
      let c ← locate borrow order q xs
      ok {c with lower := (k, v) :: c.lower}
    | .eq => ok ⟨[], some (k, v), xs⟩
    | .gt => ok ⟨[], none, (k, v) :: xs⟩

/-- BTreeMap::insert keeps the stored key if a comparison is equal. -/
def Cut.write {K V : Type} (c : Cut K V) (key : K) (v : V) : List (K × V) :=
  c.lower ++ ((c.found.map Prod.fst).getD key, v) :: c.upper

namespace alloc.collections.btree.map

variable {K V A Q : Type}

/- Operations on alloc/src/collections/btree/map.rs. The backward function
   supplied by get_mut writes back only through an existing mutable borrow. -/
def BTreeMap.get (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (t : BTreeMap K V A) (q : Q) :
    Result (Option V) := do
  let c ← locate borrow order q t
  ok (c.found.map Prod.snd)

def BTreeMap.get_mut (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (t : BTreeMap K V A) (q : Q) :
    Result (Option V × (Option V → BTreeMap K V A)) := do
  let c ← locate borrow order q t
  ok (c.found.map Prod.snd, fun o => match c.found, o with
    | some (k, _), some v => c.write k v
    | _, _ => t)

def BTreeMap.remove (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (t : BTreeMap K V A) (q : Q) :
    Result (Option V × BTreeMap K V A) := do
  let c ← locate borrow order q t
  ok (c.found.map Prod.snd, c.lower ++ c.upper)

def BTreeMap.insert (_ : core.alloc.AllocatorClone A) (order : core.cmp.Ord K)
    (t : BTreeMap K V A) (k : K) (v : V) : Result (Option V × BTreeMap K V A) := do
  let c ← locate (core.borrow.Borrow.Blanket K) order k t
  ok (c.found.map Prod.snd, c.write k v)

def BTreeMap.split_off (_ : core.alloc.AllocatorClone A) (order : core.cmp.Ord Q)
    (borrow : core.borrow.Borrow K Q) (_ : core.cmp.Ord K) (_ : core.clone.Clone A)
    (t : BTreeMap K V A) (q : Q) : Result (BTreeMap K V A × BTreeMap K V A) := do
  let c ← locate borrow order q t
  ok (c.found.toList ++ c.upper, c.lower)

def BTreeMap.pop_last (_ : core.alloc.AllocatorClone A) (_ : core.cmp.Ord K)
    (t : BTreeMap K V A) : Result (Option (K × V) × BTreeMap K V A) :=
  ok (t.getLast?, t.dropLast)

def BTreeMap.is_empty (_ : core.alloc.AllocatorClone A) (t : BTreeMap K V A) :
    Result Bool := ok t.isEmpty

def BTreeMapKVGlobal.Insts.CoreDefaultDefault.default (K V : Type) :
    Result (BTreeMap K V alloc.alloc.Global) := ok []

/- entry and or_default preserve the selected key and capture the two
   untouched sublists in the Aeneas backward continuation. -/
def BTreeMap.entry (_ : core.alloc.AllocatorClone A) (order : core.cmp.Ord K)
    (t : BTreeMap K V A) (k : K) :
    Result (entry.Entry K V A × (entry.Entry K V A → BTreeMap K V A)) := do
  let c ← locate (core.borrow.Borrow.Blanket K) order k t
  ok ((match c.found with
    | some (_, v) => .Occupied v
    | none => .Vacant ()), fun e => match e with
      | .Occupied v => c.write k v
      | .Vacant _ => t)

def entry.Entry.or_default (_ : core.cmp.Ord K) (d : core.default.Default V)
    (_ : core.alloc.AllocatorClone A) (e : entry.Entry K V A) :
    Result (V × (V → entry.Entry K V A)) := do
  let v ← match e with
    | .Occupied v => ok v
    | .Vacant _ => d.default
  ok (v, entry.Entry.Occupied)

end alloc.collections.btree.map
end RustTcpLedger
