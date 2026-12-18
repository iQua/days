import Proof.TcpLedger.Map

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger
open RustTcpLedger.alloc.collections.btree.map

abbrev Segments := Rows image.PacketDescriptor
abbrev Bank := Rows Segments
abbrev global := alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev flowOrder := event.FlowId.Insts.CoreCmpOrd
abbrev borrow := core.borrow.Borrow.Blanket U64

def atFlow (bank : Bank) (flow : U64) := (lookup flow bank).getD []

variable {V : Type} {o : core.cmp.Ord U64}

theorem get_spec (ho : KeyOrder o) (k : U64) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.get global borrow o o xs k = ok (lookup k xs) := by
  simp only [BTreeMap.get, borrow, (locate_spec ho k xs hs).1, bind_ok]
  cases lookup k xs <;> rfl

theorem get_mut_spec (ho : KeyOrder o) (k : U64) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.get_mut global borrow o o xs k =
      ok (lookup k xs, fun val => match lookup k xs, val with
        | some _, some v => update k (some v) xs
        | _, _ => xs) := by
  simp only [BTreeMap.get_mut, borrow, (locate_spec ho k xs hs).1, bind_ok]
  cases lookup k xs <;>
    simp only [Cut.write, update, Option.map_none, Option.map_some, Option.getD_some,
      Option.toList_some, List.append_assoc, List.singleton_append]
  congr 2
  funext val
  cases val <;> rfl

theorem remove_spec (ho : KeyOrder o) (k : U64) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.remove global borrow o o xs k = ok (lookup k xs, update k none xs) := by
  simp only [BTreeMap.remove, borrow, (locate_spec ho k xs hs).1, bind_ok]
  cases lookup k xs <;> simp [update]

theorem insert_spec (ho : KeyOrder o) (k : U64) (v : V) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.insert global o xs k v = ok (lookup k xs, update k (some v) xs) := by
  simp only [BTreeMap.insert, (locate_spec ho k xs hs).1, bind_ok]
  cases lookup k xs <;> simp [Cut.write, update]

theorem split_spec (ho : KeyOrder o) (k : U64) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.split_off global o borrow o core.clone.CloneGlobal xs k =
      ok (retain k xs, lower k xs) := by
  obtain ⟨he, _, hr⟩ := locate_spec ho k xs hs
  simp only [BTreeMap.split_off, borrow, he, bind_ok, hr]

theorem entry_spec (ho : KeyOrder o) (k : U64) (xs : Rows V) (hs : Ordered xs) :
    BTreeMap.entry global o xs k =
      ok ((match lookup k xs with
        | none => .Vacant ()
        | some v => .Occupied v), fun slot => match slot with
          | .Occupied v => update k (some v) xs
          | .Vacant _ => xs) := by
  simp only [BTreeMap.entry, (locate_spec ho k xs hs).1, bind_ok]
  cases lookup k xs <;> simp [Cut.write, update]
  all_goals funext slot; cases slot <;> rfl

end TcpLedgerProof
