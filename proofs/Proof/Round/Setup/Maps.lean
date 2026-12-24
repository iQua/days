import Proof.Dispatch.Library
import Proof.Dispatch.Started

/-! # The maps of the loader

The loader (`cpu/start.rs`) collects the packets of an LP in a `BTreeMap` and its pinned packets in a `BTreeSet`, both keyed by the id of a packet. `put_map` and `put_set` say what one
insertion does: the entry of the key is the new one, and all others stay. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same)

abbrev PacketId := event.PayloadId
abbrev Packet := image.PacketDescriptor
abbrev PacketMap (V : Type) := alloc.collections.btree.map.BTreeMap PacketId V alloc.alloc.Global
abbrev PacketSet := alloc.collections.btree.set.BTreeSet PacketId alloc.alloc.Global

variable {V : Type} {k : PacketId} {v : V}

/-- Each key is there once. -/
def Keyed (es : List (PacketId × V)) : Prop := (es.map (·.1)).Nodup

private theorem placed : ∀ {es out : List (PacketId × V)}, Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp k v es = ok out → out.Perm ((k, v) :: es)
  | [], out, run => by cases same run; exact .refl _
  | (t, w) :: es, out, run => by
    unfold Entries.place at run
    rw [DispatchProof.Library.compared] at run
    obtain ⟨o, eq, run⟩ := bound run
    cases o with
    | lt => cases same run; exact .refl _
    | _ =>
      obtain ⟨tail, go, run⟩ := bound run
      cases same run
      exact ((placed go).cons _).trans (.swap ..)

/-- **An insertion** puts the new entry in the place of the old one, or adds it. -/
theorem put {es out : List (PacketId × V)} {o : Option V} (keyed : Keyed es) (run : Entries.insert event.PayloadId.Insts.CoreCmpOrd.cmp k v es = ok (o, out)) :
    Keyed out ∧ ∀ e, e ∈ out ↔ e = (k, v) ∨ (e.1 ≠ k ∧ e ∈ es) := by
  unfold Entries.insert at run
  rcases DispatchProof.Library.split k es with ⟨none', absent⟩ | ⟨before, t, w, after, some', rfl, eq, _⟩
  · rw [none'] at run
    simp only [bind_ok] at run
    obtain ⟨out', place, run⟩ := bound run
    cases same run
    have perm := placed place
    refine ⟨(perm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨fun mem => ?_, keyed⟩), fun e => ?_⟩
    · obtain ⟨e, inside, eq⟩ := List.mem_map.mp mem
      exact absent e inside (congrArg UScalar.val eq)
    · rw [perm.mem_iff, List.mem_cons]
      exact or_congr_right ⟨fun mem => ⟨fun eq => absent e mem (congrArg UScalar.val eq), mem⟩, And.right⟩
  · rw [some'] at run
    simp only [bind_ok] at run
    cases same run
    obtain rfl : t = k := UScalar.eq_of_val_eq eq
    refine ⟨by simpa [Keyed] using keyed, fun e => ?_⟩
    unfold Keyed at keyed
    rw [List.map_append, List.map_cons] at keyed
    have ⟨_, once, apart⟩ := List.nodup_append.mp keyed
    have after' := (List.nodup_cons.mp once).1
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (mem | rfl | mem)
      · exact .inr ⟨fun eq => apart _ (List.mem_map_of_mem mem) _ List.mem_cons_self eq, .inl mem⟩
      · exact .inl rfl
      · exact .inr ⟨fun eq => after' (by rw [← eq]; change e.1 ∈ _; exact List.mem_map_of_mem mem), .inr (.inr mem)⟩
    · rintro (rfl | ⟨ne, mem | rfl | mem⟩)
      · exact .inr (.inl rfl)
      · exact .inl mem
      · exact absurd rfl ne
      · exact .inr (.inr mem)

theorem put_map {m m' : PacketMap V} {o : Option V} (keyed : Keyed m.entries)
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd m k v = ok (o, m')) :
    Keyed m'.entries ∧ ∀ e, e ∈ m'.entries ↔ e = (k, v) ∨ (e.1 ≠ k ∧ e ∈ m.entries) := by
  unfold alloc.collections.btree.map.BTreeMap.insert at run
  obtain ⟨⟨o', es⟩, go, run⟩ := bound run
  cases same run
  exact put keyed go

theorem put_set {s s' : PacketSet} {b : Bool} (keyed : s.entries.Nodup)
    (run : alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd s k = ok (b, s')) :
    s'.entries.Nodup ∧ ∀ q, q ∈ s'.entries ↔ q = k ∨ q ∈ s.entries := by
  unfold alloc.collections.btree.set.BTreeSet.insert at run
  obtain ⟨⟨o', es⟩, go, run⟩ := bound run
  cases same run
  have back : s.units.map Prod.fst = s.entries := by simp [alloc.collections.btree.set.BTreeSet.units, List.map_map, Function.comp_def]
  have ⟨once, all⟩ := put (show (s.units.map Prod.fst).Nodup from back ▸ keyed) go
  refine ⟨once, fun q => ?_⟩
  simp only [List.mem_map, all]
  constructor
  · rintro ⟨e, rfl | ⟨_, mem⟩, rfl⟩
    · exact .inl rfl
    · exact .inr (back ▸ List.mem_map_of_mem (f := Prod.fst) mem)
  · intro mem
    by_cases eq : q = k
    · exact ⟨(k, ()), .inl rfl, eq.symm⟩
    · exact ⟨(q, ()), .inr ⟨eq, List.mem_map_of_mem (mem.resolve_left eq)⟩, rfl⟩

/-- What a map has for a key. -/
theorem look_map {m : PacketMap V} (keyed : Keyed m.entries) {o : Option V} (run : alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.PayloadId) event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd m k = ok o) : ∀ v, o = some v ↔ (k, v) ∈ m.entries := by
  have go := DispatchProof.Library.found k m.entries
  cases same (run.symm.trans go)
  intro v
  constructor
  · intro is
    obtain ⟨⟨t, w⟩, found, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain rfl : t = k := UScalar.eq_of_val_eq (by simpa using List.find?_some found)
    exact List.mem_of_find?_eq_some found
  · intro mem
    cases is : m.entries.find? (·.1.val = k.val) with
    | none => have := List.find?_eq_none.mp is _ mem; simp at this
    | some e =>
      have eq : e.1 = k := UScalar.eq_of_val_eq (by simpa using List.find?_some is)
      have : e = (k, v) := List.inj_on_of_nodup_map keyed (List.mem_of_find?_eq_some is) mem eq
      rw [this]; rfl

/-! ## One share of the slice -/

/-- A returned `&mut slice[i]` reads the entry at `i`, and the write-back sets it. -/
theorem lent {α : Type} {s : Slice α} {i : Usize} {a : α} {back} (run : Slice.index_mut_usize s i = ok (a, back)) :
    s.val[i.val]? = some a ∧ ∀ b, (back b).val = s.val.set i.val b := by
  unfold Slice.index_mut_usize at run
  obtain ⟨a', read, run⟩ := bound run
  cases same run
  exact ⟨DispatchProof.Start.slice_at read, fun b => by simp⟩

/-- The same for a vector. -/
theorem lent_vec {α : Type} {s : alloc.vec.Vec α} {i : Usize} {a : α} {back} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) s i = ok (a, back)) :
    s.val[i.val]? = some a ∧ ∀ b, (back b).val = s.val.set i.val b := by
  have ⟨at', put⟩ := DispatchProof.SwitchArm.taken run
  exact ⟨at', fun b => by rw [put]⟩

end SetupProof
