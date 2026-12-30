import Proof.PacketStore.Listed
import Proof.Dispatch.TcpLedger

/-! # The packets that a later run needs

The extracted `resumable_packets` puts each sent TCP segment that the store does not have into
the store, and returns the descriptors in the order of their ids. It takes the segments from the
last flow and the last sequence down, so of two segments with one id it keeps the later one. -/

namespace DispatchProof.Resumed

open Aeneas Aeneas.Std Result RustTime
open StoreProof (StoreInv storeMap payloadOf Orders residentInst copyInst)

/-- The packet that a sent segment becomes in the store. -/
def extra (d : image.PacketDescriptor) : scalar.ResidentPacket := ⟨d, none, 0#u64, 0#u32, false⟩

/-- The first segment of the list with the id `k`. -/
def named (l : List image.PacketDescriptor) (k : Nat) : Option image.PacketDescriptor := l.find? fun d => d.id.val = k

/-- The segments of the table, from the last flow and the last sequence down. -/
def segments (l : List (event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global)) :
    List image.PacketDescriptor :=
  l.reverse.flatMap fun e => e.2.entries.reverse.map (·.2)

theorem named_append (l m : List image.PacketDescriptor) (k : Nat) : named (l ++ m) k = (named l k).or (named m k) :=
  List.find?_append ..

/-- What a loop leaves in the store. -/
def Adds (t u : packet_store.PacketStore scalar.ResidentPacket) (l : List image.PacketDescriptor) : Prop :=
  StoreInv payloadOf u ∧ ∀ k, storeMap payloadOf u k = (storeMap payloadOf t k).or ((named l k).map extra)

private theorem flow_loop (n : Nat) :
    ∀ (sent : alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global) t u, sent.entries.length = n →
      StoreInv payloadOf t → scalar.resumable_packets_loop0_loop0 sent t = ok u → Adds t u (sent.entries.reverse.map (·.2)) := by
  induction n with
  | zero =>
    intro sent t u none' inv run
    rw [scalar.resumable_packets_loop0_loop0.eq_1] at run
    have none' := List.eq_nil_of_length_eq_zero none'
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, none', List.getLast?_nil, bind_ok] at run
    obtain rfl := Completion.same (show ok t = ok u from run)
    exact ⟨inv, fun k => by simp [named, none']⟩
  | succ n more =>
    intro sent t u length inv run
    obtain ⟨front, last, eq⟩ : ∃ front last, sent.entries = front ++ [last] :=
      ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one length)).symm⟩
    rw [scalar.resumable_packets_loop0_loop0.eq_1] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, eq, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, bind_ok] at run
    obtain ⟨b, has, run⟩ := StoreProof.returned run
    have has := has.symm.trans (StoreProof.store_contains residentInst copyInst payloadOf StoreProof.reads t inv last.2.id)
    have size : front.length = n := by rw [eq] at length; simpa using length
    simp only [ok.injEq] at has
    subst has
    cases here : storeMap payloadOf t last.2.id.val with
    | some r =>
      simp only [here, Option.isSome_some, ite_true] at run
      obtain ⟨inv', all⟩ := more _ t u size inv run
      refine ⟨inv', fun k => ?_⟩
      rw [all k, eq]
      by_cases is : last.2.id.val = k
      · subst is; simp [here]
      · simp [named, is]
    | none =>
      simp only [here, Option.isSome_none, Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨_, t'⟩, insert, run⟩ := StoreProof.returned run
      have room := StoreProof.store_insert_room residentInst copyInst payloadOf StoreProof.reads t inv (extra last.2) insert
      obtain ⟨t'', insert', invT, map, _⟩ := StoreProof.store_insert residentInst copyInst payloadOf StoreProof.reads t inv (extra last.2) room
      have eqT := insert.symm.trans insert'
      simp only [ok.injEq, Prod.mk.injEq] at eqT
      obtain ⟨_, rfl⟩ := eqT
      obtain ⟨inv', all⟩ := more _ t' u size invT run
      refine ⟨inv', fun k => ?_⟩
      rw [all k, map, eq]
      by_cases is : last.2.id.val = k
      · subst is
        simp [StoreSpec.Map.put, payloadOf, extra, named, here]
      · have other : k ≠ last.2.id.val := fun h => is h.symm
        simp [StoreSpec.Map.put, payloadOf, extra, named, is, other]

private theorem table_loop (n : Nat) : ∀ (table : TcpLedger.Table) t u, table.entries.length = n → StoreInv payloadOf t →
    scalar.resumable_packets_loop0 table t = ok u → Adds t u (segments table.entries) := by
  induction n with
  | zero =>
    intro table t u none' inv run
    rw [scalar.resumable_packets_loop0.eq_1] at run
    have none' := List.eq_nil_of_length_eq_zero none'
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, none', List.getLast?_nil, bind_ok] at run
    obtain rfl := Completion.same (show ok t = ok u from run)
    exact ⟨inv, fun k => by simp [named, segments, none']⟩
  | succ n more =>
    intro table t u length inv run
    obtain ⟨front, last, eq⟩ : ∃ front last, table.entries = front ++ [last] :=
      ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one length)).symm⟩
    rw [scalar.resumable_packets_loop0.eq_1] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, eq, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, bind_ok] at run
    obtain ⟨m, inner, run⟩ := StoreProof.returned run
    obtain ⟨invM, first⟩ := flow_loop _ last.2 t m rfl inv inner
    obtain ⟨inv', all⟩ := more _ m u (by rw [eq] at length; simpa using length) invM run
    refine ⟨inv', fun k => ?_⟩
    rw [all k, first k, eq, Option.or_assoc, ← Option.map_or, ← named_append]
    simp [segments]

private theorem descriptors_loop (ps : Slice scalar.ResidentPacket) (n : Nat) :
    ∀ (out : alloc.vec.Vec image.PacketDescriptor) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length → out.val.length ≤ i.val →
      ∃ v, scalar.descriptors_loop ps out i = ok v ∧ v.val = out.val ++ (ps.val.drop i.val).map (·.descriptor) := by
  induction n with
  | zero =>
    intro out i left le _
    rw [scalar.descriptors_loop.eq_1, ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)]
    exact ⟨out, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
  | succ n more =>
    intro out i left le small
    have lt : i.val < ps.val.length := by omega
    have max : ps.val.length ≤ Usize.max := ps.property
    obtain ⟨j, add, step⟩ := StoreProof.succ_usize i (by omega)
    obtain ⟨out', push, eq'⟩ := Protocols.success (alloc.vec.Vec.push_spec out (ps.val[i.val]).descriptor (by scalar_tac))
    obtain ⟨v, run, eq⟩ := more out' j (by omega) (by omega) (by rw [eq']; simp; omega)
    rw [scalar.descriptors_loop.eq_1, ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)]
    refine ⟨v, ?_, by rw [eq, eq', step, List.drop_eq_getElem_cons lt, List.map_cons, List.append_assoc]; rfl⟩
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt, bind_ok, push, add, run]

/-- **What `resumable_packets` returns**: the stored packets and the sent segments that are not stored, in
    the order of their ids. -/
theorem resumable {T : Type} {t : packet_store.PacketStore scalar.ResidentPacket} (inv : StoreInv payloadOf t) {table : TcpLedger.Table}
    {sort : core.ops.function.FnOnce T (alloc.vec.Vec scalar.ResidentPacket) (alloc.vec.Vec scalar.ResidentPacket)} {env : T}
    (orders : Orders payloadOf sort env) {out : alloc.vec.Vec image.PacketDescriptor}
    (run : scalar.resumable_packets sort t table env = ok out) :
    (out.val.map (·.id.val)).Pairwise (· < ·) ∧
      ∀ d, d ∈ out.val ↔ ((storeMap payloadOf t d.id.val).map (·.descriptor)).or (named (segments table.entries) d.id.val) = some d := by
  unfold scalar.resumable_packets at run
  obtain ⟨u, loop, run⟩ := StoreProof.returned run
  obtain ⟨v, sorted, run⟩ := StoreProof.returned run
  obtain ⟨invU, map⟩ := table_loop _ table t u rfl inv loop
  obtain ⟨increasing, all⟩ := StoreProof.store_sorted residentInst copyInst invU orders sorted
  have eq : out.val = v.val.map (·.descriptor) := by
    obtain ⟨w, run', eq⟩ := descriptors_loop (alloc.vec.Vec.deref v) _ (alloc.vec.Vec.with_capacity _ (Slice.len (alloc.vec.Vec.deref v))) 0#usize
      rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])
    obtain rfl : w = out := by simpa using run'.symm.trans run
    rw [eq]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]
  refine ⟨by rw [eq, List.map_map]; exact increasing, fun d => ?_⟩
  have back : ((storeMap payloadOf t d.id.val).map (·.descriptor)).or (named (segments table.entries) d.id.val) =
      (storeMap payloadOf u d.id.val).map (·.descriptor) := by
    rw [map, Option.map_or, Option.map_map]
    cases named (segments table.entries) d.id.val <;> rfl
  rw [back, eq, List.mem_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, mem, rfl⟩
    exact ⟨r, (all _ r).mpr ⟨mem, rfl⟩, rfl⟩
  · rintro ⟨r, at', eq⟩
    exact ⟨r, ((all _ r).mp at').1, eq⟩

end DispatchProof.Resumed
