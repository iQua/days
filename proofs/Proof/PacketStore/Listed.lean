import Proof.Time.Funs
import Proof.PacketStore.Store

/-! # The packets that leave the store

`into_sorted_with` hands every stored packet to the sort, once. A small store is that list
already. A large one reads its slots: each full slot has a bucket, because the free slots and
the counted buckets fill the slab (`SlabInv.free`, `SlabInv.count`). -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} {pid : V → U64}

/-- The packet of a full slot. -/
def full : packet_store.Slot V → Option V
  | .Full v => some v
  | .Vacant _ => none

private theorem packets_loop (slots : alloc.vec.Vec (packet_store.Slot V)) (n : Nat) :
    ∀ (out : alloc.vec.Vec V) (i : Usize), slots.val.length - i.val = n → i.val ≤ slots.val.length → out.val.length ≤ i.val →
      ∃ v, packet_store.Slab.packets_loop slots out i = ok v ∧ v.val = out.val ++ (slots.val.drop i.val).filterMap full := by
  induction n with
  | zero =>
    intro out i left le _
    rw [packet_store.Slab.packets_loop.eq_1,
      ite_eq_right (by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    exact ⟨out, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
  | succ n more =>
    intro out i left le small
    have lt : i.val < slots.val.length := by omega
    have max : slots.val.length ≤ Usize.max := slots.property
    obtain ⟨j, add, step⟩ := succ_usize i (by omega)
    rw [packet_store.Slab.packets_loop.eq_1,
      ite_eq_left (by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    simp only [vindex slots i lt, bind_ok]
    rw [List.drop_eq_getElem_cons lt, List.filterMap_cons]
    cases at' : slots.val[i.val] with
    | Vacant f =>
      obtain ⟨v, run, eq⟩ := more out j (by omega) (by omega) (by omega)
      exact ⟨v, by simp [add, run], by rw [eq, step]; rfl⟩
    | Full r =>
      obtain ⟨out', push, eq'⟩ := Protocols.success (alloc.vec.Vec.push_spec out r (by scalar_tac))
      obtain ⟨v, run, eq⟩ := more out' j (by omega) (by omega) (by rw [eq']; simp; omega)
      exact ⟨v, by simp [push, add, run], by rw [eq, eq', step]; simp [full]⟩

/-- **A full slot has its bucket.** -/
theorem SlabInv.bucket {s : packet_store.Slab V} (S : SlabInv pid s) {i : Nat} {v : V} (at' : s.slots.val[i]? = some (.Full v)) :
    ∃ j < s.buckets.val.length, occ (bat s.buckets.val j) ∧ (bat s.buckets.val j).slot.val = i := by
  classical
  obtain ⟨L, chain, once, fill⟩ := S.free
  by_contra none'
  push_neg at none'
  -- The slots of the buckets, the free slots and `i` are different, and there are too many of them.
  let B := s.buckets.val.filter occb
  have inB : ∀ b ∈ B, ∃ j < s.buckets.val.length, occ (bat s.buckets.val j) ∧ bat s.buckets.val j = b := by
    intro b mem
    obtain ⟨mem, on⟩ := List.mem_filter.mp mem
    obtain ⟨j, lt, eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨j, lt, by rw [bat_lt lt, eq]; exact (occb_iff _).mp on, by rw [bat_lt lt, eq]⟩
  have nodupB : (B.map fun b => b.slot.val).Nodup := by
    have pw : s.buckets.val.Pairwise fun a b => occ a → occ b → a.slot.val ≠ b.slot.val := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb lt oa ob eq
      have := S.inj a b ha hb (by rw [bat_lt ha]; exact oa) (by rw [bat_lt hb]; exact ob)
        (by rw [bat_lt ha, bat_lt hb]; exact UScalar.eq_of_val_eq eq)
      omega
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (pw.filter _).imp_of_mem fun ma mb h => h ((occb_iff _).mp (List.mem_filter.mp ma).2) ((occb_iff _).mp (List.mem_filter.mp mb).2)
  have fullB : ∀ k ∈ B.map fun b => b.slot.val, ∃ w, s.slots.val[k]? = some (.Full w) := by
    intro k mem
    obtain ⟨b, mb, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, lt, on, rfl⟩ := inB b mb
    obtain ⟨w, hw, _⟩ := S.holds j lt on
    exact ⟨w, hw⟩
  have free : ∀ k ∈ L, ∃ f, s.slots.val[k]? = some (.Vacant f) := fun k mem => chain_vacant chain k mem
  have all : (i :: (B.map (fun b => b.slot.val) ++ L)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun mem => ?_, nodupB, once, fun a ma b mb eq => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨b, mb, eq⟩ := List.mem_map.mp mem
        obtain ⟨j, lt, on, rfl⟩ := inB b mb
        exact none' j lt on eq
      · obtain ⟨f, vacant⟩ := free i mem
        rw [at'] at vacant; cases vacant
    · obtain ⟨w, hw⟩ := fullB a ma
      obtain ⟨f, vacant⟩ := free b mb
      rw [eq, vacant] at hw; cases hw
  have within : (i :: (B.map (fun b => b.slot.val) ++ L)) ⊆ List.range s.slots.val.length := by
    intro k mem
    have some' : ∃ w, s.slots.val[k]? = some w := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, at'⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact (fullB k mem).elim fun _ h => ⟨_, h⟩
        · exact (free k mem).elim fun _ h => ⟨_, h⟩
    exact List.mem_range.mpr (some'.elim fun _ h => (List.getElem?_eq_some_iff.mp h).1)
  have count := (List.subperm_of_subset all within).length_le
  have sizeB : B.length = s.len.val := by rw [← S.count, List.countP_eq_length_filter]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range] at count
  omega

/-- **`Slab::packets` lists the packets of the map, each once.** -/
theorem slab_packets (C : core.marker.Copy V) {s : packet_store.Slab V} (S : SlabInv pid s) :
    ∃ v, packet_store.Slab.packets C s = ok v ∧ Distinct pid v.val ∧ ∀ k r, slabMap s k = some r ↔ r ∈ v.val ∧ (pid r).val = k := by
  obtain ⟨v, run, eq⟩ := packets_loop s.slots _ (alloc.vec.Vec.with_capacity V s.len) 0#usize rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])
  have eq : v.val = s.slots.val.filterMap full := by rw [eq]; simp [alloc.vec.Vec.with_capacity]
  have here : ∀ r, r ∈ v.val ↔ ∃ i : Nat, s.slots.val[i]? = some (.Full r) := by
    intro r
    rw [eq, List.mem_filterMap]
    constructor
    · rintro ⟨slot, mem, is⟩
      obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
      cases slot with
      | Vacant _ => cases is
      | Full w => cases is; exact ⟨i, at'⟩
    · rintro ⟨i, at'⟩
      exact ⟨_, List.mem_iff_getElem?.mpr ⟨i, at'⟩, rfl⟩
  -- The bucket of a full slot has its packet's id.
  have named : ∀ {i : Nat} {r : V}, s.slots.val[i]? = some (.Full r) → ∃ j < s.buckets.val.length, occ (bat s.buckets.val j) ∧
      (bat s.buckets.val j).slot.val = i ∧ (bat s.buckets.val j).payload = pid r ∧ slabMap s (pid r).val = some r := by
    intro i r at'
    obtain ⟨j, lt, on, slot⟩ := S.bucket at'
    obtain ⟨w, hw, id, look⟩ := slabMap_at S j lt on
    rw [slot, at'] at hw
    cases hw
    exact ⟨j, lt, on, slot, id.symm, id ▸ look⟩
  refine ⟨v, run, ?_, fun k r => ⟨fun look => ?_, ?_⟩⟩
  · unfold Distinct
    rw [eq, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filterMap, List.pairwise_iff_getElem]
    intro a b ha hb lt x isX y isY same
    have fullOf : ∀ {i : Nat} (h : i < s.slots.val.length) {x : V}, full s.slots.val[i] = some x → s.slots.val[i]? = some (.Full x) := by
      intro i h x is
      rw [List.getElem?_eq_getElem h]
      cases at' : s.slots.val[i] with
      | Vacant _ => rw [at'] at is; cases is
      | Full w => rw [at'] at is; cases is; rfl
    obtain ⟨j, ltJ, onJ, slotJ, idJ, _⟩ := named (fullOf ha isX)
    obtain ⟨k, ltK, onK, slotK, idK, _⟩ := named (fullOf hb isY)
    obtain rfl := S.index.distinct j k ltJ ltK onJ onK (by rw [idJ, idK]; exact UScalar.eq_of_val_eq same)
    omega
  · have id := slabMap_key pid S look
    unfold slabMap at look
    split at look
    · rename_i b _
      split at look
      · rename_i at'; cases look
        exact ⟨(here _).mpr ⟨_, at'⟩, id⟩
      · cases look
    · cases look
  · rintro ⟨mem, rfl⟩
    obtain ⟨i, at'⟩ := (here r).mp mem
    exact (named at').choose_spec.2.2.2.2

/-- The sort of the packets: the same packets, with ids that never decrease. -/
def Orders {T : Type} (pid : V → U64) (sort : core.ops.function.FnOnce T (alloc.vec.Vec V) (alloc.vec.Vec V)) (env : T) : Prop :=
  ∀ v out, sort.call_once env v = ok out → out.val.Perm v.val ∧ out.val.Pairwise fun a b => (pid a).val ≤ (pid b).val

/-- **`into_sorted_with` returns the packets of the store in the order of their ids.** -/
theorem store_sorted {T : Type} (R : packet_store.Resident V) (C : core.marker.Copy V) {t : packet_store.PacketStore V} (I : StoreInv pid t)
    {sort : core.ops.function.FnOnce T (alloc.vec.Vec V) (alloc.vec.Vec V)} {env : T} (orders : Orders pid sort env) {out : alloc.vec.Vec V}
    (run : packet_store.PacketStore.into_sorted_with R C sort t env = ok out) :
    (out.val.map fun r => (pid r).val).Pairwise (· < ·) ∧ ∀ k r, storeMap pid t k = some r ↔ r ∈ out.val ∧ (pid r).val = k := by
  obtain ⟨v, list, run⟩ := returned run
  have all : Distinct pid v.val ∧ ∀ k r, storeMap pid t k = some r ↔ r ∈ v.val ∧ (pid r).val = k := by
    cases t with
    | Small l =>
      obtain rfl : (l : alloc.vec.Vec V) = v := by simpa using list
      exact ⟨I.1, fun k r => lookup_eq_some I.1⟩
    | Large s =>
      obtain ⟨w, run', spec⟩ := slab_packets C I
      obtain rfl : w = v := by simpa using run'.symm.trans list
      exact spec
  obtain ⟨perm, sorted⟩ := orders v out run
  refine ⟨?_, fun k r => by rw [all.2, perm.mem_iff]⟩
  have once : (out.val.map fun r => (pid r).val).Nodup := (perm.map _).nodup_iff.mpr all.1
  exact ((List.pairwise_map.mpr sorted).and once).imp fun ⟨le, ne⟩ => lt_of_le_of_ne le ne

end StoreProof
