import Proof.PacketStore.Slab

/-! # The shipped packet store

`PacketStore<V>` is the association list while it holds at most `SMALL_LIMIT` packets and the
slab above that, until it empties. `StoreInv` is its invariant; `storeView` its map. Every
operation is the map's (`store_get`, `store_get_mut`, `store_insert`, `store_remove`), and the
shipped `Store` impl meets `StoreOps` (`packet_store_ops`), which discharges
`ShippedStoreIsMap`. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The store's map for any packet type, with its payload function. -/
def storeMap {V : Type} (pid : V → U64) : packet_store.PacketStore V → StoreSpec.Map V
  | .Small l => lookup pid l.val
  | .Large s => slabMap s

/-- The store's invariant. -/
def StoreInv {V : Type} (pid : V → U64) : packet_store.PacketStore V → Prop
  | .Small l => Distinct pid l.val ∧ l.val.length ≤ 16
  | .Large s => SlabInv pid s

/-- Room for one more payload. -/
def Room {V : Type} : packet_store.PacketStore V → Prop
  | .Small _ => True
  | .Large s => s.len.val < 2 ^ 30

/-- The number of stored packets. -/
def storeSize {V : Type} : packet_store.PacketStore V → Nat
  | .Small l => l.val.length
  | .Large s => s.len.val

theorem storeView_eq (t : packet_store.PacketStore scalar.ResidentPacket) :
    storeView t = storeMap payloadOf t := by cases t <;> rfl

theorem storeRoom_eq (t : packet_store.PacketStore scalar.ResidentPacket) :
    storeRoom t ↔ Room t := by cases t <;> rfl

/-- The new slab is an empty map. -/
theorem slab_new {V : Type} (pid : V → U64) :
    ∃ s, packet_store.Slab.new V = ok s ∧ SlabInv pid s ∧ slabMap s = StoreSpec.Map.empty ∧
      s.len.val = 0 := by
  obtain ⟨v, fe, vv⟩ := Protocols.success (alloc.vec.from_elem_global_spec
    packet_store.Bucket.Insts.CoreCloneClone packet_store.EMPTY_BUCKET
    packet_store.FIRST_BUCKETS rfl)
  have emp : ∀ j, ¬ occ (bat v.val j) := fun j => by rw [vv.1, bat_replicate]; exact empty_bucket
  have fb : packet_store.FIRST_BUCKETS.val = 64 := by simp [packet_store.FIRST_BUCKETS]
  have fs : packet_store.FIRST_SHIFT.val = 58 := by simp [packet_store.FIRST_SHIFT]
  have cnt : v.val.countP occb = 0 := by
    rw [List.countP_eq_zero]
    intro a ha; rw [vv.1] at ha; rw [List.eq_of_mem_replicate ha]
    have := empty_bucket; unfold occb; simp only [occ, not_not] at this; simp [this]
  have vl : v.val.length = 64 := by
    have := vv.2; simp only [alloc.vec.Vec.length] at this; omega
  have I : Index v.val packet_store.FIRST_SHIFT.val := by
    refine ⟨by rw [vl, fs]; norm_num, by rw [fs], by rw [fs]; norm_num, fun i _ _ _ oi => absurd oi (emp i),
      fun j _ oj => absurd oj (emp j), by rw [cnt]; omega⟩
  refine ⟨⟨v, packet_store.FIRST_SHIFT, 0#usize, alloc.vec.Vec.new _, packet_store.NO_SLOT⟩,
    by simp [packet_store.Slab.new, fe], ⟨I, by simp [cnt], fun j _ oj => absurd oj (emp j),
      fun i _ _ _ oi => absurd oi (emp i), ⟨[], by simp [Chain, no_slot_val], List.nodup_nil,
        by simp⟩, by simp⟩, funext fun k => slabMap_none fun j _ oj => absurd oj (emp j),
    by simp⟩

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem distinct_take {V : Type} {pid : V → U64} {l : List V} (d : Distinct pid l) (k : Nat) :
    Distinct pid (l.take k) := by
  unfold Distinct at *
  rw [List.map_take]
  exact d.sublist (List.take_sublist _ _)

/-- Promotion: the list's packets go into the new slab in list order. -/
theorem insert_loop_spec {V : Type} (R : packet_store.Resident V) (pid : V → U64)
    (hR : Reads R pid) (l : alloc.vec.Vec V) (dl : Distinct pid l.val) (hl : l.val.length ≤ 16)
    (slab : packet_store.Slab V) (S : SlabInv pid slab) (k : Usize) (hk : k.val ≤ l.val.length)
    (hm : slabMap slab = lookup pid (l.val.take k.val)) (hlen : slab.len.val = k.val) :
    ∃ s', packet_store.PacketStore.insert_loop R l slab k = ok s' ∧ SlabInv pid s' ∧
      slabMap s' = lookup pid l.val ∧ s'.len.val = l.val.length := by
  rw [packet_store.PacketStore.insert_loop.eq_def]
  simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  split
  case isFalse h =>
    have : k.val = l.val.length := by omega
    exact ⟨slab, rfl, S, by rw [hm, this, List.take_length], by rw [hlen, this]⟩
  case isTrue h =>
    simp only [vindex l k h, bind_ok, hR (l.val[k.val])]
    have absent : slabMap slab (pid l.val[k.val]).val = none := by
      rw [hm]
      apply lookup_none
      intro x hx heq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take] at hi
      rw [List.getElem_take] at heq
      have := (List.Nodup.getElem_inj_iff dl (i := i) (j := k.val) (hi := by simp; omega)
        (hj := by simp; omega)).mp (by simpa using heq)
      omega
    obtain ⟨s1, ins, S1, m1, l1⟩ := slab_insert slab S (pid l.val[k.val]) l.val[k.val] rfl
      (fun _ => by rw [hlen]; omega)
    obtain ⟨k1, add, kv⟩ := succ_usize k (by scalar_tac)
    have m1' : slabMap s1 = lookup pid (l.val.take k1.val) := by
      rw [m1, kv, List.take_add_one, List.getElem?_eq_getElem h, hm]
      obtain ⟨-, look⟩ := lookup_push (distinct_take dl k.val) (v := l.val[k.val]) (by rw [← hm]; exact absent)
      rw [Option.toList_some, look]
    obtain ⟨s', run, S', m', l'⟩ := insert_loop_spec R pid hR l dl hl s1 S1 k1 (by omega) m1'
      (by rw [l1, absent, kv, hlen]; simp)
    refine ⟨s', ?_, S', m', l'⟩
    simp only [ins, add, bind_ok]
    exact run
termination_by l.val.length - k.val

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} (R : packet_store.Resident V) (C : core.marker.Copy V) (pid : V → U64)

theorem slabMap_key {s : packet_store.Slab V} (S : SlabInv pid s) {k : Nat} {v : V}
    (h : slabMap s k = some v) : (pid v).val = k := by
  unfold slabMap at h
  split at h
  · next b hb =>
    split at h
    · next v' hv' =>
      cases h
      have mem := List.mem_of_find?_eq_some hb
      have pb := List.find?_some hb
      simp only [Bool.and_eq_true, beq_iff_eq] at pb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
      obtain ⟨w, hw, pw⟩ := S.holds j hj (by rw [bat_lt hj]; exact (occupied_iff _).mp pb.1)
      rw [bat_lt hj] at hw pw
      rw [hv'] at hw; cases hw
      rw [pw, pb.2]
    · cases h
  · cases h

theorem slabMap_empty {s : packet_store.Slab V} (S : SlabInv pid s) (h : s.len.val = 0) :
    slabMap s = StoreSpec.Map.empty := by
  funext k
  apply slabMap_none
  intro j hj oj
  have := S.count; rw [h] at this
  have := List.countP_eq_zero.mp this (bat s.buckets.val j) (by rw [bat_lt hj]; exact List.getElem_mem _)
  exact absurd ((occb_iff _).mpr oj) (by simpa using this)

theorem store_get (hR : Reads R pid) (t : packet_store.PacketStore V) (I : StoreInv pid t)
    (p : event.PayloadId) :
    packet_store.PacketStore.get R C t p = ok (storeMap pid t p.val) := by
  cases t with
  | Small l => exact assoc_get R C pid hR l p
  | Large s => exact slab_get s I p

theorem store_get_mut (hR : Reads R pid) (t : packet_store.PacketStore V) (I : StoreInv pid t)
    (p : event.PayloadId) :
    ∃ back, packet_store.PacketStore.get_mut R C t p = ok (storeMap pid t p.val, back) ∧
      (storeMap pid t p.val = none → back none = t) ∧
      ∀ r, pid r = p → storeMap pid t p.val ≠ none →
        StoreInv pid (back (some r)) ∧ storeMap pid (back (some r)) = (storeMap pid t).put p.val r ∧
        storeSize (back (some r)) = storeSize t := by
  cases t with
  | Small l =>
    obtain ⟨back, run, none_back, some_back⟩ := assoc_get_mut R C pid hR l p I.1
    refine ⟨fun o => .Small (back o), by simp [packet_store.PacketStore.get_mut, run, storeMap],
      fun _ => by simp [none_back], fun r hr present => ?_⟩
    obtain ⟨d', len', look⟩ := some_back r hr present
    exact ⟨⟨d', by rw [len']; exact I.2⟩, look, len'⟩
  | Large s =>
    obtain ⟨back, run, none_back, blen, some_back⟩ := slab_get_mut s I p
    refine ⟨fun o => .Large (back o), by simp [packet_store.PacketStore.get_mut, run, storeMap],
      fun h => by simp [none_back h], fun r hr present => ?_⟩
    obtain ⟨i', m'⟩ := some_back r hr present
    exact ⟨i', m', by simp [storeSize, blen]⟩

theorem store_remove (hR : Reads R pid) (t : packet_store.PacketStore V) (I : StoreInv pid t)
    (p : event.PayloadId) :
    ∃ t', packet_store.PacketStore.remove R C t p = ok (storeMap pid t p.val, t') ∧
      StoreInv pid t' ∧ storeMap pid t' = (storeMap pid t).erase p.val ∧
      storeSize t' ≤ storeSize t := by
  cases t with
  | Small l =>
    obtain ⟨l', run, d', look, len'⟩ := assoc_remove R C pid hR l p I.1
    exact ⟨.Small l', by simp [packet_store.PacketStore.remove, run, storeMap],
      ⟨d', by have := I.2; omega⟩, look, by simp only [storeSize]; omega⟩
  | Large s =>
    obtain ⟨s', run, S', m', l'⟩ := slab_remove s I p
    by_cases z : s'.len.val = 0
    · refine ⟨.Small (alloc.vec.Vec.new V), ?_, ⟨by simp [Distinct], by simp⟩, ?_, ?_⟩
      · have : s'.len = 0#usize := UScalar.eq_of_val_eq (by rw [z]; rfl)
        simp [packet_store.PacketStore.remove, run, storeMap, this]
      · rw [show storeMap pid (.Large s) = slabMap s from rfl, ← m', slabMap_empty pid S' z]
        funext k; simp [storeMap, lookup, StoreSpec.Map.empty]
      · simp [storeSize]
    · have : ¬ s'.len = 0#usize := fun h => z (by rw [h]; rfl)
      exact ⟨.Large s', by simp [packet_store.PacketStore.remove, run, storeMap, this], S', m',
        by simp only [storeSize]; omega⟩

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} (R : packet_store.Resident V) (C : core.marker.Copy V) (pid : V → U64)

theorem small_limit : packet_store.SMALL_LIMIT.val = 16 := by simp [packet_store.SMALL_LIMIT]

theorem store_insert (hR : Reads R pid) (t : packet_store.PacketStore V) (I : StoreInv pid t)
    (v : V) (room : storeMap pid t (pid v).val = none → Room t) :
    ∃ t', packet_store.PacketStore.insert R C t v = ok (storeMap pid t (pid v).val, t') ∧
      StoreInv pid t' ∧ storeMap pid t' = (storeMap pid t).put (pid v).val v ∧
      storeSize t' ≤ storeSize t + 1 := by
  cases t with
  | Large s =>
    obtain ⟨s', run, S', m', l'⟩ := slab_insert s I (pid v) v rfl room
    exact ⟨.Large s', by simp [packet_store.PacketStore.insert, hR v, run, storeMap], S', m',
      by simp only [storeSize, l']; split <;> omega⟩
  | Small l =>
    obtain ⟨d, hl⟩ := I
    by_cases lt : l.val.length < 16
    · obtain ⟨l', run, d', look, len'⟩ := assoc_insert R C pid hR l v d (fun _ => by scalar_tac)
      have c : alloc.vec.Vec.len l < packet_store.SMALL_LIMIT := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, small_limit]; exact lt
      refine ⟨.Small l', by simp [packet_store.PacketStore.insert, hR v, c, run, storeMap],
        ⟨d', by rw [len']; split <;> omega⟩, look, by simp only [storeSize, len']; split <;> omega⟩
    · have c : ¬ alloc.vec.Vec.len l < packet_store.SMALL_LIMIT := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, small_limit]; exact lt
      obtain ⟨back, gm, none_back, some_back⟩ := assoc_get_mut R C pid hR l (pid v) d
      cases hv : lookup pid l.val (pid v).val with
      | some old =>
        obtain ⟨d', len', look⟩ := some_back v rfl (by simp [hv])
        refine ⟨.Small (back (some v)), ?_, ⟨d', by rw [len']; exact hl⟩, look,
          by simp only [storeSize, len']; omega⟩
        simp [packet_store.PacketStore.insert, hR v, c, gm, hv, storeMap, core.mem.replace]
      | none =>
        have l16 : l.val.length = 16 := by omega
        obtain ⟨s0, new, S0, m0, len0⟩ := slab_new pid (V := V)
        obtain ⟨s1, loop, S1, m1, len1⟩ := insert_loop_spec R pid hR l d (by omega) s0 S0 0#usize
          (by simp) (by rw [m0]; funext k; simp [lookup, StoreSpec.Map.empty]) (by rw [len0]; rfl)
        have absent : slabMap s1 (pid v).val = none := by rw [m1]; exact hv
        obtain ⟨s2, ins, S2, m2, l2⟩ := slab_insert s1 S1 (pid v) v rfl
          (fun _ => by rw [len1, l16]; norm_num)
        refine ⟨.Large s2, ?_, S2, by simp only [storeMap]; rw [m2, m1],
          by simp only [storeSize, l2, len1, absent]; simp [l16]⟩
        simp [packet_store.PacketStore.insert, hR v, c, gm, hv, new, none_back, loop, ins, absent,
          storeMap]

/-- **A returned insertion had room**, for the shipped `insert` on every packet type: the
premise `room` of `store_insert`. -/
theorem store_insert_room (hR : Reads R pid) (t : packet_store.PacketStore V)
    (I : StoreInv pid t) (v : V) {r : Option V × packet_store.PacketStore V}
    (ran : packet_store.PacketStore.insert R C t v = ok r) :
    storeMap pid t (pid v).val = none → Room t := by
  intro absent
  cases t with
  | Small l => trivial
  | Large s =>
    simp only [packet_store.PacketStore.insert, hR v, bind_ok] at ran
    obtain ⟨_, call, -⟩ := returned ran
    exact slab_insert_room s I (pid v) v call absent

theorem store_contains (hR : Reads R pid) (t : packet_store.PacketStore V) (I : StoreInv pid t)
    (p : event.PayloadId) :
    packet_store.PacketStore.contains_key R C t p = ok (storeMap pid t p.val).isSome := by
  simp [packet_store.PacketStore.contains_key, store_get R C pid hR t I p]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The shipped store is a finite map by payload (`ShippedStoreIsMap`). -/
theorem packet_store_ops :
    StoreOps shippedStore storeView (StoreInv payloadOf) storeRoom where
  keys t it k r h := by
    rw [storeView_eq] at h
    cases t with
    | Small l => exact (lookup_some h).2
    | Large s => exact slabMap_key payloadOf it h
  contains t id it := by
    rw [storeView_eq]
    exact store_contains residentInst copyInst payloadOf reads t it id
  get_mut t id it := by
    rw [storeView_eq]
    obtain ⟨back, run, nb, sb⟩ := store_get_mut residentInst copyInst payloadOf reads t it id
    refine ⟨back, run, nb, fun r hr present => ?_⟩
    simp only [storeView_eq]
    exact (sb r hr present).imp_right And.left
  remove t id it := by
    obtain ⟨t', run, it', m', -⟩ := store_remove residentInst copyInst payloadOf reads t it id
    exact ⟨t', by rw [storeView_eq]; exact run, it', by rw [storeView_eq, storeView_eq]; exact m'⟩
  insert t r it room := by
    obtain ⟨t', run, it', m', -⟩ := store_insert residentInst copyInst payloadOf reads t it r
      (fun h => (storeRoom_eq t).mp (room (by rw [storeView_eq]; exact h)))
    exact ⟨t', by rw [storeView_eq]; exact run, it', by rw [storeView_eq, storeView_eq]; exact m'⟩

/-- `ShippedStoreIsMap` holds. -/
theorem shipped_store_is_map : ShippedStoreIsMap :=
  ⟨StoreInv payloadOf, ⟨by simp [Distinct], by simp⟩, packet_store_ops⟩

end StoreProof
