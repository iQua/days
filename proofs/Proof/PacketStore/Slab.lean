import Proof.PacketStore.Index

/-! # The slab

The slab keeps the packets in a `Vec` of slots with a free list of vacant slots, and finds
a packet's slot through the index. `SlabInv` is the invariant: the index holds, it has one
occupied bucket per packet, each occupied bucket names a full slot holding a packet with
the bucket's payload, no two buckets share a slot, and the vacant slots form a chain from
`free` with `slots.length = len + chain length ≤ 2^30`. Its map is `slabMap`. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The free list: `f` heads a chain of distinct vacant slots ending at `NO_SLOT`. -/
def Chain {V : Type} (slots : List (packet_store.Slot V)) : Nat → List Nat → Prop
  | f, [] => f = 4294967295
  | f, x :: L => f = x ∧ ∃ nxt : U32, slots[x]? = some (.Vacant nxt) ∧ Chain slots nxt.val L

/-- A full slot of the right payload. -/
def Holds {V : Type} (pid : V → U64) (slots : List (packet_store.Slot V))
    (b : packet_store.Bucket) : Prop :=
  ∃ v, slots[b.slot.val]? = some (.Full v) ∧ pid v = b.payload

structure SlabInv {V : Type} (pid : V → U64) (s : packet_store.Slab V) : Prop where
  index : Index s.buckets.val s.shift.val
  count : s.buckets.val.countP occb = s.len.val
  holds : ∀ j, j < s.buckets.val.length → occ (bat s.buckets.val j) →
    Holds pid s.slots.val (bat s.buckets.val j)
  inj : ∀ i j, i < s.buckets.val.length → j < s.buckets.val.length →
    occ (bat s.buckets.val i) → occ (bat s.buckets.val j) →
    (bat s.buckets.val i).slot = (bat s.buckets.val j).slot → i = j
  free : ∃ L, Chain s.slots.val s.free.val L ∧ L.Nodup ∧
    s.slots.val.length = s.len.val + L.length
  cap : s.slots.val.length ≤ 2 ^ 30

theorem occupied_iff (b : packet_store.Bucket) : occupied b = true ↔ occ b := by
  simp [occupied]

/-- With distinct payloads, the bucket `find?` returns is the occupied one holding `k`. -/
theorem find_bucket {B : List packet_store.Bucket} {shift : Nat} (I : Index B shift)
    (j : Nat) (hj : j < B.length) (oj : occ (bat B j)) :
    B.find? (fun b => occupied b && b.payload.val == (bat B j).payload.val) = some (bat B j) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [(occupied_iff _).mpr oj], j, hj, (bat_lt hj).symm, fun i hi => ?_⟩
  rw [Bool.not_eq_true']
  by_contra h
  simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
  have oi : occ (bat B i) := by rw [bat_lt (by omega)]; exact (occupied_iff _).mp h.1
  have := I.distinct i j (by omega) hj oi oj
    (by rw [bat_lt (by omega)]; exact UScalar.eq_of_val_eq h.2)
  omega

theorem find_none {B : List packet_store.Bucket} {k : Nat}
    (h : ∀ j, j < B.length → occ (bat B j) → (bat B j).payload.val ≠ k) :
    B.find? (fun b => occupied b && b.payload.val == k) = none := by
  rw [List.find?_eq_none]
  intro b mem hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact h j hj (by rw [bat_lt hj]; exact (occupied_iff _).mp hb.1) (by rw [bat_lt hj]; exact hb.2)

theorem slabMap_at {V : Type} {pid : V → U64} {s : packet_store.Slab V} (S : SlabInv pid s)
    (j : Nat) (hj : j < s.buckets.val.length) (oj : occ (bat s.buckets.val j)) :
    ∃ v, s.slots.val[(bat s.buckets.val j).slot.val]? = some (.Full v) ∧
      pid v = (bat s.buckets.val j).payload ∧
      slabMap s (bat s.buckets.val j).payload.val = some v := by
  obtain ⟨v, hv, pv⟩ := S.holds j hj oj
  refine ⟨v, hv, pv, ?_⟩
  simp only [slabMap, find_bucket S.index j hj oj, hv]

theorem slabMap_none {V : Type} {s : packet_store.Slab V} {k : Nat}
    (h : ∀ j, j < s.buckets.val.length → occ (bat s.buckets.val j) →
      (bat s.buckets.val j).payload.val ≠ k) :
    slabMap s k = none := by
  simp only [slabMap, find_none h]

/-- The lookup through the index. -/
theorem find_spec {V : Type} (s : packet_store.Slab V) (I : Index s.buckets.val s.shift.val)
    (p : U64) :
    ∃ o, packet_store.Slab.find s p = ok o ∧
      match o with
      | none => ∀ j, j < s.buckets.val.length → occ (bat s.buckets.val j) →
          (bat s.buckets.val j).payload ≠ p
      | some j => j.val < s.buckets.val.length ∧ occ (bat s.buckets.val j.val) ∧
          (bat s.buckets.val j.val).payload = p := by
  have n := I.pos
  obtain ⟨m, ms, mv⟩ := mask_spec s n
  obtain ⟨h, bo, hv⟩ := bucket_of_spec p s.shift I.shift_ge (by have := I.shift_le; omega)
  have hl : h.val < s.buckets.val.length := by rw [hv]; exact I.home _
  obtain ⟨o, run, spec⟩ := find_loop_spec s.buckets s.shift.val I p m mv 0 h (by omega)
    (by rw [hv, Nat.add_zero, Nat.mod_eq_of_lt (by rw [← hv]; exact hl)])
    (fun t' h' => by omega)
  exact ⟨o, by simp only [packet_store.Slab.find, ms, bo, bind_ok, run], spec⟩

/-- Absent from the index means absent from the map. -/
theorem absent_map {V : Type} {s : packet_store.Slab V} {p : U64}
    (h : ∀ j, j < s.buckets.val.length → occ (bat s.buckets.val j) →
      (bat s.buckets.val j).payload ≠ p) : slabMap s p.val = none :=
  slabMap_none fun j hj oj heq => h j hj oj (UScalar.eq_of_val_eq heq)

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem cast_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds; have b := bits32
  simp only [UScalarTy.Usize_numBits_eq]
  calc x.val < 2 ^ 32 := by simpa [U32.numBits] using this
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) b

/-- The slot a bucket names, as read by the extraction. -/
theorem slot_read {V : Type} {pid : V → U64} {s : packet_store.Slab V} (S : SlabInv pid s)
    (j : Usize) (hj : j.val < s.buckets.val.length) (oj : occ (bat s.buckets.val j.val)) :
    ∃ v, s.slots.val[(bat s.buckets.val j.val).slot.val]? = some (.Full v) ∧
      pid v = (bat s.buckets.val j.val).payload ∧
      slabMap s (bat s.buckets.val j.val).payload.val = some v ∧
      (bat s.buckets.val j.val).slot.val < s.slots.val.length := by
  obtain ⟨v, hv, pv, mv⟩ := slabMap_at S j.val hj oj
  exact ⟨v, hv, pv, mv, (List.getElem?_eq_some_iff.mp hv).1⟩

theorem slab_get {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (p : U64) : packet_store.Slab.get s p = ok (slabMap s p.val) := by
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.get
  rw [run]
  cases o with
  | none => simp [absent_map spec]
  | some j =>
    obtain ⟨hj, oj, pj⟩ := spec
    obtain ⟨v, hv, -, mv, sl⟩ := slot_read S j hj oj
    rw [pj] at mv
    have sl' : (UScalar.cast .Usize (bat s.buckets.val j.val).slot).val < s.slots.val.length := by
      rw [cast_u32]; exact sl
    have gv : s.slots.val[(UScalar.cast .Usize (bat s.buckets.val j.val).slot).val] = .Full v := by
      have := hv; rw [← cast_u32] at this; exact (List.getElem?_eq_some_iff.mp this).2
    simp only [vindex s.buckets j hj, ← bat_lt hj, bind_ok, lift, vindex s.slots _ sl', gv, mv]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem chain_vacant {V : Type} {slots : List (packet_store.Slot V)} :
    ∀ {f : Nat} {L : List Nat}, Chain slots f L → ∀ x ∈ L, ∃ nxt : U32,
      slots[x]? = some (.Vacant nxt)
  | _, [], _, x, hx => by simp at hx
  | _, y :: L, ⟨_, nxt, hy, rest⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨nxt, hy⟩
    · exact chain_vacant rest x hx

theorem chain_set {V : Type} {slots : List (packet_store.Slot V)} {y : Nat}
    {z : packet_store.Slot V} :
    ∀ {f : Nat} {L : List Nat}, Chain slots f L → y ∉ L → Chain (slots.set y z) f L
  | _, [], h, _ => h
  | _, x :: L, ⟨hf, nxt, hx, rest⟩, hy => by
    have xy : x ≠ y := fun h => hy (by rw [h]; exact List.mem_cons_self)
    refine ⟨hf, nxt, ?_, chain_set rest (fun h => hy (List.mem_cons_of_mem _ h))⟩
    rw [List.getElem?_set_ne (Ne.symm xy)]; exact hx

/-- Writing a full slot that no free slot names keeps the free list. -/
theorem free_set_full {V : Type} {pid : V → U64} {s : packet_store.Slab V} (S : SlabInv pid s)
    (y : Nat) (v : V) (hy : s.slots.val[y]? = some (.Full v)) (z : packet_store.Slot V) :
    ∃ L, Chain (s.slots.val.set y z) s.free.val L ∧ L.Nodup ∧
      (s.slots.val.set y z).length = s.len.val + L.length := by
  obtain ⟨L, ch, nd, len⟩ := S.free
  refine ⟨L, chain_set ch fun mem => ?_, nd, by rw [List.length_set, len]⟩
  obtain ⟨nxt, h⟩ := chain_vacant ch y mem
  rw [hy] at h; cases h

theorem slab_get_mut {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (p : U64) :
    ∃ back, packet_store.Slab.get_mut s p = ok (slabMap s p.val, back) ∧
      (slabMap s p.val = none → back none = s) ∧
      ∀ r, pid r = p → slabMap s p.val ≠ none →
        SlabInv pid (back (some r)) ∧ slabMap (back (some r)) = (slabMap s).put p.val r := by
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.get_mut
  rw [run]
  cases o with
  | none =>
    refine ⟨fun _ => s, by simp [absent_map spec], fun _ => rfl, fun r _ present => ?_⟩
    exact absurd (absent_map spec) present
  | some j =>
    obtain ⟨hj, oj, pj⟩ := spec
    obtain ⟨v, hv, pv, mv, sl⟩ := slot_read S j hj oj
    rw [pj] at mv
    have sl' : (UScalar.cast .Usize (bat s.buckets.val j.val).slot).val < s.slots.val.length := by
      rw [cast_u32]; exact sl
    have gv : s.slots.val[(UScalar.cast .Usize (bat s.buckets.val j.val).slot).val] = .Full v := by
      have := hv; rw [← cast_u32] at this; exact (List.getElem?_eq_some_iff.mp this).2
    refine ⟨fun o1 => { s with slots := (s.slots.set (UScalar.cast .Usize (bat s.buckets.val j.val).slot)
      (.Full (match o1 with | some t1 => t1 | _ => v))) }, ?_, ?_, ?_⟩
    · simp only [vindex s.buckets j hj, ← bat_lt hj, bind_ok, lift, vindex_mut s.slots _ sl', gv,
        mv]
      rfl
    · intro h; rw [mv] at h; cases h
    · intro r pr _
      set y := (bat s.buckets.val j.val).slot.val
      set ci := UScalar.cast .Usize (bat s.buckets.val j.val).slot
      set s' := { s with slots := (s.slots.set ci (.Full r)) }
      have sv : s'.slots.val = s.slots.val.set y (.Full r) := by
        simp [s', y, ci, alloc.vec.Vec.set_val_eq]
      have at_ : ∀ i, s'.slots.val[i]? = if y = i then some (.Full r) else s.slots.val[i]? := by
        intro i; rw [sv, List.getElem?_set]
        by_cases h : y = i
        · simp [h, (show i < s.slots.val.length by rw [← h]; exact sl)]
        · simp [h]
      have S' : SlabInv pid s' := by
        refine ⟨S.index, S.count, fun i hi oi => ?_, S.inj, ?_, ?_⟩
        · by_cases e : (bat s.buckets.val i).slot.val = y
          · have := S.inj i j.val hi hj oi oj (UScalar.eq_of_val_eq e)
            subst this
            exact ⟨r, by show s'.slots.val[_]? = _; rw [at_, ite_eq_left rfl], by rw [pr, pj]⟩
          · obtain ⟨w, hw, pw⟩ := S.holds i hi oi
            exact ⟨w, by show s'.slots.val[_]? = _; rw [at_, ite_eq_right (Ne.symm e)]; exact hw, pw⟩
        · show ∃ L, Chain s'.slots.val s.free.val L ∧ L.Nodup ∧ s'.slots.val.length = s.len.val + L.length
          rw [sv]; exact free_set_full S y v hv _
        · show s'.slots.val.length ≤ 2 ^ 30
          rw [sv, List.length_set]; exact S.cap
      refine ⟨S', map_ext fun q x => ?_⟩
      rw [put_some]
      by_cases ex : ∃ i, i < s.buckets.val.length ∧ occ (bat s.buckets.val i) ∧
          (bat s.buckets.val i).payload.val = q
      · obtain ⟨i, hi, oi, qi⟩ := ex
        obtain ⟨w', hw', -, mw'⟩ := slabMap_at S' i hi oi
        obtain ⟨w, hw, -, mw⟩ := slabMap_at S i hi oi
        rw [qi] at mw' mw
        rw [mw', mw]
        by_cases e : i = j.val
        · subst e
          have : q = p.val := by rw [← qi, pj]
          have hw'' := hw'; rw [at_, ite_eq_left rfl] at hw''
          cases hw''
          simp [this, eq_comm]
        · have ys : (bat s.buckets.val i).slot.val ≠ y := fun h =>
            e (S.inj i j.val hi hj oi oj (UScalar.eq_of_val_eq h))
          have hw'' := hw'; rw [at_, ite_eq_right (Ne.symm ys), hw] at hw''
          cases hw''
          have : q ≠ p.val := fun h => e (S.index.distinct i j.val hi hj oi oj
            (UScalar.eq_of_val_eq (by rw [qi, h, pj])))
          simp [this]
      · have none' : slabMap s' q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
        have none : slabMap s q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
        rw [none', none]
        have : q ≠ p.val := fun h => ex ⟨j.val, hj, oj, by rw [h, pj]⟩
        simp [this]

end StoreProof
