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
      (slabMap s p.val = none → back none = s) ∧ (∀ o, (back o).len = s.len) ∧
      ∀ r, pid r = p → slabMap s p.val ≠ none →
        SlabInv pid (back (some r)) ∧ slabMap (back (some r)) = (slabMap s).put p.val r := by
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.get_mut
  rw [run]
  cases o with
  | none =>
    refine ⟨fun _ => s, by simp [absent_map spec], fun _ => rfl, fun _ => rfl, fun r _ present => ?_⟩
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
      (.Full (match o1 with | some t1 => t1 | _ => v))) }, ?_, ?_, fun _ => rfl, ?_⟩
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

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The map depends on the occupied buckets as a set and on the slots. -/
theorem slabMap_congr {V : Type} {pid : V → U64} {s t : packet_store.Slab V}
    (S : SlabInv pid s) (T : SlabInv pid t) (slots : t.slots = s.slots)
    (has : ∀ x, HasB t.buckets.val x ↔ HasB s.buckets.val x) : slabMap t = slabMap s := by
  funext q
  by_cases ex : ∃ i, i < s.buckets.val.length ∧ occ (bat s.buckets.val i) ∧
      (bat s.buckets.val i).payload.val = q
  · obtain ⟨i, hi, oi, qi⟩ := ex
    obtain ⟨i', hi', oi', ei'⟩ := (has (bat s.buckets.val i)).mpr ⟨i, hi, oi, rfl⟩
    obtain ⟨w, hw, -, mw⟩ := slabMap_at S i hi oi
    obtain ⟨w', hw', -, mw'⟩ := slabMap_at T i' hi' oi'
    rw [ei'] at hw' mw'
    rw [qi] at mw mw'
    rw [mw, mw']
    rw [slots, hw] at hw'
    cases hw'; rfl
  · have n1 : slabMap s q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
    have n2 : slabMap t q = none := slabMap_none fun i hi oi h => by
      obtain ⟨i', hi', oi', ei'⟩ := (has (bat t.buckets.val i)).mp ⟨i, hi, oi, rfl⟩
      exact ex ⟨i', hi', oi', by rw [ei', h]⟩
    rw [n1, n2]

/-- Writing a packet of the same payload into the slot of an occupied bucket. -/
theorem slab_write {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (j : Nat) (hj : j < s.buckets.val.length) (oj : occ (bat s.buckets.val j)) (r : V)
    (pr : pid r = (bat s.buckets.val j).payload) (ci : Usize)
    (hci : ci.val = (bat s.buckets.val j).slot.val) :
    SlabInv pid { s with slots := s.slots.set ci (.Full r) } ∧
    slabMap { s with slots := s.slots.set ci (.Full r) } =
      (slabMap s).put (bat s.buckets.val j).payload.val r := by
  obtain ⟨v, hv, pv, mv⟩ := slabMap_at S j hj oj
  set y := (bat s.buckets.val j).slot.val
  have sl : y < s.slots.val.length := (List.getElem?_eq_some_iff.mp hv).1
  set s' := { s with slots := s.slots.set ci (.Full r) }
  have sv : s'.slots.val = s.slots.val.set y (.Full r) := by
    simp [s', alloc.vec.Vec.set_val_eq, hci, y]
  have at_ : ∀ i, s'.slots.val[i]? = if y = i then some (.Full r) else s.slots.val[i]? := by
    intro i; rw [sv, List.getElem?_set]
    by_cases h : y = i
    · simp [h, (show i < s.slots.val.length by rw [← h]; exact sl)]
    · simp [h]
  have S' : SlabInv pid s' := by
    refine ⟨S.index, S.count, fun i hi oi => ?_, S.inj, ?_, ?_⟩
    · by_cases e : (bat s.buckets.val i).slot.val = y
      · have := S.inj i j hi hj oi oj (UScalar.eq_of_val_eq e)
        subst this
        exact ⟨r, by show s'.slots.val[_]? = _; rw [at_, ite_eq_left rfl], pr⟩
      · obtain ⟨w, hw, pw⟩ := S.holds i hi oi
        exact ⟨w, by show s'.slots.val[_]? = _; rw [at_, ite_eq_right (Ne.symm e)]; exact hw, pw⟩
    · show ∃ L, Chain s'.slots.val s.free.val L ∧ L.Nodup ∧
        s'.slots.val.length = s.len.val + L.length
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
    by_cases e : i = j
    · subst e
      have hw'' := hw'; rw [at_, ite_eq_left rfl] at hw''
      cases hw''
      simp [← qi, eq_comm]
    · have ys : (bat s.buckets.val i).slot.val ≠ y := fun h =>
        e (S.inj i j hi hj oi oj (UScalar.eq_of_val_eq h))
      have hw'' := hw'; rw [at_, ite_eq_right (Ne.symm ys), hw] at hw''
      cases hw''
      have : q ≠ (bat s.buckets.val j).payload.val := fun h => e (S.index.distinct i j hi hj oi oj
        (UScalar.eq_of_val_eq (by rw [qi, h])))
      simp [this]
  · have none' : slabMap s' q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
    have none : slabMap s q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
    rw [none', none]
    have : q ≠ (bat s.buckets.val j).payload.val := fun h => ex ⟨j, hj, oj, h.symm⟩
    simp [this]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem no_slot_val : packet_store.NO_SLOT.val = 4294967295 := by
  simp [packet_store.NO_SLOT, U32.rMax]

theorem chain_mem_lt {V : Type} {slots : List (packet_store.Slot V)} {f : Nat} {L : List Nat}
    (ch : Chain slots f L) : ∀ x ∈ L, x < slots.length := fun x hx => by
  obtain ⟨nxt, h⟩ := chain_vacant ch x hx
  exact (List.getElem?_eq_some_iff.mp h).1

theorem chain_head {V : Type} {slots : List (packet_store.Slot V)} {f : Nat} {L : List Nat}
    (ch : Chain slots f L) :
    (f = 4294967295 ∧ L = []) ∨ (∃ L', L = f :: L' ∧ f < slots.length ∧
      ∃ nxt : U32, slots[f]? = some (.Vacant nxt) ∧ Chain slots nxt.val L') := by
  cases L with
  | nil => exact Or.inl ⟨ch, rfl⟩
  | cons x L =>
    obtain ⟨hf, nxt, hx, rest⟩ := ch
    subst hf
    exact Or.inr ⟨L, rfl, (List.getElem?_eq_some_iff.mp hx).1, nxt, hx, rest⟩

/-- Growth keeps the slab invariant and the map. -/
theorem slab_grow {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (small : 34 ≤ s.shift.val) :
    ∃ N sh, packet_store.Slab.grow s = ok { s with buckets := N, shift := sh } ∧
      SlabInv pid { s with buckets := N, shift := sh } ∧
      N.val.length = 2 * s.buckets.val.length ∧
      ∀ x, HasB N.val x ↔ HasB s.buckets.val x := by
  obtain ⟨N, sh, run, shv, IN, lN, cN, hN⟩ := grow_spec s S.index small
  refine ⟨N, sh, run, ⟨IN, by rw [cN]; exact S.count, fun i hi oi => ?_, fun i j hi hj oi oj e => ?_,
    S.free, S.cap⟩, lN, hN⟩
  · obtain ⟨i', hi', oi', ei'⟩ := (hN (bat N.val i)).mp ⟨i, hi, oi, rfl⟩
    rw [← ei']; exact S.holds i' hi' oi'
  · obtain ⟨i', hi', oi', ei'⟩ := (hN (bat N.val i)).mp ⟨i, hi, oi, rfl⟩
    obtain ⟨j', hj', oj', ej'⟩ := (hN (bat N.val j)).mp ⟨j, hj, oj, rfl⟩
    have := S.inj i' j' hi' hj' oi' oj' (by rw [ei', ej', e])
    subst this
    exact IN.distinct i j hi hj oi oj (by rw [← ei', ← ej'])

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- A new payload with its packet in slot `y`: placing the bucket and counting the packet keep
the invariant and add the payload to the map. -/
theorem slab_add {V : Type} {pid : V → U64} (s1 : packet_store.Slab V) (S1 : SlabInv pid s1)
    (p : U64) (v : V) (pv : pid v = p)
    (absent : ∀ j, j < s1.buckets.val.length → occ (bat s1.buckets.val j) →
      (bat s1.buckets.val j).payload ≠ p)
    (fits : 2 * (s1.buckets.val.countP occb + 1) ≤ s1.buckets.val.length)
    (slots' : alloc.vec.Vec (packet_store.Slot V)) (free' y : U32) (hy : y.val < 2 ^ 30)
    (a : slots'.val[y.val]? = some (.Full v))
    (b : ∀ i, i ≠ y.val → slots'.val[i]? = s1.slots.val[i]?)
    (c : ∀ j, j < s1.buckets.val.length → occ (bat s1.buckets.val j) →
      (bat s1.buckets.val j).slot.val ≠ y.val)
    (d : ∃ L, Chain slots'.val free'.val L ∧ L.Nodup ∧
      slots'.val.length = s1.len.val + 1 + L.length)
    (e : slots'.val.length ≤ 2 ^ 30) :
    ∃ s2 : packet_store.Slab V,
      (do
        let self2 ← packet_store.Slab.place { s1 with slots := slots', free := free' } p y
        let i ← self2.len + 1#usize
        ok ((none : Option V), { self2 with len := i })) = ok (none, s2) ∧
      SlabInv pid s2 ∧ slabMap s2 = (slabMap s1).put p.val v ∧ s2.len.val = s1.len.val + 1 := by
  have oy : y.val ≠ 4294967295 := by omega
  obtain ⟨B', pl, IB, lB, cB, hB⟩ := place_spec { s1 with slots := slots', free := free' } p y
    S1.index oy absent fits
  have lenb : s1.len.val + 1 ≤ Usize.max := by
    have := S1.count; have := S1.index.big
    have : s1.buckets.val.countP occb ≤ s1.buckets.val.length := List.countP_le_length
    scalar_tac
  obtain ⟨l1, add, lv⟩ := succ_usize s1.len lenb
  set s2 : packet_store.Slab V :=
    { s1 with slots := slots', free := free', buckets := B', len := l1 }
  have new : ∀ i, i < B'.val.length → occ (bat B'.val i) →
      bat B'.val i = ⟨p, y⟩ ∨ HasB s1.buckets.val (bat B'.val i) := by
    intro i hi oi
    rcases (hB (bat B'.val i)).mp ⟨i, hi, oi, rfl⟩ with h | h
    · exact Or.inr h
    · exact Or.inl h
  have S2 : SlabInv pid s2 := by
    refine ⟨IB, by rw [cB, S1.count, lv], fun i hi oi => ?_, fun i j hi hj oi oj ex => ?_,
      d.imp fun L ⟨ch, nd, len⟩ => ⟨ch, nd, by rw [len, lv]⟩, e⟩
    · rcases new i hi oi with h | ⟨i', hi', oi', ei'⟩
      · rw [h]; exact ⟨v, a, pv⟩
      · obtain ⟨w, hw, pw⟩ := S1.holds i' hi' oi'
        refine ⟨w, ?_, by rw [← ei']; exact pw⟩
        show slots'.val[_]? = _
        rw [← ei', b _ (c i' hi' oi')]; exact hw
    · have same : bat B'.val i = bat B'.val j := by
        rcases new i hi oi with h1 | ⟨i', hi', oi', ei'⟩ <;>
          rcases new j hj oj with h2 | ⟨j', hj', oj', ej'⟩
        · rw [h1, h2]
        · exfalso; apply c j' hj' oj'; rw [ej', ← ex, h1]
        · exfalso; apply c i' hi' oi'; rw [ei', ex, h2]
        · have := S1.inj i' j' hi' hj' oi' oj' (by rw [ei', ej', ex])
          subst this; rw [← ei', ← ej']
      exact IB.distinct i j hi hj oi oj (by rw [same])
  refine ⟨s2, by simp [pl, add]; rfl, S2, map_ext fun q x => ?_, lv⟩
  rw [put_some]
  by_cases ex : ∃ i, i < B'.val.length ∧ occ (bat B'.val i) ∧ (bat B'.val i).payload.val = q
  · obtain ⟨i, hi, oi, qi⟩ := ex
    obtain ⟨w, hw, -, mw⟩ := slabMap_at S2 i hi oi
    rw [qi] at mw; rw [mw]
    rcases new i hi oi with h | ⟨i', hi', oi', ei'⟩
    · have hw' := hw; rw [h] at hw' qi
      rw [show (⟨p, y⟩ : packet_store.Bucket).slot.val = y.val from rfl] at hw'
      have : slots'.val[y.val]? = some (.Full w) := hw'
      rw [a] at this; cases this
      simp [← qi, eq_comm]
    · obtain ⟨w', hw', -, mw'⟩ := slabMap_at S1 i' hi' oi'
      rw [ei', qi] at mw'
      have hw'' : slots'.val[(bat B'.val i).slot.val]? = some (.Full w) := hw
      rw [← ei', b _ (c i' hi' oi'), hw'] at hw''
      cases hw''
      have : q ≠ p.val := fun h => absent i' hi' oi' (UScalar.eq_of_val_eq (by rw [ei', qi, h]))
      simp [this, mw']
  · have n2 : slabMap s2 q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
    have n1 : slabMap s1 q = none := slabMap_none fun i hi oi h => by
      obtain ⟨i', hi', oi', ei'⟩ := (hB (bat s1.buckets.val i)).mpr (Or.inl ⟨i, hi, oi, rfl⟩)
      exact ex ⟨i', hi', oi', by rw [ei', h]⟩
    have : q ≠ p.val := fun h => by
      obtain ⟨i', hi', oi', ei'⟩ := (hB ⟨p, y⟩).mpr (Or.inr rfl)
      exact ex ⟨i', hi', oi', by rw [ei', h]⟩
    rw [n1, n2]; simp [this]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- `insert` stores a packet under its payload: it replaces the packet of a present payload,
and gives a new payload a slot (reused from the free list, or pushed) and a bucket, growing
the index first when it would pass half full. -/
theorem slab_insert {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (p : U64) (v : V) (pv : pid v = p) (room : slabMap s p.val = none → s.len.val < 2 ^ 30) :
    ∃ s', packet_store.Slab.insert s p v = ok (slabMap s p.val, s') ∧ SlabInv pid s' ∧
      slabMap s' = (slabMap s).put p.val v ∧
      s'.len.val = s.len.val + (if slabMap s p.val = none then 1 else 0) := by
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.insert
  rw [run]
  cases o with
  | some j =>
    obtain ⟨hj, oj, pj⟩ := spec
    obtain ⟨w, hw, -, mw, sl⟩ := slot_read S j hj oj
    rw [pj] at mw
    have sl' : (UScalar.cast .Usize (bat s.buckets.val j.val).slot).val < s.slots.val.length := by
      rw [cast_u32]; exact sl
    have gv : s.slots.val[(UScalar.cast .Usize (bat s.buckets.val j.val).slot).val] = .Full w := by
      have := hw; rw [← cast_u32] at this; exact (List.getElem?_eq_some_iff.mp this).2
    obtain ⟨S', m'⟩ := slab_write s S j.val hj oj v (by rw [pv, pj])
      (UScalar.cast .Usize (bat s.buckets.val j.val).slot) (cast_u32 _)
    refine ⟨_, ?_, S', by rw [m', pj], by simp [mw]⟩
    simp only [vindex s.buckets j hj, ← bat_lt hj, bind_ok, lift, vindex_mut s.slots _ sl', gv,
      core.mem.replace, mw]
    rfl
  | none =>
    have absent := absent_map spec
    have lt := room absent
    have big := S.index.big
    have cnt := S.count
    have half := S.index.half
    obtain ⟨l1, add1, l1v⟩ := succ_usize s.len (by scalar_tac)
    obtain ⟨l2, mul2, l2v⟩ := Protocols.success
      (Usize.mul_spec (x := l1) (y := 2#usize) (by simp; scalar_tac))
    have l2v' : l2.val = (s.len.val + 1) * 2 := by simp at l2v; omega
    -- The index after the optional growth.
    obtain ⟨s1, prep, S1, sl1, len1, fr1, has1, fits1⟩ : ∃ s1 : packet_store.Slab V,
        (if l2 > alloc.vec.Vec.len s.buckets then packet_store.Slab.grow s else ok s) = ok s1 ∧
        SlabInv pid s1 ∧ s1.slots = s.slots ∧ s1.len = s.len ∧ s1.free = s.free ∧
        (∀ x, HasB s1.buckets.val x ↔ HasB s.buckets.val x) ∧
        2 * (s1.buckets.val.countP occb + 1) ≤ s1.buckets.val.length := by
      by_cases g : l2 > alloc.vec.Vec.len s.buckets
      · have small : 34 ≤ s.shift.val := by
          have k := S.index.size
          rw [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, l2v'] at g
          simp only [alloc.vec.Vec.length] at g
          by_contra c
          have : 2 ^ 31 ≤ s.buckets.val.length := by
            rw [k]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨N, sh, gr, SN, lN, hN⟩ := slab_grow s S small
        refine ⟨_, by rw [ite_eq_left g]; exact gr, SN, rfl, rfl, rfl, hN, ?_⟩
        rw [SN.count, lN]; simp only; omega
      · refine ⟨s, by rw [ite_eq_right g], S, rfl, rfl, rfl, fun _ => Iff.rfl, ?_⟩
        rw [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, l2v'] at g
        simp only [alloc.vec.Vec.length] at g
        rw [cnt]; omega
    have absent1 : ∀ j, j < s1.buckets.val.length → occ (bat s1.buckets.val j) →
        (bat s1.buckets.val j).payload ≠ p := by
      intro j hj oj e
      obtain ⟨i, hi, oi, ei⟩ := (has1 (bat s1.buckets.val j)).mp ⟨j, hj, oj, rfl⟩
      exact spec i hi oi (by rw [ei, e])
    have m1 : slabMap s1 = slabMap s := slabMap_congr S S1 sl1 has1
    obtain ⟨L, ch, nd, slen⟩ := S1.free
    rw [len1] at slen
    have cap1 := S1.cap
    simp only [add1, mul2, bind_ok, lift, prep]
    rcases chain_head ch with ⟨f0, rfl⟩ | ⟨L', rfl, flt, nxt, hf, rest⟩
    · -- No free slot: push a new one.
      have fN : s1.free = packet_store.NO_SLOT := UScalar.eq_of_val_eq (by rw [f0, no_slot_val])
      have sl : s1.slots.val.length = s.len.val := by simpa using slen
      obtain ⟨v1, push, vv⟩ := Protocols.success
        (alloc.vec.Vec.push_spec s1.slots (.Full v) (by scalar_tac))
      have slotv : (UScalar.cast .U32 (alloc.vec.Vec.len s1.slots)).val = s.len.val := by
        rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
        simp only [UScalarTy.U32_numBits_eq, alloc.vec.Vec.length, sl]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨s2, step, S2, m2, l2'⟩ := slab_add s1 S1 p v pv absent1 fits1 v1 s1.free
        (UScalar.cast .U32 (alloc.vec.Vec.len s1.slots)) (by omega)
        (by rw [vv, slotv, ← sl]; simp)
        (fun i hi => by
          rw [slotv, ← sl] at hi
          rw [vv]
          rcases Nat.lt_or_ge i s1.slots.val.length with h | h
          · exact List.getElem?_append_left h
          · rw [List.getElem?_append_right h, List.getElem?_eq_none (l := s1.slots.val) h]
            simp; omega)
        (fun j hj oj e => by
          obtain ⟨w, hw, -⟩ := S1.holds j hj oj
          have := (List.getElem?_eq_some_iff.mp hw).1
          rw [e, slotv] at this; omega)
        ⟨[], by simp only [Chain]; exact f0, List.nodup_nil, by
          have := congrArg UScalar.val len1; rw [vv]; simp [sl]; omega⟩
        (by rw [vv]; simp; omega)
      refine ⟨s2, ?_, S2, by rw [m2, m1], by have := congrArg UScalar.val len1; rw [l2']; simp [absent]; omega⟩
      rw [fN] at step
      simp only [absent, fN, push, ite_true, bind_ok]
      exact step
    · -- Reuse the first free slot.
      have fl : s1.free.val < 2 ^ 30 := by omega
      have fN : ¬ s1.free = packet_store.NO_SLOT := fun h => by
        have := congrArg UScalar.val h; rw [no_slot_val] at this; omega
      have fl' : (UScalar.cast .Usize s1.free).val < s1.slots.val.length := by rw [cast_u32]; exact flt
      have gf : s1.slots.val[(UScalar.cast .Usize s1.free).val] = .Vacant nxt := by
        have := hf; rw [← cast_u32] at this; exact (List.getElem?_eq_some_iff.mp this).2
      set v1 := s1.slots.set (UScalar.cast .Usize s1.free) (.Full v)
      have vv : v1.val = s1.slots.val.set s1.free.val (.Full v) := by
        simp [v1, alloc.vec.Vec.set_val_eq]
      obtain ⟨s2, step, S2, m2, l2'⟩ := slab_add s1 S1 p v pv absent1 fits1 v1 nxt s1.free fl
        (by rw [vv, List.getElem?_set_self flt])
        (fun i hi => by rw [vv, List.getElem?_set_ne (Ne.symm hi)])
        (fun j hj oj e => by
          obtain ⟨w, hw, -⟩ := S1.holds j hj oj
          rw [e, hf] at hw; cases hw)
        ⟨L', by rw [vv]; exact chain_set rest (List.nodup_cons.mp nd).1, (List.nodup_cons.mp nd).2,
          by have := congrArg UScalar.val len1; rw [vv, List.length_set, slen]
             simp only [List.length_cons]; omega⟩
        (by rw [vv, List.length_set]; exact cap1)
      refine ⟨s2, ?_, S2, by rw [m2, m1],
        by have := congrArg UScalar.val len1; rw [l2']; simp [absent]; omega⟩
      simp only [absent, fN, ite_false, bind_ok, vindex_mut s1.slots _ fl', gf, core.mem.replace,
        uncurry]
      exact step

/-- **A returned insertion had room.** If `insert` returned and the payload was absent, the slab
held fewer than `2^30` packets: a slab of `2^30` has `2^31` buckets, all it may have, and one
packet more would need the index to double, which fails (`grow_full`). -/
theorem slab_insert_room {V : Type} {pid : V → U64} (s : packet_store.Slab V)
    (S : SlabInv pid s) (p : U64) (v : V) {r : Option V × packet_store.Slab V}
    (ran : packet_store.Slab.insert s p v = ok r) (absent : slabMap s p.val = none) :
    s.len.val < 2 ^ 30 := by
  by_contra full
  have big := S.index.big
  have cnt := S.count
  have half := S.index.half
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.insert at ran
  rw [run] at ran
  cases o with
  | some j =>
    obtain ⟨hj, oj, pj⟩ := spec
    obtain ⟨w, -, -, mw, -⟩ := slot_read S j hj oj
    rw [pj, absent] at mw; cases mw
  | none =>
    obtain ⟨l1, add1, l1v⟩ := succ_usize s.len (by scalar_tac)
    obtain ⟨l2, mul2, l2v⟩ := Protocols.success
      (Usize.mul_spec (x := l1) (y := 2#usize) (by simp; scalar_tac))
    have l2v' : l2.val = (s.len.val + 1) * 2 := by simp at l2v; omega
    have g : l2 > alloc.vec.Vec.len s.buckets := by
      rw [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, l2v']
      simp only [alloc.vec.Vec.length]; omega
    obtain ⟨e, stop⟩ := grow_full s (by omega)
    simp only [bind_ok, add1, mul2, g, ite_true, stop, bind_fail] at ran
    simp at ran

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- `remove` takes the packet of a present payload out: its slot joins the free list and its
bucket goes by backward shift. -/
theorem slab_remove {V : Type} {pid : V → U64} (s : packet_store.Slab V) (S : SlabInv pid s)
    (p : U64) :
    ∃ s', packet_store.Slab.remove s p = ok (slabMap s p.val, s') ∧ SlabInv pid s' ∧
      slabMap s' = (slabMap s).erase p.val ∧
      s'.len.val = s.len.val - (if slabMap s p.val = none then 0 else 1) := by
  obtain ⟨o, run, spec⟩ := find_spec s S.index p
  unfold packet_store.Slab.remove
  rw [run]
  cases o with
  | none =>
    have absent := absent_map spec
    refine ⟨s, by simp [absent], S, map_ext fun q x => ?_, by simp [absent]⟩
    rw [erase_some]
    constructor
    · intro h; refine ⟨fun e => ?_, h⟩; subst e; rw [absent] at h; cases h
    · exact fun h => h.2
  | some j =>
    obtain ⟨hj, oj, pj⟩ := spec
    obtain ⟨w, hw, pw, mw, sl⟩ := slot_read S j hj oj
    rw [pj] at mw
    have n := S.index.pos
    have big := S.index.big
    have sl' : (UScalar.cast .Usize (bat s.buckets.val j.val).slot).val < s.slots.val.length := by rw [cast_u32]; exact sl
    have gw : s.slots.val[(UScalar.cast .Usize (bat s.buckets.val j.val).slot).val] = .Full w := by
      have := hw; rw [← cast_u32] at this; exact (List.getElem?_eq_some_iff.mp this).2
    have pos : 1 ≤ s.len.val := by
      rw [← S.count]
      exact List.countP_pos_iff.mpr ⟨bat s.buckets.val j.val, by rw [bat_lt hj]; exact List.getElem_mem _,
        (occb_iff _).mpr oj⟩
    obtain ⟨l1, sub, l1v⟩ := Protocols.success (Usize.sub_spec (x := s.len) (y := 1#usize)
      (by simp; omega))
    have l1v' : l1.val = s.len.val - 1 := by simp at l1v; omega
    set slots' := s.slots.set (UScalar.cast .Usize (bat s.buckets.val j.val).slot) (.Vacant s.free)
    have sv : slots'.val = s.slots.val.set (bat s.buckets.val j.val).slot.val (.Vacant s.free) := by
      simp [slots', alloc.vec.Vec.set_val_eq]
    obtain ⟨m, ms, mv⟩ := mask_spec { s with len := l1, slots := slots', free := (bat s.buckets.val j.val).slot } n
    obtain ⟨k, k31⟩ := S.index.k
    obtain ⟨i2, add2, nv⟩ := probe_step k k31 j m hj mv
    obtain ⟨e, Sh⟩ := Shift.start S.index hj oj
    obtain ⟨v1, h1, loop, c', Sh', off⟩ := remove_loop_spec s.buckets.val s.shift j.val s.buckets j m
      (i2 &&& m) 1 e Sh mv (by rw [nv])
    obtain ⟨IB, cB, hB⟩ := Sh'.finish off
    have h1l : h1.val < v1.val.length := by rw [Sh'.len]; exact Sh'.hole
    set BN := v1.set h1 packet_store.EMPTY_BUCKET
    have bv : BN.val = v1.val.set h1.val packet_store.EMPTY_BUCKET := by simp [BN]
    have lB : BN.val.length = s.buckets.val.length := by rw [bv, List.length_set, Sh'.len]
    -- Every occupied bucket after the removal was occupied before, elsewhere than `j`.
    have from_old : ∀ i, i < BN.val.length → occ (bat BN.val i) →
        ∃ i', i' < s.buckets.val.length ∧ i' ≠ j.val ∧ occ (bat s.buckets.val i') ∧ bat s.buckets.val i' = bat BN.val i := by
      intro i hi oi
      rw [bv] at oi ⊢
      exact (hB (bat (v1.val.set h1.val packet_store.EMPTY_BUCKET) i)).mp
        ⟨i, by rw [lB] at hi; exact hi, oi, rfl⟩
    have ys : ∀ i', i' < s.buckets.val.length → i' ≠ j.val → occ (bat s.buckets.val i') →
        (bat s.buckets.val i').slot.val ≠ (bat s.buckets.val j.val).slot.val := fun i' hi' ne oi' e =>
      ne (S.inj i' j.val hi' hj oi' oj (UScalar.eq_of_val_eq e))
    set s' : packet_store.Slab V := { s with buckets := BN, len := l1, slots := slots', free := (bat s.buckets.val j.val).slot }
    have S' : SlabInv pid s' := by
      refine ⟨by rw [bv]; exact IB, ?_, fun i hi oi => ?_, fun i i2 hi hi2 oi oi2 eq => ?_, ?_, ?_⟩
      · show BN.val.countP occb = l1.val
        rw [bv, l1v']; have := S.count; omega
      · obtain ⟨i', hi', ne, oi', ei'⟩ := from_old i hi oi
        obtain ⟨u, hu, pu⟩ := S.holds i' hi' oi'
        refine ⟨u, ?_, by rw [← ei']; exact pu⟩
        show slots'.val[_]? = _
        rw [sv, ← ei', List.getElem?_set_ne (Ne.symm (ys i' hi' ne oi'))]; exact hu
      · obtain ⟨i', hi', ne, oi', ei'⟩ := from_old i hi oi
        obtain ⟨i2', hi2', ne2, oi2', ei2'⟩ := from_old i2 hi2 oi2
        have := S.inj i' i2' hi' hi2' oi' oi2' (by rw [ei', ei2', eq])
        subst this
        have Ib : Index BN.val s.shift.val := by rw [bv]; exact IB
        exact Ib.distinct i i2 hi hi2 oi oi2 (by rw [← ei', ← ei2'])
      · obtain ⟨L, ch, nd, len⟩ := S.free
        have yL : (bat s.buckets.val j.val).slot.val ∉ L := fun mem => by
          obtain ⟨nxt, h⟩ := chain_vacant ch (bat s.buckets.val j.val).slot.val mem
          rw [hw] at h; cases h
        refine ⟨(bat s.buckets.val j.val).slot.val :: L, ⟨rfl, s.free, by rw [sv, List.getElem?_set_self sl], ?_⟩,
          List.nodup_cons.mpr ⟨yL, nd⟩, ?_⟩
        · rw [sv]; exact chain_set ch yL
        · show slots'.val.length = l1.val + ((bat s.buckets.val j.val).slot.val :: L).length
          rw [sv, List.length_set, len, l1v', List.length_cons]; omega
      · show slots'.val.length ≤ 2 ^ 30
        rw [sv, List.length_set]; exact S.cap
    refine ⟨s', ?_, S', map_ext fun q x => ?_, by simp [mw, l1v', s']⟩
    · have mask_eq : ∀ t : packet_store.Slab V, t.buckets = s.buckets →
          packet_store.Slab.mask t = ok m := by
        intro t ht; rw [← ms]; simp [packet_store.Slab.mask, ht]
      simp only [vindex s.buckets j hj, ← bat_lt hj, bind_ok, lift, vindex_mut s.slots _ sl', gw,
        core.mem.replace, sub, mw]
      simp only [add2]
      simp
      rw [mask_eq ⟨s.buckets, s.shift, l1, s.slots.set (UScalar.cast .Usize (bat s.buckets.val j.val).slot) (.Vacant s.free), (bat s.buckets.val j.val).slot⟩ rfl]
      simp [loop, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem h1l]
      rfl
    · rw [erase_some]
      by_cases ex : ∃ i, i < BN.val.length ∧ occ (bat BN.val i) ∧ (bat BN.val i).payload.val = q
      · obtain ⟨i, hi, oi, qi⟩ := ex
        obtain ⟨i', hi', ne, oi', ei'⟩ := from_old i hi oi
        obtain ⟨u', hu', -, mu'⟩ := slabMap_at S' i hi oi
        obtain ⟨u, hu, -, mu⟩ := slabMap_at S i' hi' oi'
        rw [qi] at mu'; rw [ei', qi] at mu
        rw [mu', mu]
        have hu'' : slots'.val[(bat BN.val i).slot.val]? = some (.Full u') := hu'
        rw [sv, ← ei', List.getElem?_set_ne (Ne.symm (ys i' hi' ne oi')), hu] at hu''
        cases hu''
        have : q ≠ p.val := fun h => ne (S.index.distinct i' j.val hi' hj oi' oj
          (UScalar.eq_of_val_eq (by rw [ei', qi, h, pj])))
        simp [this]
      · have n2 : slabMap s' q = none := slabMap_none fun i hi oi h => ex ⟨i, hi, oi, h⟩
        rw [n2]
        constructor
        · intro h; cases h
        · rintro ⟨hq, hx⟩
          exfalso
          by_cases ex' : ∃ i, i < s.buckets.val.length ∧ occ (bat s.buckets.val i) ∧ (bat s.buckets.val i).payload.val = q
          · obtain ⟨i, hi, oi, qi⟩ := ex'
            have ne : i ≠ j.val := fun h => hq (by rw [← qi, h, pj])
            obtain ⟨i'', hi'', oi'', ei''⟩ := (hB (bat s.buckets.val i)).mpr ⟨i, hi, ne, oi, rfl⟩
            rw [← bv] at oi'' ei''
            exact ex ⟨i'', by rw [lB]; exact hi'', oi'', by rw [ei'', qi]⟩
          · have := slabMap_none (s := s) fun i hi oi h => ex' ⟨i, hi, oi, h⟩
            rw [this] at hx; cases hx

end StoreProof
