import Proof.PacketStore.Basic

/-! # The association list

`packet_store::Assoc` keeps packets in a `Vec`, at most one per payload, and finds one by a
linear search. Its view is the finite map that sends a payload to the first packet carrying
it. Every operation is the map's (`StoreSpec.Map`), for every list whose payloads are
distinct and every payload function. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type}

/-- The packet of payload `k`: the first one in the list that carries it. -/
def lookup (pid : V → U64) (l : List V) : StoreSpec.Map V :=
  fun k => l.find? fun v => (pid v).val = k

/-- Distinct payloads. -/
def Distinct (pid : V → U64) (l : List V) : Prop :=
  (l.map fun v => (pid v).val).Nodup

/-- The store reads payloads through the `Resident` trait. -/
abbrev Reads (R : packet_store.Resident V) (pid : V → U64) : Prop :=
  ∀ v, R.payload v = ok (pid v)

theorem lookup_none {pid : V → U64} {l : List V} {k : Nat}
    (h : ∀ v ∈ l, (pid v).val ≠ k) : lookup pid l k = none := by
  unfold lookup
  rw [List.find?_eq_none]
  intro v hv
  simpa using h v hv

theorem lookup_at {pid : V → U64} {l : List V} {k : Nat} (j : Nat) (hj : j < l.length)
    (hk : (pid l[j]).val = k) (first : ∀ i (hi : i < j), (pid (l[i]'(by omega))).val ≠ k) :
    lookup pid l k = some l[j] := by
  unfold lookup
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hk, j, hj, rfl, fun i hi => by simpa using first i hi⟩

/-- In a list of distinct payloads, the packet at a position is the packet of its payload. -/
theorem lookup_of_mem {pid : V → U64} {l : List V} (d : Distinct pid l) (j : Nat)
    (hj : j < l.length) : lookup pid l (pid l[j]).val = some l[j] := by
  refine lookup_at j hj rfl fun i hi heq => ?_
  have := (List.Nodup.getElem_inj_iff d (i := i) (j := j)
    (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using heq)
  omega

theorem lookup_some {pid : V → U64} {l : List V} {k : Nat} {v : V}
    (h : lookup pid l k = some v) : v ∈ l ∧ (pid v).val = k := by
  unfold lookup at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

/-- The position search: the first position at or after `i` whose packet carries `p`. -/
theorem position_loop_spec (R : packet_store.Resident V) (pid : V → U64) (hR : Reads R pid)
    (l : alloc.vec.Vec V) (p : U64) (i : Usize) (hi : i.val ≤ l.val.length) :
    ∃ o, packet_store.Assoc.position_loop R l p i = ok o ∧
      match o with
      | none => ∀ j (hj : j < l.val.length), i.val ≤ j → pid l.val[j] ≠ p
      | some j => ∃ hj : j.val < l.val.length, pid l.val[j.val] = p ∧ i.val ≤ j.val ∧
          ∀ j' (hj' : j' < j.val), i.val ≤ j' → pid (l.val[j']'(by omega)) ≠ p := by
  rw [packet_store.Assoc.position_loop.eq_def]
  simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  split
  case isFalse h =>
    exact ⟨none, rfl, fun j hj hij => by omega⟩
  case isTrue h =>
    simp only [vindex l i h, hR (l.val[i.val]), bind_ok]
    by_cases hp : pid l.val[i.val] = p
    · refine ⟨some i, by simp [hp], h, hp, le_refl _, fun j' hj' h1 => by omega⟩
    · obtain ⟨next, add, nv⟩ := succ_usize i (by scalar_tac)
      obtain ⟨o, run, spec⟩ := position_loop_spec R pid hR l p next (by omega)
      refine ⟨o, by simp [hp, add, run], ?_⟩
      cases o with
      | none =>
        intro j hj hij
        rcases Nat.lt_or_ge j (i.val + 1) with lt | ge
        · have : j = i.val := by omega
          subst this; exact hp
        · exact spec j hj (by omega)
      | some j =>
        obtain ⟨hj, hjp, hij, first⟩ := spec
        refine ⟨hj, hjp, by omega, fun j' hj' h1 => ?_⟩
        rcases Nat.lt_or_ge j' (i.val + 1) with lt | ge
        · have : j' = i.val := by omega
          subst this; exact hp
        · exact first j' hj' (by omega)
termination_by l.val.length - i.val
decreasing_by omega

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type}

theorem lookup_eq_some {pid : V → U64} {l : List V} (d : Distinct pid l) {k : Nat} {x : V} :
    lookup pid l k = some x ↔ x ∈ l ∧ (pid x).val = k := by
  constructor
  · exact lookup_some
  · rintro ⟨mem, hk⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [← hk]; exact lookup_of_mem d j hj

/-- Two maps agree when they have the same entries. -/
theorem map_ext {f g : StoreSpec.Map V} (h : ∀ k x, f k = some x ↔ g k = some x) : f = g := by
  funext k
  cases hf : f k with
  | none => cases hg : g k with
    | none => rfl
    | some x => exact absurd ((h k x).mpr hg) (by simp [hf])
  | some x => exact ((h k x).mp hf).symm

theorem put_some {m : StoreSpec.Map V} {k q : Nat} {v x : V} :
    m.put k v q = some x ↔ (q = k ∧ x = v) ∨ (q ≠ k ∧ m q = some x) := by
  unfold StoreSpec.Map.put
  by_cases h : q = k <;> simp [h, eq_comm]

theorem erase_some {m : StoreSpec.Map V} {k q : Nat} {x : V} :
    m.erase k q = some x ↔ q ≠ k ∧ m q = some x := by
  unfold StoreSpec.Map.erase
  by_cases h : q = k <;> simp [h]

/-- A list whose positions map injectively into another's. -/
theorem distinct_of_positions {pid : V → U64} {l l' : List V} (d : Distinct pid l)
    (σ : Nat → Nat) (hσ : ∀ i (hi : i < l'.length), ∃ h : σ i < l.length, l'[i] = l[σ i])
    (inj : ∀ i i', i < l'.length → i' < l'.length → σ i = σ i' → i = i') : Distinct pid l' := by
  unfold Distinct at *
  rw [List.nodup_iff_injective_getElem] at *
  intro ⟨i, hi⟩ ⟨i', hi'⟩ heq
  simp only [List.length_map] at hi hi'
  obtain ⟨h1, e1⟩ := hσ i hi
  obtain ⟨h2, e2⟩ := hσ i' hi'
  simp only [List.getElem_map, e1, e2] at heq
  have := @d ⟨σ i, by simpa using h1⟩ ⟨σ i', by simpa using h2⟩ (by simpa using heq)
  simp only [Fin.mk.injEq] at this ⊢
  exact inj i i' hi hi' this

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} (R : packet_store.Resident V) (C : core.marker.Copy V) (pid : V → U64)

/-- The position search from the start, read as the map. -/
theorem position_spec (hR : Reads R pid) (l : alloc.vec.Vec V) (p : U64) :
    ∃ o, packet_store.Assoc.position R C l p = ok o ∧
      match o with
      | none => lookup pid l.val p.val = none
      | some j => ∃ hj : j.val < l.val.length, pid l.val[j.val] = p ∧
          lookup pid l.val p.val = some l.val[j.val] := by
  unfold packet_store.Assoc.position
  obtain ⟨o, run, spec⟩ := position_loop_spec R pid hR l p 0#usize (by simp)
  refine ⟨o, run, ?_⟩
  cases o with
  | none =>
    exact lookup_none fun v hv heq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      exact spec j hj (by simp) (UScalar.eq_of_val_eq heq)
  | some j =>
    obtain ⟨hj, hjp, -, first⟩ := spec
    exact ⟨hj, hjp, lookup_at j.val hj (by rw [hjp]) fun i hi heq =>
      first i hi (by simp) (UScalar.eq_of_val_eq heq)⟩

theorem assoc_get (hR : Reads R pid) (l : alloc.vec.Vec V) (p : U64) :
    packet_store.Assoc.get R C l p = ok (lookup pid l.val p.val) := by
  unfold packet_store.Assoc.get
  obtain ⟨o, run, spec⟩ := position_spec R C pid hR l p
  rw [run]
  cases o with
  | none => simp [spec]
  | some j =>
    obtain ⟨hj, -, look⟩ := spec
    simp only [vindex l j hj, look, bind_ok]

/-- `get_mut`: the packet of `p`, and a write-back that stores a packet carrying `p`. -/
theorem assoc_get_mut (hR : Reads R pid) (l : alloc.vec.Vec V) (p : U64)
    (d : Distinct pid l.val) :
    ∃ back, packet_store.Assoc.get_mut R C l p = ok (lookup pid l.val p.val, back) ∧
      back none = l ∧
      ∀ v, pid v = p → lookup pid l.val p.val ≠ none →
        Distinct pid (back (some v)).val ∧ (back (some v)).val.length = l.val.length ∧
        lookup pid (back (some v)).val = (lookup pid l.val).put p.val v := by
  unfold packet_store.Assoc.get_mut
  obtain ⟨o, run, spec⟩ := position_spec R C pid hR l p
  rw [run]
  cases o with
  | none =>
    refine ⟨fun _ => l, by simp [spec], rfl, fun v _ absent => absurd spec absent⟩
  | some j =>
    obtain ⟨hj, hjp, look⟩ := spec
    refine ⟨fun o1 => l.set j (match o1 with | some t2 => t2 | _ => l.val[j.val]),
      by simp only [vindex_mut l j hj, look, bind_ok]; rfl, ?_, ?_⟩
    · apply alloc.vec.Vec.ext; simp
    · intro v hv _
      have dl : Distinct pid (l.set j v).val := by
        unfold Distinct at d ⊢
        simp only [alloc.vec.Vec.set_val_eq, List.map_set]
        rw [show (pid v).val = (pid l.val[j.val]).val by rw [hv, hjp]]
        rw [← List.getElem_map (f := fun v => (pid v).val) (h := by simpa using hj),
          List.set_getElem_self]
        exact d
      refine ⟨dl, by simp, map_ext fun k x => ?_⟩
      rw [lookup_eq_some dl, put_some, lookup_eq_some d]
      simp only [alloc.vec.Vec.set_val_eq, List.mem_iff_getElem, List.length_set,
        List.getElem_set]
      constructor
      · rintro ⟨⟨i, hi, hx⟩, hk⟩
        by_cases e : j.val = i
        · simp [e] at hx; subst hx; left; exact ⟨by rw [← hk, hv], rfl⟩
        · simp [e] at hx; subst hx
          right
          refine ⟨fun hq => e ?_, ⟨i, hi, rfl⟩, hk⟩
          have := (List.Nodup.getElem_inj_iff d (i := i) (j := j.val)
            (hi := by simp; omega) (hj := by simp; omega)).mp
            (by simp only [List.getElem_map]; rw [hk, hq, hjp])
          omega
      · rintro (⟨rfl, rfl⟩ | ⟨hq, ⟨i, hi, rfl⟩, hk⟩)
        · exact ⟨⟨j.val, hj, by simp⟩, by rw [hv]⟩
        · refine ⟨⟨i, hi, ?_⟩, hk⟩
          have : j.val ≠ i := fun e => hq (by
            have h2 := hjp; simp only [e] at h2; rw [← hk, h2])
          simp [this]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} {pid : V → U64}

theorem lookup_set {l : List V} (d : Distinct pid l) {j : Nat} (hj : j < l.length) {v : V}
    (hv : pid v = pid l[j]) :
    Distinct pid (l.set j v) ∧ lookup pid (l.set j v) = (lookup pid l).put (pid v).val v := by
  have dl : Distinct pid (l.set j v) := by
    unfold Distinct at d ⊢
    rw [List.map_set, hv, ← List.getElem_map (f := fun v => (pid v).val) (h := by simpa using hj),
      List.set_getElem_self]
    exact d
  refine ⟨dl, map_ext fun k x => ?_⟩
  rw [lookup_eq_some dl, put_some, lookup_eq_some d]
  simp only [List.mem_iff_getElem, List.length_set, List.getElem_set]
  constructor
  · rintro ⟨⟨i, hi, hx⟩, hk⟩
    by_cases e : j = i
    · simp [e] at hx; subst hx; left; exact ⟨hk.symm, rfl⟩
    · simp [e] at hx; subst hx
      right
      refine ⟨fun hq => e ?_, ⟨i, hi, rfl⟩, hk⟩
      have := (List.Nodup.getElem_inj_iff d (i := i) (j := j)
        (hi := by simp; omega) (hj := by simp; omega)).mp
        (by simp only [List.getElem_map]; rw [hk, hq, hv])
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨hq, ⟨i, hi, rfl⟩, hk⟩)
    · exact ⟨⟨j, hj, by simp⟩, rfl⟩
    · refine ⟨⟨i, hi, ?_⟩, hk⟩
      have : j ≠ i := fun e => hq (by subst e; rw [← hk, hv])
      simp [this]

theorem lookup_push {l : List V} (d : Distinct pid l) {v : V}
    (absent : lookup pid l (pid v).val = none) :
    Distinct pid (l ++ [v]) ∧ lookup pid (l ++ [v]) = (lookup pid l).put (pid v).val v := by
  have notin : ∀ x ∈ l, (pid x).val ≠ (pid v).val := by
    intro x hx heq
    have := (lookup_eq_some d).mpr ⟨hx, heq⟩
    rw [absent] at this; cases this
  have dl : Distinct pid (l ++ [v]) := by
    unfold Distinct at d ⊢
    rw [List.map_append, List.nodup_append]
    refine ⟨d, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ _ rfl; exact notin x hx
  refine ⟨dl, map_ext fun k x => ?_⟩
  rw [lookup_eq_some dl, put_some, lookup_eq_some d]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hx | rfl, hk⟩
    · right; exact ⟨fun hq => notin x hx (by rw [hk, hq]), hx, hk⟩
    · left; exact ⟨hk.symm, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨-, hx, hk⟩)
    · exact ⟨Or.inr rfl, rfl⟩
    · exact ⟨Or.inl hx, hk⟩

/-- Removing position `j`: the last entry takes its place and the list loses its last slot. -/
theorem lookup_swap_remove {l : List V} (d : Distinct pid l) {j : Nat} (hj : j < l.length) :
    Distinct pid ((l.set j l[l.length - 1]).take (l.length - 1)) ∧
    lookup pid ((l.set j l[l.length - 1]).take (l.length - 1)) =
      (lookup pid l).erase (pid l[j]).val := by
  set last := l.length - 1 with hlast
  set l' := (l.set j l[last]).take last
  have len : l'.length = last := by simp [l']; omega
  have at_ : ∀ i (hi : i < l'.length), l'[i] = if i = j then l[last] else l[i]'(by omega) := by
    intro i hi
    simp only [l', List.getElem_take, List.getElem_set]
    by_cases e : j = i <;> simp [e, eq_comm]
  have dl : Distinct pid l' := distinct_of_positions d (fun i => if i = j then last else i)
    (fun i hi => by
      refine ⟨by split <;> omega, ?_⟩
      rw [at_ i hi]; split <;> rfl)
    (fun i i' hi hi' heq => by
      split at heq <;> split at heq <;> omega)
  refine ⟨dl, map_ext fun k x => ?_⟩
  rw [lookup_eq_some dl, erase_some, lookup_eq_some d]
  have kj : ∀ i (hi : i < l.length), (pid l[i]).val = (pid l[j]).val → i = j := fun i hi heq =>
    (List.Nodup.getElem_inj_iff d (hi := by simp; omega) (hj := by simp; omega)).mp
      (by simpa using heq)
  constructor
  · rintro ⟨hx, hk⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [at_ i hi] at hk ⊢
    by_cases e : i = j
    · simp only [e, ite_true] at hk ⊢
      refine ⟨fun hq => ?_, List.getElem_mem _, hk⟩
      have := kj last (by omega) (by rw [hk, hq]); omega
    · simp only [e, ite_false] at hk ⊢
      refine ⟨fun hq => e (kj i (by omega) (by rw [hk, hq])), List.getElem_mem _, hk⟩
  · rintro ⟨hq, hx, hk⟩
    refine ⟨?_, hk⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have ij : i ≠ j := fun e => hq (by subst e; rw [hk])
    rw [List.mem_iff_getElem]
    by_cases il : i = last
    · refine ⟨j, by omega, ?_⟩
      rw [at_ j (by omega)]; simp [il]
    · refine ⟨i, by omega, ?_⟩
      rw [at_ i (by omega)]; simp [ij]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

variable {V : Type} (R : packet_store.Resident V) (C : core.marker.Copy V) (pid : V → U64)

/-- `insert`: the packet the payload had, and the map with the new packet. A new payload
needs room for one more entry. -/
theorem assoc_insert (hR : Reads R pid) (l : alloc.vec.Vec V) (v : V) (d : Distinct pid l.val)
    (room : lookup pid l.val (pid v).val = none → l.val.length < Usize.max) :
    ∃ l', packet_store.Assoc.insert R C l v = ok (lookup pid l.val (pid v).val, l') ∧
      Distinct pid l'.val ∧ lookup pid l'.val = (lookup pid l.val).put (pid v).val v ∧
      l'.val.length = l.val.length + (if lookup pid l.val (pid v).val = none then 1 else 0) := by
  unfold packet_store.Assoc.insert
  obtain ⟨o, run, spec⟩ := position_spec R C pid hR l (pid v)
  simp only [hR v, bind_ok, run]
  cases o with
  | none =>
    obtain ⟨l', push, val⟩ := Protocols.success (alloc.vec.Vec.push_spec l v (room spec))
    obtain ⟨dl, look⟩ := lookup_push d spec
    refine ⟨l', by simp [push, spec], by rw [val]; exact dl, by rw [val]; exact look, ?_⟩
    rw [val, spec]; simp
  | some j =>
    obtain ⟨hj, hjp, look⟩ := spec
    obtain ⟨dl, look'⟩ := lookup_set d hj (v := v) (by rw [hjp])
    refine ⟨l.set j v, by simp only [vindex_mut l j hj, look, bind_ok]; rfl,
      by simpa using dl, by simpa using look', by simp [look]⟩

/-- `remove`: the packet the payload had, and the map without it. -/
theorem assoc_remove (hR : Reads R pid) (l : alloc.vec.Vec V) (p : U64) (d : Distinct pid l.val) :
    ∃ l', packet_store.Assoc.remove R C l p = ok (lookup pid l.val p.val, l') ∧
      Distinct pid l'.val ∧ lookup pid l'.val = (lookup pid l.val).erase p.val ∧
      l'.val.length = l.val.length - (if lookup pid l.val p.val = none then 0 else 1) := by
  unfold packet_store.Assoc.remove
  obtain ⟨o, run, spec⟩ := position_spec R C pid hR l p
  simp only [run, bind_ok]
  cases o with
  | none =>
    refine ⟨l, by simp [spec], d, ?_, by simp [spec]⟩
    exact map_ext fun k x => by
      rw [erase_some]
      constructor
      · intro h
        refine ⟨fun hq => ?_, h⟩
        subst hq; rw [spec] at h; cases h
      · exact fun h => h.2
  | some j =>
    obtain ⟨hj, hjp, look⟩ := spec
    obtain ⟨last, sub, lv⟩ := Protocols.success
      (Usize.sub_spec (x := alloc.vec.Vec.len l) (y := 1#usize) (by simp; omega))
    have lv' : last.val = l.val.length - 1 := by simp at lv; omega
    have hl : last.val < l.val.length := by omega
    obtain ⟨dl, look'⟩ := lookup_swap_remove d hj
    rw [hjp] at look'
    have shrink : ((l.set j l.val[last.val]).val.resize last.val l.val[j.val]) =
        (l.val.set j l.val[l.val.length - 1]).take (l.val.length - 1) := by
      simp [List.resize, lv']
    refine ⟨alloc.vec.Vec.from ((l.set j l.val[last.val]).val.resize last.val l.val[j.val])
      (by have := l.property; simp; omega), ?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [sub, vindex l j hj, vindex l last hl, vindex_mut l j hj, bind_ok, look]
      simp only [alloc.vec.Vec.resize]
      have c : last.val < l.val.length := hl
      simp [c]
    · rw [alloc.vec.Vec.from_val, shrink]; exact dl
    · rw [alloc.vec.Vec.from_val, shrink]; exact look'
    · simp [look, lv']

end StoreProof
