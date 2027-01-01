import Proof.Adaptive.LoadSpec

/-! # Two searches across all queues at one switch -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime

theorem viewVec {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp only [alloc.vec.Vec.deref, Slice.from_val]

theorem readVec {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [StoreProof.vindex v i inside, eq]

theorem readSlice {α : Type} {v : Slice α} {i : Usize} {a : α}
    (h : v.val[i.val]? = some a) : Slice.index_usize v i = ok a := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

private theorem link_ne (a : Option event.LinkId) (l : event.LinkId) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption event.LinkId.Insts.CoreCmpPartialEqLinkId)
      a (some l) = ok (decide (a ≠ some l)) := by
  cases a <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, UScalar.eq_equiv]

private theorem packet_ne (a : Option event.PayloadId) (id : event.PayloadId) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption event.PayloadId.Insts.CoreCmpPartialEqPayloadId)
      a (some id) = ok (decide (a ≠ some id)) := by
  exact link_ne a id

private theorem find_link (qs : Slice image.SwitchQueueState) {l : event.LinkId}
    {i : Usize} {q : image.SwitchQueueState} (at_i : qs.val[i.val]? = some q)
    (link : q.egress_link = some l)
    (unique : ∀ j : Nat, ∀ v, qs.val[j]? = some v → v.egress_link = some l → j = i.val)
    (k : Usize) (le : k.val ≤ i.val) : scalar.egress_slot_loop qs l k = ok i := by
  rw [scalar.egress_slot_loop.eq_def]
  have lt := (List.getElem?_eq_some_iff.mp at_i).1
  have inside : k.val < qs.val.length := by omega
  have test : k < Slice.len qs := inside
  have at_k := List.getElem?_eq_getElem inside
  simp only [test, ↓reduceIte, readSlice (v := qs) (i := k) at_k, bind_ok, link_ne, decide_eq_true_eq, ne_eq]
  split
  · rename_i eq
    have notEq : k.val ≠ i.val := by
      rintro heq
      have here : qs.val[k.val]? = some q := by rw [heq, at_i]
      exact eq ((Option.some.inj (at_k.symm.trans here)).symm ▸ link)
    obtain ⟨n, add, vn⟩ := StoreProof.succ_usize k (Nat.le_trans inside qs.property)
    rw [add, bind_ok]
    exact find_link qs at_i link unique n (by omega)
  · rename_i eq
    exact congrArg ok (UScalar.eq_of_val_eq (unique _ _ at_k (not_not.mp eq)))
termination_by i.val - k.val

theorem port_slot {qs : Queues} {l : event.LinkId} {i : Usize} {q : image.SwitchQueueState}
    (at_i : qs.val[i.val]? = some q) (link : q.egress_link = some l)
    (unique : ∀ j : Nat, ∀ v, qs.val[j]? = some v → v.egress_link = some l → j = i.val) :
    scalar.port_slot (alloc.vec.Vec.deref qs) (some l) = ok i := by
  exact find_link qs.deref (i := i) (q := q) (by rwa [viewVec])
    link (by rwa [viewVec]) 0#usize (Nat.zero_le _)

private theorem find_sender (qs : Slice image.SwitchQueueState) (id : event.PayloadId) (k : Usize) :
    ∃ i, scalar.switch.serving_queue_loop qs id k = ok i ∧
      (i.val < qs.val.length ↔ ∃ j : Nat, ∃ q, k.val ≤ j ∧ qs.val[j]? = some q ∧ q.in_service = some id) := by
  rw [scalar.switch.serving_queue_loop.eq_def]
  by_cases inside : k.val < qs.val.length
  · have test : k < Slice.len qs := inside
    have at_k := List.getElem?_eq_getElem inside
    simp only [test, ↓reduceIte, readSlice (v := qs) (i := k) at_k, bind_ok, packet_ne, decide_eq_true_eq, ne_eq]
    split
    case isFalse eq => exact ⟨k, rfl, iff_of_true inside ⟨_, _, Nat.le_refl _, at_k, not_not.mp eq⟩⟩
    rename_i eq
    obtain ⟨n, add, vn⟩ := StoreProof.succ_usize k (Nat.le_trans inside qs.property)
    obtain ⟨i, run, iff⟩ := find_sender qs id n
    refine ⟨i, by rw [add, bind_ok, run], ?_⟩
    rw [iff]
    constructor
    · rintro ⟨j, q, le, get, busy⟩
      exact ⟨j, q, by omega, get, busy⟩
    · rintro ⟨j, q, le, get, busy⟩
      have diff : k.val ≠ j := by
        rintro rfl
        rw [at_k] at get
        exact eq ((Option.some.inj get).symm ▸ busy)
      exact ⟨j, q, by omega, get, busy⟩
  · have stop : ¬ k < Slice.len qs := inside
    refine ⟨k, by simp only [stop, ↓reduceIte], ⟨fun h => (inside h).elim, ?_⟩⟩
    rintro ⟨j, q, le, get, _⟩
    exact Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp get).1
termination_by qs.val.length - k.val

theorem serving_queue (qs : Queues) (id : event.PayloadId) :
    ∃ i, scalar.switch.serving_queue (alloc.vec.Vec.deref qs) id = ok i ∧
      (i < alloc.vec.Vec.len qs ↔ Serving qs id) := by
  obtain ⟨i, run, iff⟩ := find_sender (alloc.vec.Vec.deref qs) id 0#usize
  refine ⟨i, run, ?_⟩
  rw [viewVec] at iff
  change i.val < qs.val.length ↔ _
  rw [iff]
  constructor
  · rintro ⟨j, q, _, at_j, busy⟩
    exact ⟨q, List.mem_iff_getElem?.mpr ⟨j, at_j⟩, busy⟩
  · rintro ⟨q, mem, busy⟩
    obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨j, q, Nat.zero_le _, at_j, busy⟩

end AdaptiveProof
