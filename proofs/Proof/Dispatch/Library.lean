import Proof.Pfc.HostRoleQueue
import Proof.Wfq.Model

/-! # The library models meet the contracts the rows assume

`Proof/Time/FunsExternal.lean` models the library types inside the Scalar
state. The queue and WFQ rows state what they need of those types as
contracts on the Rust traits. Here the traits are the shipped
implementations, extracted, over the models. -/

namespace DispatchProof.Library

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.scalar

/-! ## A switch or host queue: `VecDeque<PayloadId>` -/

abbrev Ids := alloc.collections.vec_deque.VecDeque PayloadId alloc.alloc.Global

abbrev queueOps :=
  alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue

/-- The queue is its contents, for every wrap point. -/
theorem deque (q : Ids) (fits : q.contents.length ≤ Usize.max) :
    PfcControl.HostRole.Deque queueOps (·.contents) q where
  head := by
    cases h : q.contents.head? <;>
      simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
        alloc.collections.vec_deque.VecDeque.front, core.option.OptionShared0T.copied, h]
  slices := by
    refine ⟨_, _, by
      simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.slices,
        alloc.collections.vec_deque.VecDeque.as_slices, dite_eq_left fits]; rfl, ?_⟩
    simp [Slice.from_val]
  fits := fits
  remove := by
    intro i id found
    refine ⟨_, by
      simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove,
        alloc.collections.vec_deque.VecDeque.remove, found]; rfl, rfl⟩
  pop := ⟨_, rfl, rfl⟩

/-! ## The WFQ finish tags: `BTreeMap<PayloadId, ExactRational>` -/

abbrev Finish := alloc.collections.btree.map.BTreeMap PayloadId WfqProof.Q alloc.alloc.Global

abbrev tagOps :=
  alloc.collections.btree.map.BTreeMapPayloadIdRatioBigUintGlobal.Insts.Days_executorScalarWfqTagsRatioBigUint

/-- The tag stored under a payload. -/
def tag (m : Finish) (i : Nat) : Option WfqProof.Q :=
  (m.entries.find? (·.1.val = i)).map (·.2)

private theorem compared (a b : PayloadId) :
    event.PayloadId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := by
  simp [event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

private theorem found (k : PayloadId) (es : List (PayloadId × WfqProof.Q)) :
    Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp k es =
      ok ((es.find? (·.1.val = k.val)).map (·.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, v⟩ := e
    by_cases h : t.val = k.val
    · have : compare k.val t.val = .eq := by simp [h]
      simp [Entries.find, compared, h]
    · have : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      cases e : compare k.val t.val <;> simp_all [Entries.find, compared]

private theorem others (k : PayloadId) (es : List (PayloadId × WfqProof.Q)) :
    Entries.others ok event.PayloadId.Insts.CoreCmpOrd.cmp k es =
      ok (es.filter (·.1.val ≠ k.val)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, v⟩ := e
    by_cases h : t.val = k.val
    · have : compare k.val t.val = .eq := by simp [h]
      simp [Entries.others, compared, h, ih]
    · have : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      cases e : compare k.val t.val <;> simp_all [Entries.others, compared]

private theorem place (k : PayloadId) (v : WfqProof.Q) (es : List (PayloadId × WfqProof.Q))
    (absent : ∀ e ∈ es, e.1.val ≠ k.val) :
    ∃ out, Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp k v es = ok out ∧
      ∀ i, out.find? (·.1.val = i) = if i = k.val then some (k, v) else es.find? (·.1.val = i) := by
  induction es with
  | nil =>
    refine ⟨_, rfl, fun i => ?_⟩
    by_cases h : i = k.val <;> simp [h, eq_comm]
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    have ne : t.val ≠ k.val := absent (t, w) List.mem_cons_self
    obtain ⟨out, run, look⟩ := ih fun e m => absent e (List.mem_cons_of_mem _ m)
    have other : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm ne
    cases o : compare k.val t.val
    · refine ⟨(k, v) :: (t, w) :: es, by simp [Entries.place, compared, o], fun i => ?_⟩
      by_cases h : i = k.val
      · simp [h]
      · simp [h, Ne.symm h]
    · exact absurd o other
    · refine ⟨(t, w) :: out, by simp [Entries.place, compared, o, run], fun i => ?_⟩
      by_cases h : t.val = i
      · have : i ≠ k.val := h ▸ ne
        simp [h, this]
      · simp [h, look]

private theorem split (k : PayloadId) (es : List (PayloadId × WfqProof.Q)) :
    (Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok none ∧
      ∀ e ∈ es, e.1.val ≠ k.val) ∨
    ∃ before t w after, Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es =
        ok (some (before, t, w, after)) ∧ es = before ++ (t, w) :: after ∧ t.val = k.val ∧
      ∀ e ∈ before, e.1.val ≠ k.val := by
  induction es with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases h : t.val = k.val
    · have c : compare k.val t.val = .eq := by simp [h]
      exact .inr ⟨[], t, w, es, by simp [Entries.split, compared, c], rfl, h, by simp⟩
    · have c : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      rcases ih with ⟨run, absent⟩ | ⟨before, u, x, after, run, rfl, same, absent⟩
      · refine .inl ⟨?_, by simpa [h] using absent⟩
        cases o : compare k.val t.val <;> simp_all [Entries.split, compared]
      · refine .inr ⟨(t, w) :: before, u, x, after, ?_, rfl, same, by simpa [h] using absent⟩
        cases o : compare k.val t.val <;> simp_all [Entries.split, compared]

/-- The map stores one tag per payload, as `WfqProof.Table` asks. -/
theorem table : WfqProof.Table tagOps tag where
  empty := ⟨⟨[]⟩, rfl, fun _ => rfl⟩
  read m id := found id m.entries
  store m id finish := by
    rcases split id m.entries with ⟨run, absent⟩ | ⟨before, t, w, after, run, eq, same, absent⟩
    · obtain ⟨out, placed, look⟩ := place id finish m.entries absent
      have none' : tag m id.val = none := by
        simpa [tag, List.find?_eq_none] using absent
      refine ⟨⟨out⟩, ?_, fun i => ?_⟩
      · simp [alloc.collections.btree.map.BTreeMapPayloadIdRatioBigUintGlobal.Insts.Days_executorScalarWfqTagsRatioBigUint.store,
          alloc.collections.btree.map.BTreeMap.insert, Entries.insert,
          run, placed, none']
      · simp only [tag, look]; split_ifs <;> simp
    · have gone : before.find? (·.1.val = id.val) = none := by
        simpa [List.find?_eq_none] using absent
      refine ⟨⟨before ++ (t, finish) :: after⟩, ?_, fun i => ?_⟩
      · simp [alloc.collections.btree.map.BTreeMapPayloadIdRatioBigUintGlobal.Insts.Days_executorScalarWfqTagsRatioBigUint.store,
          alloc.collections.btree.map.BTreeMap.insert, Entries.insert,
          eq ▸ run, tag, eq, gone, same]
      · by_cases h : i = id.val
        · simp [tag, h, gone, same]
        · simp [tag, eq, List.find?_append, h, same, Ne.symm h]
  erase m id := by
    have borrow : (core.borrow.Borrow.Blanket.borrow : PayloadId → Result PayloadId) = ok := rfl
    refine ⟨⟨m.entries.filter (·.1.val ≠ id.val)⟩, ?_, fun i => ?_⟩
    · simp [alloc.collections.btree.map.BTreeMapPayloadIdRatioBigUintGlobal.Insts.Days_executorScalarWfqTagsRatioBigUint.erase,
        alloc.collections.btree.map.BTreeMap.remove, Entries.remove,
        borrow, found, others, tag]
    · by_cases h : i = id.val
      · simp [tag, h, List.find?_filter]
      · simp only [tag, h, ite_false, List.find?_filter]
        congr 2; funext e
        by_cases k : e.1.val = i <;> simp [k, h]

end DispatchProof.Library
