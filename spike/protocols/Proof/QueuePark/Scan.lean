import Proof.QueuePark.Loop

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image
open QueueOrderProof (Trace slice_trace indexPair)
open Aeneas.Std.core.iter.traits.iterator (IteratorSliceIter IteratorEnumerate)

/-- For a given class, keep the positions of generators whose pacers a
    resume or credit return may restart. The scan still validates every
    other class, propagating a bad index or division by zero. -/
def collect (im : SimulationImage) (s : HostState) (p : HostPfcState) (priority : Nat)
    (positions : List Nat) (item : FlowGeneratorState × Nat) : Result (List Nat) :=
  match decision im s p item.1 item.2 with
  | .error err => fail err
  | .ok none => ok positions
  | .ok (some n) => ok (positions ++ if n = priority then [item.2] else [])

def expected (im : SimulationImage) (s : HostState) (p : HostPfcState) (priority : Nat) :
    Result (List Nat) :=
  s.generators.val.zipIdx.foldlM (collect im s p priority) []

private theorem scan (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (priority : Nat) (valid : priority < 8)
    {it : Stream} {pairs : List (Usize × FlowGeneratorState)}
    (trace : Trace (IteratorEnumerate (IteratorSliceIter FlowGeneratorState)) it pairs)
    (xs : List FlowGeneratorState) (start : Nat) (eq : pairs.map indexPair = xs.zipIdx start)
    (rows : Rows) (prior : Earlier rows start) :
    (do let out ← run im s p it rows; ok (contents out priority)) =
      (xs.zipIdx start).foldlM (collect im s p priority) (contents rows priority) := by
  induction trace generalizing xs start rows with
  | @nil it it' stop =>
    cases xs with
    | nil =>
      simp [loop_empty im s p it it' rows stop]
      rfl
    | cons => simp [List.zipIdx_cons] at eq
  | @cons it it' pair pairs step _ ih =>
    obtain ⟨pos, g⟩ := pair
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      simp only [List.map_cons, List.zipIdx_cons, List.cons.injEq, indexPair, Prod.mk.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, eq⟩ := eq
      rw [loop_step im s p it it' rows pos g step prior width, List.zipIdx_cons, List.foldlM_cons]
      simp only [collect]
      cases h : decision im s p g pos.val with
      | error e => simp [advance]
      | ok choice =>
        cases choice with
        | none =>
          have still : Earlier rows (pos.val + 1) :=
            fun c n hx => Nat.lt_succ_of_lt (prior c n hx)
          simpa [advance] using ih xs (pos.val + 1) eq rows still
        | some n =>
          have tail := ih xs (pos.val + 1) eq (append rows n pos) (Earlier.append rows n pos prior)
          rw [contents_append rows n pos priority valid] at tail
          simpa [advance] using tail

private theorem empty (c : Nat) : contents (Aeneas.Std.Array.repeat 8#usize []) c = [] := by
  simp only [contents, Aeneas.Std.Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

/-- This is the entire validation function used to rebuild the host's
    pause-parked index. The generated u64 to usize conversion was extracted
    for the 64-bit target. No validity invariant is assumed on the image. -/
theorem expected_pause_parked_refines (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (priority : Nat) (valid : priority < 8) :
    (do let rows ← RustQueuePark.validate.expected_pause_parked im s p; ok (contents rows priority)) =
      expected im s p priority := by
  have fits : (0#usize).val + (s.generators.deref.val).length ≤ Usize.max := by
    rw [show (0#usize).val = 0 from rfl, Nat.zero_add]
    exact s.generators.deref.property
  obtain ⟨pairs, trace, eq⟩ := (slice_trace s.generators.deref).enumerated 0#usize fits
  simp only [alloc.vec.Vec.deref, Slice.from_val, show (0#usize).val = 0 from rfl] at eq
  have prior : Earlier (Aeneas.Std.Array.repeat 8#usize []) 0 :=
    fun c n mem => by rw [empty] at mem; contradiction
  have done := scan im s p width priority valid trace s.generators.val 0 eq _ prior
  rw [empty] at done
  simpa [RustQueuePark.validate.expected_pause_parked, core.default.DefaultArray.default,
    RustQueuePark.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, run, expected] using done

end QueueParkProof
