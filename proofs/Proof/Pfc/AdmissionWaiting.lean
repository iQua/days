import Proof.Pfc.AdmissionClass

/-! Reconstruction of waiting occupancies from the two slices of the queue. -/

namespace PfcControl.Admission

open Aeneas Aeneas.Std Result RustTime.validate.pfc
open RustTime.image (PfcIngressState)
open RustTime.event (PayloadId)

def Tally (i : PfcIngressState) (frames : List Frame) (a : Counters) : Prop :=
  ∀ p : Nat, p < 8 →
    word a p = if (monitors i p).xoff = 0 then 0 else waitingBytes frames p

def Overflow (i : PfcIngressState) (frames : List Frame) : Prop :=
  ∃ p : Nat, p < 8 ∧ (monitors i p).xoff ≠ 0 ∧ U64.max < waitingBytes frames p

def Counted (run : Result (Status × Counters)) (i : PfcIngressState) (frames : List Frame) :
    Prop :=
  (∃ a, run = ok (.Ok (), a) ∧ Tally i frames a) ∨
  ((∃ a, run = ok (.Err .OccupancyOverflow, a)) ∧ Overflow i frames)

theorem waiting_append (xs ys : List Frame) (p : Nat) :
    waitingBytes (xs ++ ys) p = waitingBytes xs p + waitingBytes ys p := by
  simp [waitingBytes, List.filter_append, List.sum_append]

private theorem waiting_snoc (xs : List Frame) (f : Frame) (p : Nat) :
    waitingBytes (xs ++ [f]) p = waitingBytes xs p + if f.priority = p then f.bytes else 0 := by
  rw [waiting_append]
  by_cases same : f.priority = p <;> simp [waitingBytes, same]

theorem Overflow.append {i : PfcIngressState} {xs : List Frame} (full : Overflow i xs)
    (ys : List Frame) : Overflow i (xs ++ ys) := by
  obtain ⟨p, hp, enabled, tooLarge⟩ := full
  exact ⟨p, hp, enabled, by rw [waiting_append]; omega⟩

theorem tally_empty (i : PfcIngressState) : Tally i [] (Array.repeat 8#usize 0#u64) := by
  intro p hp
  rw [word_at _ _ hp]
  change ((List.replicate 8 0#u64)[p]'(by simpa using hp)).val = _
  rw [List.getElem_replicate]
  simp [waitingBytes]

private theorem Tally.disabled {i : PfcIngressState} {xs : List Frame} {a : Counters}
    (counts : Tally i xs a) (p size : Nat) (off : (monitors i p).xoff = 0) :
    Tally i (xs ++ [⟨p, size⟩]) a := by
  intro n hn
  rw [counts n hn, waiting_snoc]
  by_cases same : p = n
  · subst n
    simp [off]
  · simp [same]

private theorem Tally.add {i : PfcIngressState} {xs : List Frame} {a : Counters}
    (counts : Tally i xs a) {p : Usize} (on : (monitors i p.val).xoff ≠ 0)
    (size : Nat) (total : U64) (sum : total.val = word a p.val + size) :
    Tally i (xs ++ [⟨p.val, size⟩]) (a.set p total) := by
  intro n hn
  rw [waiting_snoc, word, Array.set_val_eq, List.getElem?_set]
  by_cases same : p.val = n
  · subst n
    simp [hn, sum, counts _ hn, on]
  · simpa [same, Ne.symm same, word] using counts n hn

variable {T : Type} {read : PacketRead T} {ctx : T} {inventory : Inventory}
  {i : PfcIngressState}

/-- Count the remaining suffix on top of the first part of the inventory.
An overflow establishes a lower bound on the full mathematical sum. -/
private theorem count_from (waiting : Slice PayloadId)
    (resolved : ∀ id ∈ waiting.val, Resolved read ctx inventory id)
    (j : Usize) (bound : j.val ≤ waiting.val.length)
    (seen : List Frame) (a : Counters) (counts : Tally i seen a) :
    Counted (count_waiting_loop read i waiting ctx a j) i
      (seen ++ (waiting.val.drop j.val).filterMap (waitingFrame inventory)) := by
  rw [count_waiting_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    refine Or.inl ⟨a, rfl, ?_⟩
    simpa [show j.val = waiting.val.length by omega] using counts
  case isTrue =>
    rename_i more
    obtain ⟨next, add, eq⟩ :=
      Protocols.success (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    change next.val = j.val + 1 at eq
    have proceed (xs : List Frame) (b : Counters) (tally : Tally i xs b) :
        Counted (count_waiting_loop read i waiting ctx b next) i
          (xs ++ (waiting.val.drop (j.val + 1)).filterMap (waitingFrame inventory)) := by
      rw [← eq]
      exact count_from waiting resolved next (by omega) xs b tally
    rw [List.drop_eq_getElem_cons more, List.filterMap_cons]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more, bind_ok]
    rcases (resolved _ (List.getElem_mem more)).classify with
      ⟨other, skip⟩ | ⟨flow, packet, classId, thisLink, classified, hp, frame⟩
    · simp only [other, skip, bind_ok, add]
      exact proceed seen a counts
    simp only [thisLink, classified, lift, bind_ok, uncurry]
    generalize core.convert.num.FromUsizeU8.from classId = p at hp frame ⊢
    generalize packet.size_bytes = size at frame ⊢
    simp only [frame, index_slot _ p hp, bind_ok, bne_iff_ne, Ne, UScalar.eq_equiv,
      show (0#u64).val = 0 from rfl, add]
    rw [← List.singleton_append, ← List.append_assoc]
    have threshold : (monitors i p.val).xoff =
        (i.xoff_threshold_bytes.val[p.val]'(by simpa using hp)).val := word_at _ _ hp
    rw [← threshold]
    by_cases off : (monitors i p.val).xoff = 0
    · simp only [off, not_true_eq_false, ↓reduceIte]
      exact proceed _ _ (counts.disabled p.val size.val off)
    simp only [ite_eq_left off, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    have checked := U64.checked_add_bv_spec (a.val[p.val]'(by simpa using hp)) size
    cases result : U64.checked_add (a.val[p.val]'(by simpa using hp)) size with
    | none =>
      rw [result, ← word_at _ _ hp] at checked
      refine Or.inr ⟨⟨a, ?_⟩, Overflow.append ⟨p.val, hp, off, ?_⟩ _⟩
      · simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · rw [counts p.val hp, ite_eq_right off] at checked
        simpa [waiting_snoc] using checked
    | some total =>
      rw [result] at checked
      obtain ⟨updated, set, rfl⟩ :=
        Protocols.success (Array.update_spec a p total (by simpa using hp))
      simp only [bind_ok, set]
      exact proceed _ _ (counts.add off size.val total (by rw [word_at _ _ hp]; exact checked.2.1))
termination_by waiting.val.length - j.val
decreasing_by omega

theorem count_waiting_refines (waiting : Slice PayloadId)
    (resolved : ∀ id ∈ waiting.val, Resolved read ctx inventory id)
    {seen : List Frame} {a : Counters} (counts : Tally i seen a) :
    Counted (count_waiting read i waiting ctx a) i (seen ++ waiting.val.filterMap (waitingFrame inventory)) := by
  simpa only [count_waiting, show (0#usize).val = 0 from rfl, List.drop_zero] using
    count_from waiting resolved 0#usize (by simp) seen a counts

private theorem compare_lists (a b : List U64) (eq : a.length = b.length) :
    List.allM (fun pair : U64 × U64 => ok (decide (pair.1.val = pair.2.val))) (a.zip b) =
      ok (decide (a = b)) := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | simp at eq
  | cons x xs ih =>
    cases b with
    | nil => simp at eq
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using eq
      by_cases same : x = y
      · simp [same, ih ys len]
      · have diff := mt (UScalar.eq_equiv x y).mpr same
        simp [same, diff]
        rfl

theorem compare_counters (a b : Counters) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b =
      ok (decide (a.val ≠ b.val)) := by
  have eq : a.val.length = b.val.length := by simp
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (show a.length = b.length from eq)]
  simp [core.cmp.impls.PartialEqU64.ne, liftFun2, compare_lists _ _ eq]

end PfcControl.Admission
