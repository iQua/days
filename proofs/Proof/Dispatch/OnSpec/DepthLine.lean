import Proof.Dispatch.OnSpec.Depth

/-! # Reading back the updated waiting interval of a port -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model SwitchArm Assembly

variable {ps : List PortRow} {p w : PortRow} {i j : Nat} {line : List Seen} {v : Seen}

theorem offset_set (found : ps[j]? = some p) (w : PortRow) :
    PortRow.offset (ps.set j w) j = PortRow.offset ps j := by
  obtain ⟨l, r, size, split, written⟩ := PortRow.focus found
  rw [PortRow.offset, PortRow.offset, written, split, ← size, List.take_left, List.take_left]

theorem same_interval (found : ps[j]? = some p) (size : w.queue.length = p.queue.length) :
    waitingAt (ps.set j w) j w line = waitingAt ps j p line := by
  rw [waitingAt, offset_set found, size]; rfl

theorem PortPairs.bound {s : RoleState Rows .switch} (paired : PortPairs s) (layout : s.privateState.layout = some ps)
    (j : Nat) : PortRow.offset ps j ≤ s.privateState.waiting.length := by
  obtain ⟨ok, f, mapped⟩ := paired
  rw [mapped, List.length_map, (ok _ layout).1]
  have split : PortRow.waiting ps = PortRow.waiting (ps.take j) ++ PortRow.waiting (ps.drop j) := by
    simp only [PortRow.waiting_eq, ← List.flatMap_append, List.take_append_drop]
  rw [split, List.length_append]
  exact Nat.le_add_right ..

private theorem interval (p : PortRow) (fits : PortRow.offset ps j ≤ line.length) :
    ∃ l r, l.length = PortRow.offset ps j ∧ line = l ++ (waitingAt ps j p line ++ r) := by
  let start := PortRow.offset ps j
  refine ⟨line.take start, line.drop (start + p.queue.length), ?_, ?_⟩
  · exact (List.length_take ..).trans (Nat.min_eq_left fits)
  · unfold waitingAt
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem interval_erase (found : ps[j]? = some p)
    (fits : PortRow.offset ps j ≤ line.length) (length : (waitingAt ps j p line).length = p.queue.length)
    (size : w.queue.length = p.queue.length - 1) (valid : i < p.queue.length) :
    waitingAt (ps.set j w) j w (line.eraseIdx (PortRow.offset ps j + i)) =
      (waitingAt ps j p line).eraseIdx i := by
  obtain ⟨l, r, start, order⟩ := interval p fits
  have inside : i < (waitingAt ps j p line).length := length.symm ▸ valid
  have len : ((waitingAt ps j p line).eraseIdx i).length = w.queue.length := by
    rw [List.length_eraseIdx_of_lt inside, length, size]
  have edit := PortRow.erase_local l (waitingAt ps j p line) r inside
  rw [← order, start] at edit
  rw [edit, waitingAt, offset_set found, ← start, List.drop_left, ← len, List.take_left]

theorem interval_insert (found : ps[j]? = some p)
    (fits : PortRow.offset ps j ≤ line.length) (length : (waitingAt ps j p line).length = p.queue.length)
    (size : w.queue.length = p.queue.length + 1) (valid : i ≤ p.queue.length) :
    waitingAt (ps.set j w) j w (line.insertIdx (PortRow.offset ps j + i) v) =
      (waitingAt ps j p line).insertIdx i v := by
  obtain ⟨l, r, start, order⟩ := interval p fits
  have inside : i ≤ (waitingAt ps j p line).length := length.symm ▸ valid
  have len : ((waitingAt ps j p line).insertIdx i v).length = w.queue.length := by
    rw [List.length_insertIdx_of_le_length inside, length, size]
  have edit := PortRow.insert_local l (waitingAt ps j p line) r v inside
  rw [← order, start] at edit
  rw [edit, waitingAt, offset_set found, ← start, List.drop_left, ← len, List.take_left]

theorem erase_volume (found : line[i]? = some v) :
    volume line = volume (line.eraseIdx i) + sizeOfCopy v := by
  induction line generalizing i with
  | nil => simp at found
  | cons a l ih =>
    cases i with
    | zero =>
      cases Option.some.inj found
      simp [volume, Nat.add_comm]
    | succ i =>
      have rest := ih (i := i) found
      unfold volume at rest ⊢
      simp [rest, Nat.add_assoc]

theorem insert_volume (inside : i ≤ line.length) (v : Seen) :
    volume (line.insertIdx i v) = volume line + sizeOfCopy v := by
  induction line generalizing i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero inside
    simp [volume, this]
  | cons a l ih =>
    cases i with
    | zero => simp [volume, Nat.add_comm]
    | succ i =>
      have rest := ih (i := i) (Nat.le_of_succ_le_succ inside)
      unfold volume at rest ⊢
      simp [rest, Nat.add_assoc]

end DispatchProof.OnSpec
