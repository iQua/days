import Proof.Dispatch.OnSpec.DepthLine

/-! # A service charges only its own class -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model SwitchArm Assembly Completion SwitchReady

variable {q u : image.SwitchQueueState} {k : Kept} {line : List Seen} {i id : Nat}
  {time : Option Nat} {d : image.PacketDescriptor}

private theorem debit {a b : U64} {n : Nat} (sum : a.val = n + b.val) :
    ∃ m, U64.checked_sub a b = some m ∧ m.val = n := by
  have spec := U64.checked_sub_bv_spec a b
  cases step : U64.checked_sub a b with
  | none => rw [step] at spec; omega
  | some m => rw [step] at spec; exact ⟨m, rfl, by rw [spec.2.1]; omega⟩

theorem debit_data {b : U64} (wait : line[i]? = some (some (time, d)))
    (read : k.bytes.bind (·.val[0]?) = some b) (size : b.val = volume line) :
    ∃ m, (charged k.bytes line i).bind (·.val[0]?) = some m ∧ m.val = volume (line.eraseIdx i) := by
  obtain ⟨v, some', first⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨m, sub, val⟩ := debit (b := d.size_bytes) (size.trans (erase_volume wait))
  refine ⟨m, ?_, val⟩
  simp only [charged, some', wait, first, sub, Option.bind_some, alloc.vec.Vec.set, alloc.vec.Vec.from_val]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp first).1

private theorem debit_high (many : (high q.pfc).length ≠ 0)
    (state : (AdaptiveArm.high q).val = volume (line.take (high q.pfc).length))
    (head : line[0]? = some (some (time, d))) :
    (AdaptiveArm.high {q with pfc := shortened d.size_bytes q.pfc}).val =
      volume ((line.eraseIdx 0).take (high q.pfc).tail.length) := by
  obtain ⟨t, which⟩ : ∃ t, trimOf q.pfc = some t := by
    cases h : trimOf q.pfc with
    | some t => exact ⟨_, rfl⟩
    | none => exact (many (by rw [AdaptiveArm.high_list, h]; rfl)).elim
  obtain ⟨n, size⟩ : ∃ n, (high q.pfc).length = n + 1 := ⟨(high q.pfc).length - 1, by omega⟩
  have value : t.high_bytes.val = volume ((line.eraseIdx 0).take n) + d.size_bytes.val := by
    rw [AdaptiveArm.high, which, size] at state
    cases line with
    | nil => cases head
    | cons a xs =>
      cases Option.some.inj head
      simp [volume, sizeOfCopy, Nat.add_comm] at state ⊢
      exact state
  obtain ⟨m, ran, val⟩ := debit value
  simp only [AdaptiveArm.high, trim_shortened _ which, Option.map_some, Option.getD_some, shorter,
    ran, val, List.length_tail, size, Nat.add_sub_cancel]

theorem Totals.picked (counts : Totals k line) (one : k.queues = [q])
    (pick : Picked k q line i id u) (wait : line[i]? = some (some (time, d))) :
    Totals { leaving k line i with queues := [u], bytes := if SwitchArm.headers k = 0 then charged k.bytes line i else k.bytes } (line.eraseIdx i) := by
  obtain ⟨q', same, fit, state, b, read, size⟩ := counts
  cases List.singleton_inj.mp (same.symm.trans one)
  have cut : SwitchArm.headers k = (high q.pfc).length := by rw [SwitchArm.headers, one]
  simp only [Picked, cut] at pick
  split at pick
  · rename_i empty
    have control := data_control pick
    rw [empty, List.drop_zero] at size
    obtain ⟨m, sub, val⟩ := debit_data wait read size
    refine ⟨u, rfl, ?_⟩
    simp only [control, cut, empty, ↓reduceIte, Nat.zero_le, true_and, List.drop_zero, List.take_zero]
    exact ⟨by rw [AdaptiveArm.high, control]; rw [empty, List.take_zero] at state; exact state, m, sub, val⟩
  · rename_i nonempty
    obtain ⟨rfl, _, _, first, rfl⟩ := pick
    cases Option.some.inj (first.symm.trans wait)
    refine ⟨_, rfl, ?_⟩
    simp only [cut, nonempty, ↓reduceIte, high_shortened]
    refine ⟨?_, debit_high nonempty state wait, b, read, ?_⟩
    · simp only [List.length_tail, List.eraseIdx_zero]; omega
    · rwa [List.length_tail, List.eraseIdx_zero, ← List.drop_one, List.drop_drop,
        show 1 + ((high q.pfc).length - 1) = (high q.pfc).length by omega]

end DispatchProof.OnSpec
