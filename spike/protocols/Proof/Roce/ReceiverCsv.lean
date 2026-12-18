import Proof.Roce.Interleave
import Batteries.Tactic.OpenPrivate

open private LeanGuard.Shared.parseDataRows from LeanGuard.Shared.Csv

namespace RoceProof

open LeanGuard.Shared LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

private theorem bind_success {α β : Type} {e : Except String α} {f : α → Except String β}
    {out : β} (h : (e >>= f) = .ok out) : ∃ x, e = .ok x ∧ f x = .ok out := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem with_line_success {α : Type} {e : Except String α} {out : α} {line : Nat}
    (h : withLine line e = .ok out) : e = .ok out := by
  cases e with
  | error => contradiction
  | ok x => exact h

private theorem word_bound (s : String) (n : Nat) (h : parseU64 s = .ok n) : n ≤ maxU64 := by
  rw [parseU64, parseBounded] at h
  obtain ⟨v, _, run⟩ := bind_success h
  split at run
  · rename_i le
    cases run
    exact le
  · contradiction

private theorem key_bound (idx : Std.HashMap String Nat) (fields : Array String)
    (key : DaysExecutor.EventKey) (h : parseKey idx fields = .ok key) : key.timeNs ≤ maxU64 := by
  rw [parseKey] at h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨time, parsed, h⟩ := bind_success h
  repeat obtain ⟨_, _, h⟩ := bind_success h
  cases h
  exact word_bound _ _ parsed

theorem parsed_row_widths (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String)
    (row : ReceiverRow) (h : parseReceiverRow line idx fields = .ok row) :
    receiverWidths row := by
  rw [parseReceiverRow] at h
  have h := with_line_success h
  obtain ⟨key, hk, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨flow, hf, h⟩ := bind_success h
  repeat obtain ⟨_, _, h⟩ := bind_success h
  cases h
  exact ⟨word_bound _ _ hf, key_bound _ _ _ hk⟩

private theorem data_widths (idx : Std.HashMap String Nat) (line : Nat)
    (data : List String) (acc rows : List ReceiverRow)
    (initial : ∀ row ∈ acc, receiverWidths row)
    (h : LeanGuard.Shared.parseDataRows parseReceiverRow idx line data acc = .ok rows) :
    ∀ row ∈ rows, receiverWidths row := by
  induction data generalizing line acc with
  | nil =>
    rw [LeanGuard.Shared.parseDataRows] at h
    cases h
    simpa using initial
  | cons first rest ih =>
    rw [LeanGuard.Shared.parseDataRows] at h
    obtain ⟨row, parsed, tail⟩ := bind_success h
    exact ih _ (row :: acc) (List.forall_mem_cons.mpr
      ⟨parsed_row_widths _ _ _ _ parsed, initial⟩) tail

theorem parsed_receiver_widths (csv : String) (allowEmpty : Bool) (rows : List ReceiverRow)
    (h : parseReceiverCsv csv allowEmpty = .ok rows) :
    ∀ row ∈ rows, receiverWidths row := by
  simp only [parseReceiverCsv, parseCsvRows] at h
  split at h
  · obtain ⟨idx, _, h⟩ := bind_success h
    split at h
    · split at h
      · contradiction
      · exact data_widths idx _ _ [] rows (by simp) h
    · contradiction
  · contradiction

/-- End-to-end for the receiver CSV reader and its checker, without
    extra bounds on the supplied text or on the parser's output. -/
theorem check_receiver_csv_iff (csv : String) (allowEmpty : Bool) :
    (parseReceiverCsv csv allowEmpty >>= checkReceiverRows) = .ok () ↔
      ∃ rows, parseReceiverCsv csv allowEmpty = .ok rows ∧
      rows.IsChain (fun a b => a.key < b.key) ∧
      (∀ node, (feedbackAt node rows).Pairwise (· < ·)) ∧
      ∀ id, runReceiver none (flowRows id rows) := by
  constructor
  · intro h
    obtain ⟨rows, parsed, checked⟩ := bind_success h
    exact ⟨rows, parsed, (check_receiver_by_flow_iff rows
      (parsed_receiver_widths _ _ _ parsed)).mp checked⟩
  · rintro ⟨rows, parsed, replay⟩
    rw [parsed]
    exact (check_receiver_by_flow_iff rows (parsed_receiver_widths _ _ _ parsed)).mpr replay

end RoceProof
