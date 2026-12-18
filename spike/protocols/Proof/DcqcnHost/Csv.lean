import Proof.DcqcnHost.Replay
import Batteries.Tactic.OpenPrivate

open private LeanGuard.Shared.parseDataRows from LeanGuard.Shared.Csv

namespace DcqcnHostProof
open LeanGuard.Shared LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog

private theorem bind_success {α β : Type} {e : Except String α} {f : α → Except String β}
    {out : β} (h : (e >>= f) = .ok out) : ∃ x, e = .ok x ∧ f x = .ok out := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem word_bound (s : String) (n : Nat) (h : parseU64 s = .ok n) : n ≤ maxU64 := by
  rw [parseU64] at h
  obtain ⟨_, _, run⟩ := bind_success h
  split at run
  · rename_i le
    cases run
    exact le
  · contradiction

theorem parsed_row_widths (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String)
    (row : Row) (h : parseRow line idx fields = .ok row) : widths row := by
  rw [parseRow] at h
  split at h
  · cases h
    rename_i parsed
    iterate 5 obtain ⟨_, _, parsed⟩ := bind_success parsed
    obtain ⟨_, origin, parsed⟩ := bind_success parsed
    obtain ⟨_, _, parsed⟩ := bind_success parsed
    obtain ⟨_, seq, parsed⟩ := bind_success parsed
    obtain ⟨_, _, parsed⟩ := bind_success parsed
    obtain ⟨_, node, parsed⟩ := bind_success parsed
    obtain ⟨_, _, parsed⟩ := bind_success parsed
    obtain ⟨_, flow, parsed⟩ := bind_success parsed
    iterate 3 obtain ⟨_, _, parsed⟩ := bind_success parsed
    obtain ⟨_, bound, parsed⟩ := bind_success parsed
    repeat obtain ⟨_, _, parsed⟩ := bind_success parsed
    cases parsed
    exact ⟨word_bound _ _ bound, word_bound _ _ origin, word_bound _ _ seq,
      word_bound _ _ node, word_bound _ _ flow⟩
  · contradiction

private theorem data_widths (idx : Std.HashMap String Nat) (line : Nat)
    (data : List String) (acc rows : List Row)
    (initial : ∀ row ∈ acc, widths row)
    (h : LeanGuard.Shared.parseDataRows parseRow idx line data acc = .ok rows) :
    ∀ row ∈ rows, widths row := by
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

theorem parsed_widths (csv : String) (empty : Bool) (rows : List Row)
    (h : parseCsv csv empty = .ok rows) : ∀ row ∈ rows, widths row := by
  simp only [parseCsv, parseCsvRows] at h
  split at h
  · obtain ⟨idx, _, h⟩ := bind_success h
    split at h
    · split at h
      · contradiction
      · exact data_widths idx _ _ [] rows (by simp) h
    · contradiction
  · contradiction

theorem check_csv_iff (csv : String) :
    (parseCsv csv >>= checkRows) = .ok () ↔
      ∃ rows, parseCsv csv = .ok rows ∧ rows ≠ [] ∧ runRows {} rows := by
  constructor
  · intro h
    obtain ⟨rows, parsed, check⟩ := bind_success h
    exact ⟨rows, parsed, (check_rows_iff _).mp ⟨check, parsed_widths _ _ _ parsed⟩⟩
  · rintro ⟨rows, parsed, run⟩
    rw [parsed]
    exact ((check_rows_iff _).mpr run).1

theorem read_companion_iff (csv : String) (rows : List Row) :
    readCompanion csv = .ok rows ↔ parseCsv csv true = .ok rows ∧ runRows {} rows := by
  rw [readCompanion]
  cases parsed : parseCsv csv true with
  | error => exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  | ok data =>
    have bounds := parsed_widths _ _ _ parsed
    cases data with
    | nil =>
      constructor
      · intro h
        cases h
        exact ⟨rfl, trivial⟩
      · rintro ⟨h,_⟩
        cases h
        rfl
    | cons w tail =>
      change (checkRows (w :: tail) >>= fun _ => pure (w :: tail)) = .ok rows ↔ _
      constructor
      · intro h
        obtain ⟨⟨⟩, checked, h⟩ := bind_success h
        cases h
        exact ⟨rfl, ((check_rows_iff _).mp ⟨checked, bounds⟩).2⟩
      · rintro ⟨h, run⟩
        cases h
        rw [((check_rows_iff _).mpr ⟨List.cons_ne_nil _ _, run⟩).1]
        rfl

/-- Both files of trace mode, before CLI reporting and file IO. The
    additional CNP join is the unmodified independent LeanGuard check. -/
theorem check_trace_csv_iff (dcqcn cnps : String) :
    (do
      let rows ← parseCsv dcqcn
      let arrivals ← inRole "cnp" (parseCnpCsv cnps)
      checkTrace rows arrivals) = .ok () ↔
      ∃ rows arrivals, parseCsv dcqcn = .ok rows ∧ parseCnpCsv cnps = .ok arrivals ∧
        rows ≠ [] ∧ runRows {} rows ∧ checkCnpJoin rows arrivals = .ok () := by
  constructor
  · intro h
    obtain ⟨rows, parsed, h⟩ := bind_success h
    obtain ⟨arrivals, parsedCnp, checked⟩ := bind_success h
    have ok : parseCnpCsv cnps = .ok arrivals := by
      unfold inRole at parsedCnp
      cases how : parseCnpCsv cnps <;> rw [how] at parsedCnp
      · contradiction
      · exact parsedCnp
    exact ⟨rows, arrivals, parsed, ok,
      (check_trace_iff _ _).mp ⟨checked, parsed_widths _ _ _ parsed⟩⟩
  · rintro ⟨rows, arrivals, parsed, parsedCnp, run⟩
    rw [parsed, parsedCnp]
    exact ((check_trace_iff _ _).mpr run).1

end DcqcnHostProof
