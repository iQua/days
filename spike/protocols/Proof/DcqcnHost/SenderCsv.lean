import Proof.DcqcnHost.Chain
import Proof.DcqcnHost.Csv
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open LeanGuard.Shared LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row readCompanion)
open private LeanGuard.Shared.parseDataRows from LeanGuard.Shared.Csv
open private DcqcnHostProof.bind_success from Proof.DcqcnHost.Caller

private theorem parsed_u64 (s : String) (n : Nat) (h : parseU64 s = .ok n) :
    n ≤ LeanGuard.Days.Dcqcn.maxU64 := by
  rw [parseU64, parseBounded] at h
  obtain ⟨x, _, ok⟩ := DcqcnHostProof.bind_success h
  split at ok
  · rename_i le
    cases ok
    exact le
  · contradiction

private theorem parsed_key (idx : Std.HashMap String Nat) (fields : Array String)
    (k : DaysExecutor.EventKey) (ok : parseKey idx fields = .ok k) :
    k.timeNs ≤ LeanGuard.Days.Dcqcn.maxU64 ∧
    k.originNode ≤ LeanGuard.Days.Dcqcn.maxU64 ∧ k.originSeq ≤ LeanGuard.Days.Dcqcn.maxU64 := by
  unfold parseKey at ok
  obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
  obtain ⟨_, time, ok⟩ := DcqcnHostProof.bind_success ok
  iterate 3 obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
  obtain ⟨_, node, ok⟩ := DcqcnHostProof.bind_success ok
  obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
  obtain ⟨_, seq, ok⟩ := DcqcnHostProof.bind_success ok
  cases ok
  exact ⟨parsed_u64 _ _ time, parsed_u64 _ _ node, parsed_u64 _ _ seq⟩

private theorem sender_header (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String)
    (w : SenderRow) (ok : parseSenderRow line idx fields = .ok w) :
    senderWidths w := by
  unfold parseSenderRow at ok
  unfold withLine at ok
  split at ok
  · cases ok
    rename_i header
    iterate 16 obtain ⟨_, _, header⟩ := DcqcnHostProof.bind_success header
    extract_lets rest at header
    have read : ∃ cls, rest cls = .ok w := by
      clear_value rest
      split at header <;> obtain ⟨x, parsed, cont⟩ := DcqcnHostProof.bind_success header <;>
        exact ⟨x, cont⟩
    obtain ⟨cls, read⟩ := read
    unfold rest at read
    iterate 10 obtain ⟨_, _, read⟩ := DcqcnHostProof.bind_success read
    extract_lets finish at read
    have fieldsOk : ∃ emission, finish emission = .ok w := by
      clear_value finish
      split at read <;> obtain ⟨x, parsed, cont⟩ := DcqcnHostProof.bind_success read <;>
        exact ⟨x, cont⟩
    obtain ⟨emission, final⟩ := fieldsOk
    unfold finish at final
    obtain ⟨k, keyOk, final⟩ := DcqcnHostProof.bind_success final
    obtain ⟨_, _, final⟩ := DcqcnHostProof.bind_success final
    obtain ⟨_, node, final⟩ := DcqcnHostProof.bind_success final
    obtain ⟨_, _, final⟩ := DcqcnHostProof.bind_success final
    obtain ⟨_, flow, final⟩ := DcqcnHostProof.bind_success final
    repeat obtain ⟨_, _, final⟩ := DcqcnHostProof.bind_success final
    cases final
    obtain ⟨time, origin, seq⟩ := parsed_key idx fields k keyOk
    exact ⟨time, origin, seq, parsed_u64 _ _ node, parsed_u64 _ _ flow⟩
  · contradiction

private theorem data_widths (idx : Std.HashMap String Nat) (line : Nat)
    (data : List String) (acc rows : List SenderRow)
    (initial : ∀ w ∈ acc, senderWidths w)
    (read : LeanGuard.Shared.parseDataRows parseSenderRow idx line data acc = .ok rows) :
    ∀ w ∈ rows, senderWidths w := by
  induction data generalizing line acc with
  | nil =>
    rw [LeanGuard.Shared.parseDataRows] at read
    cases read
    simpa using initial
  | cons first rest ih =>
    rw [LeanGuard.Shared.parseDataRows] at read
    obtain ⟨row, parsed, tail⟩ := DcqcnHostProof.bind_success read
    exact ih _ (row :: acc) (List.forall_mem_cons.mpr
      ⟨sender_header _ _ _ _ parsed, initial⟩) tail

theorem parsed_sender_widths (csv : String) (rows : List SenderRow)
    (parsed : parseSenderCsv csv = .ok rows) :
    ∀ w ∈ rows, senderWidths w := by
  simp only [parseSenderCsv, parseCsvRows] at parsed
  split at parsed
  · obtain ⟨idx, _, parsed⟩ := DcqcnHostProof.bind_success parsed
    split at parsed
    · split at parsed
      · contradiction
      · exact data_widths idx _ _ [] rows (by simp) parsed
    · contradiction
  · contradiction

theorem sender_csv_pair (stop horizon : Option Nat) (senders controllers : String)
    (rows : List SenderRow) (dc : List Row)
    (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))
    (latest : Nat) (parsed : parseSenderCsv senders = .ok rows)
    (validated : readCompanion controllers = .ok dc)
    (checked : checkSenderRows stop horizon rows dc pfc latest = .ok ()) :
    ∀ z ∈ rows, pairExecution z rows dc := by
  exact checked_pair stop horizon rows dc pfc latest checked
    ((read_companion_iff controllers dc).mp validated).2 (parsed_sender_widths _ _ parsed)

private theorem trace_includes_sender (stop horizon : Option Nat) (rows : List SenderRow)
    (receiver : List ReceiverRow) (dc : List Row)
    (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))
    (checked : checkTrace stop horizon rows receiver dc pfc = .ok ()) :
    ∃ latest, checkSenderRows stop horizon rows dc pfc latest = .ok () := by
  unfold checkTrace at checked
  obtain ⟨_, _, checked⟩ := DcqcnHostProof.bind_success checked
  extract_lets joined bounded at checked
  have later : bounded () = .ok () := by
    split at checked
    · obtain ⟨_, _, passed⟩ := DcqcnHostProof.bind_success checked
      exact passed
    · exact checked
  unfold bounded at later
  have run : joined () = .ok () := by
    split at later
    · obtain ⟨_, _, passed⟩ := DcqcnHostProof.bind_success later
      exact passed
    · exact later
  unfold joined at run
  obtain ⟨⟨⟩, sender, _⟩ := DcqcnHostProof.bind_success run
  exact ⟨_, sender⟩

theorem trace_csv_pair (stop horizon : Option Nat) (senders controllers : String)
    (rows : List SenderRow) (receiver : List ReceiverRow) (dc : List Row)
    (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))
    (parsed : parseSenderCsv senders = .ok rows)
    (validated : readCompanion controllers = .ok dc)
    (checked : checkTrace stop horizon rows receiver dc pfc = .ok ()) :
    ∀ z ∈ rows, pairExecution z rows dc := by
  obtain ⟨latest, sender⟩ := trace_includes_sender stop horizon rows receiver dc pfc checked
  exact sender_csv_pair stop horizon senders controllers rows dc pfc latest parsed validated
    sender

end DcqcnHostProof
