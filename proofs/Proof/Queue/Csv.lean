import Proof.Queue.Input
import Batteries.Tactic.OpenPrivate

open private LeanGuard.Shared.parseDataRows from LeanGuard.Shared.Csv

namespace EcnProof

open LeanGuard.Shared LeanGuard.Days.AqmEventLog
open Aeneas Aeneas.Std RustTime

private theorem read_ok {α β : Type} {e : Except String α} {f : α → Except String β}
    {out : β} (h : (e >>= f) = .ok out) : ∃ x, e = .ok x ∧ f x = .ok out := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

theorem packet_kind_exists (s x : String) (h : parsePacketKind s = .ok x) :
    ∃ k, kindName k = x := by
  rw [parsePacketKind] at h
  obtain ⟨b, accepted, eq⟩ := read_ok h
  cases eq
  unfold dataKind at accepted
  split at accepted
  · exact ⟨.Data, rfl⟩
  · exact ⟨.TcpData ⟨0#u64, 0#u64, false⟩, rfl⟩
  · exact ⟨.RoceData ⟨0#u64, 0#u64, false⟩, rfl⟩
  · exact ⟨.SwiftData ⟨0#u64, 0#u64, false, false⟩, rfl⟩
  · exact ⟨.HpccData ⟨0#u64, 0#u64, 0#u32, false⟩, rfl⟩
  · exact ⟨.FalconData ⟨0#u32, false, false, 0#u64⟩, rfl⟩
  · exact ⟨.RoceTrimmed ⟨0#u64, 0#u64, false, false⟩, rfl⟩
  · exact ⟨.Feedback, rfl⟩
  · exact ⟨.TcpAck ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.Pfc ⟨0#u64, 0#u8, false⟩, rfl⟩
  · exact ⟨.RoceAck ⟨0#u64, 0#u64, 0#u32, false⟩, rfl⟩
  · exact ⟨.RoceNack ⟨0#u64, 0#u64, 0#u32, false⟩, rfl⟩
  · exact ⟨.RoceSelectiveAck ⟨0#u64, 0#u64, 0#i32, 0#u16, false⟩, rfl⟩
  · exact ⟨.RoceSelectiveNack ⟨0#u64, 0#u64, 0#u32, false, .Missing, false⟩, rfl⟩
  · exact ⟨.RocePacingTimer, rfl⟩
  · exact ⟨.HpccAck ⟨0#u64, 0#u64, 0#u32, false⟩, rfl⟩
  · exact ⟨.HpccNack ⟨0#u64, 0#u64, 0#u32, false⟩, rfl⟩
  · exact ⟨.HpccPacingTimer, rfl⟩
  · exact ⟨.StageNotify, rfl⟩
  · exact ⟨.SwiftAck ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.SwiftNack ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.SwiftResourceNack ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.SwiftPacingTimer, rfl⟩
  · exact ⟨.SwiftDrainTimer, rfl⟩
  · exact ⟨.RoceNsccAck ⟨0#u64, 0#u32, 0#u32, 0#u64⟩, rfl⟩
  · exact ⟨.TcpSackAck ⟨0#u64, 0#u64, 0#u8⟩, rfl⟩
  · exact ⟨.FalconAck ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.FalconExtendedAck ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.FalconNack ⟨0#u64, 0#u64, 0#u64⟩, rfl⟩
  · exact ⟨.FalconPacingTimer, rfl⟩
  · exact ⟨.FalconAckTimer, rfl⟩
  · exact ⟨.TcpPacingTimer, rfl⟩
  · contradiction

theorem parsed_kind (line : Nat) (idx : _root_.Std.HashMap String Nat) (fields : Array String)
    (r : Row) (h : parseRow line idx fields = .ok r) : kindPresent r := by
  rw [parseRow] at h
  split at h
  · rename_i row parsed
    cases h
    -- Seven numeric columns each bind a field and its parsed number.
    iterate 15 obtain ⟨_, _, parsed⟩ := read_ok parsed
    obtain ⟨k, kind, parsed⟩ := read_ok parsed
    repeat obtain ⟨_, _, parsed⟩ := read_ok parsed
    cases parsed
    exact packet_kind_exists _ k kind
  · contradiction

private theorem data_kinds (idx : _root_.Std.HashMap String Nat) (line : Nat)
    (data : List String) (acc rows : List Row) (initial : ∀ r ∈ acc, kindPresent r)
    (h : LeanGuard.Shared.parseDataRows parseRow idx line data acc = .ok rows) :
    ∀ r ∈ rows, kindPresent r := by
  induction data generalizing line acc with
  | nil =>
    rw [LeanGuard.Shared.parseDataRows] at h
    cases h
    simpa using initial
  | cons first rest ih =>
    rw [LeanGuard.Shared.parseDataRows] at h
    obtain ⟨r, read, run⟩ := read_ok h
    exact ih _ (r :: acc) (List.forall_mem_cons.mpr ⟨parsed_kind _ _ _ _ read, initial⟩) run

theorem csv_kinds (content : String) (rows : List Row) (parsed : parseCsv content = .ok rows) :
    ∀ r ∈ rows, kindPresent r := by
  simp only [parseCsv, parseCsvRows] at parsed
  split at parsed
  · obtain ⟨idx, _, parsed⟩ := read_ok parsed
    split at parsed
    · split at parsed
      · contradiction
      · exact data_kinds idx _ _ [] rows (by simp) parsed
    · contradiction
  · contradiction

end EcnProof
