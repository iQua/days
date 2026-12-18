import Batteries.Data.List.Basic
import LeanGuard.Days.MechanismEventLog
import Proof.Sort

namespace RateProof
open LeanGuard.Days.Semantics
open LeanGuard.Days.MechanismEventLog.RateLog

def rowState (w : Row) : Rate.State :=
  ⟨w.rateNumeratorBitsPerSecond, w.rateDenominator, w.pacingIntervalNs, w.packetSizeBytes,
    w.totalBytes, w.beforeBytesEmitted, w.beforeCreditQuanta⟩

/-- All local checks except the statuses and outputs of the tick. -/
def validInput (w : Row) : Prop :=
  w.key.phase = 1 ∧ 0 < w.pacingIntervalNs ∧ 0 < w.packetSizeBytes ∧ w.key.timeNs ≤ w.stopTimeNs ∧
  0 < w.rateNumeratorBitsPerSecond ∧ 0 < w.rateDenominator ∧
  Nat.gcd w.rateNumeratorBitsPerSecond w.rateDenominator = 1 ∧
  w.beforeBytesEmitted < w.totalBytes ∧ w.beforeNextTimeNs = w.key.timeNs ∧
  w.currentPacketSizeBytes = min w.packetSizeBytes (w.totalBytes - w.beforeBytesEmitted)

def validStatus (e : Nat) (v : Rate.Status) : Prop :=
  (v = .scheduled ∨ v = .blocked) ∧ (v == .scheduled) = decide (0 < e)

def packets (w : Row) (emitted : Nat) : Prop :=
  w.afterPacketsEmitted = w.beforePacketsEmitted + if emitted = 0 then 0 else 1

theorem require_then (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String Unit) :
    (LeanGuard.Shared.require line c msg >>= k) = .ok () ↔ c ∧ k () = .ok () := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem require_last (line : Nat) (c : Bool) (msg : String) :
    LeanGuard.Shared.require line c msg = .ok () ↔ c := by
  cases c
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

theorem reference_iff (w : Row) :
    let t := Rate.tick (rowState w) w.currentPacketSizeBytes w.key.timeNs w.stopTimeNs
    checkRow w = .ok () ↔
      validInput w ∧ validStatus t.emittedBytes w.beforeStatus ∧ packets w t.emittedBytes ∧
      w.afterBytesEmitted = t.state.emittedBytes ∧ w.afterCreditQuanta = t.state.creditQuanta ∧
      w.afterNextTimeNs = t.nextTimeNs.getD w.key.timeNs ∧ w.afterStatus = t.nextStatus := by
  simp only [checkRow, require_then, require_last, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, gt_iff_lt, validInput, validStatus, packets, rowState, and_assoc]
  iterate 8 (apply and_congr_right; intro)
  constructor
  · rintro ⟨active, time, size, emitted, count, bytes, credit, status, deadline⟩
    rw [time] at deadline
    exact ⟨time, size, active, emitted, count, bytes, credit, deadline, status⟩
  · rintro ⟨time, size, active, emitted, count, bytes, credit, deadline, status⟩
    rw [time]
    exact ⟨active, rfl, size, emitted, count, bytes, credit, status, deadline⟩

/-- Use exactly the sorted list consumed by the rate checker. -/
def sortedRows (rows : List Row) : List Row :=
  (rows.toArray.qsort (fun a b => decide (a.key < b.key))).toList

def source (w : Row) := (w.nodeId, w.flowId)

def belongs (id : Nat × Nat) (w : Row) : Bool :=
  w.nodeId = id.1 && w.flowId = id.2

def linked (a b : Row) : Prop := sameConfig a b ∧ continuous a b

private def chains (prev rows : List Row) : Prop :=
  ∀ id, ((prev.find? (belongs id)).toList ++ rows.filter (belongs id)).IsChain linked

private theorem member_iff (id : Nat × Nat) (w : Row) : belongs id w ↔ source w = id := by
  simp [belongs, source, Prod.ext_iff]

private theorem other_source (prev : List Row) (w : Row) (id : Nat × Nat) (other : source w ≠ id) :
    (w :: prev.filter (fun a => !sameSource a w)).find? (belongs id) =
      prev.find? (belongs id) := by
  have off : belongs id w = false := Bool.eq_false_iff.mpr (mt (member_iff id w).mp other)
  simp only [List.find?_cons, off, List.find?_filter]
  congr 1
  funext a
  by_cases ha : source a = id
  · have ne : source a ≠ source w := by rw [ha]; exact Ne.symm other
    have miss : sameSource a w = false :=
      Bool.eq_false_iff.mpr (mt (member_iff (source w) a).mp ne)
    simp [miss]
  · have miss := Bool.eq_false_iff.mpr (mt (member_iff id a).mp ha)
    simp [miss]

private theorem chains_cons (prev : List Row) (w : Row) (ws : List Row) :
    chains prev (w :: ws) ↔
      (∀ a, prev.find? (sameSource · w) = some a → linked a w) ∧
      chains (w :: prev.filter (fun a => !sameSource a w)) ws := by
  let prev' := w :: prev.filter (fun a => !sameSource a w)
  have own : ((prev.find? (belongs (source w))).toList ++
      (w :: ws).filter (belongs (source w))).IsChain linked ↔
      (∀ a, prev.find? (sameSource · w) = some a → linked a w) ∧
        ((prev'.find? (belongs (source w))).toList ++ ws.filter (belongs (source w))).IsChain linked := by
    have hit := (member_iff (source w) w).mpr rfl
    change _ ↔ (∀ a, prev.find? (belongs (source w)) = some a → linked a w) ∧ _
    simp only [prev', List.find?_cons, hit, List.filter_cons_of_pos, Option.toList_some,
      List.cons_append, List.nil_append]
    cases prev.find? (belongs (source w)) <;> simp [List.isChain_cons_cons]
  have other (id : Nat × Nat) (ne : source w ≠ id) :
      ((prev.find? (belongs id)).toList ++ (w :: ws).filter (belongs id)).IsChain linked ↔
        ((prev'.find? (belongs id)).toList ++ ws.filter (belongs id)).IsChain linked := by
    rw [List.filter_cons_of_neg (mt (member_iff id w).mp ne), other_source prev w id ne]
  constructor
  · intro h
    obtain ⟨edge, rest⟩ := own.mp (h (source w))
    refine ⟨edge, fun id => ?_⟩
    by_cases eq : source w = id
    · subst id; exact rest
    · exact (other id eq).mp (h id)
  · rintro ⟨edge, rest⟩ id
    by_cases eq : source w = id
    · subst id; exact own.mpr ⟨edge, rest _⟩
    · exact (other id eq).mpr (rest id)

private theorem bind_unit (m : Except String Unit) (k : Unit → Except String Unit) :
    (m >>= k) = .ok () ↔ m = .ok () ∧ k () = .ok () := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem continuity_iff (prev rows : List Row) :
    checkRows.continuity prev rows = .ok () ↔ chains prev rows := by
  induction rows generalizing prev with
  | nil =>
    rw [checkRows.continuity]
    refine iff_of_true rfl (fun id => ?_)
    cases prev.find? (belongs id) <;> simp
  | cons w ws ih =>
    rw [checkRows.continuity, chains_cons]
    cases prev.find? (sameSource · w) <;>
      simp [require_then, ih, linked, and_assoc]

private theorem keys_iff (rows : List Row) :
    canonicalize.check rows = .ok () ↔ rows.IsChain (fun a b => a.key < b.key) := by
  induction rows with
  | nil => exact iff_of_true rfl List.IsChain.nil
  | cons w ws ih =>
    cases ws with
    | nil => exact iff_of_true rfl (List.IsChain.singleton _)
    | cons x xs =>
      rw [canonicalize.check, require_then, List.isChain_cons_cons, ih]
      simp

private theorem all_rows (rows : List Row) :
    (forIn rows () (fun w _ => do checkRow w; pure (.yield ())) : Except String Unit) = .ok () ↔
      ∀ w ∈ rows, checkRow w = .ok () := by
  induction rows with
  | nil => exact iff_of_true rfl (by simp)
  | cons w ws ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind, bind_unit, ih, List.forall_mem_cons]

theorem check_iff (rows : List Row) :
    let sorted := sortedRows rows
    checkRows rows = .ok () ↔
      sorted.IsChain (fun a b => a.key < b.key) ∧
      (∀ id, (sorted.filter (belongs id)).IsChain linked) ∧
      ∀ w ∈ sorted, checkRow w = .ok () := by
  simp only [checkRows, canonicalize, sortedRows, bind_assoc, pure_bind, bind_unit,
    keys_iff, continuity_iff, all_rows, chains, List.find?_nil, Option.toList_none,
    List.nil_append, show (pure () : Except String Unit) = .ok () from rfl, and_true]

theorem sorted_perm (rows : List Row) : (sortedRows rows).Perm rows := by
  simpa [sortedRows] using Protocols.qsort_perm (fun a b : Row => decide (a.key < b.key)) rows.toArray

end RateProof
