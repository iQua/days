import Proof.Round.Records

namespace RoundProof.Drr

open Aeneas.Std (U64 U128 Slice)
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.MechanismEventLog
open RustRound.model RustRound.event RustRound.image

/-- Remaining credit after the debit and possible drain, using the
    caller's physical queue or the log's projection. -/
def residual (s : State) (v : Nat) (p : Packet) (waiting : List Packet) : Nat :=
  if nonempty s.count (v % s.count) p waiting then
    (paid s v)[v % s.count]! - p.sizeBytes
  else 0

def after (s : State) (v : Nat) (p : Packet) (waiting : List Packet) : List Nat :=
  ((paid s v).set! (v % s.count) (residual s v p waiting)).toList

theorem after_size (s : State) (v : Nat) (p : Packet) (waiting : List Packet) :
    (after s v p waiting).length = s.credit.size := by
  rw [after, Array.length_toList, Array.size_set!, paid_size]

theorem service_projection_iff (s : State) (v : Nat) (p : Packet)
    (waiting eligible : List Packet) (count : 0 < s.count) (width : s.credit.size = s.count) :
    after s v p waiting = after s v p eligible ↔
      (paid s v)[v % s.count]! ≤ p.sizeBytes ∨
      nonempty s.count (v % s.count) p waiting = nonempty s.count (v % s.count) p eligible := by
  have inside : v % s.count < (paid s v).size := by
    rw [paid_size, width]
    exact Nat.mod_lt _ count
  have equal : after s v p waiting = after s v p eligible ↔
      residual s v p waiting = residual s v p eligible := by
    constructor
    · intro agree
      have eq := congrArg List.toArray agree
      simp only [after, Array.toArray_toList] at eq
      have val := congrArg (fun x : Balances => x[v % s.count]!) eq
      simpa only [Array.getElem!_set!_self _ _ _ inside] using val
    · intro same
      rw [after, same]
      rfl
  rw [equal, residual, residual]
  cases nonempty s.count (v % s.count) p waiting <;>
    cases nonempty s.count (v % s.count) p eligible <;> simp <;> omega

variable {q d : Vec U64} {cursor : U64} {xs : Slice PacketDescriptor} {v : Nat} {p : Packet}

/-- Exact check of any proposed result in a service-only log. -/
theorem row_iff (line : Nat) (k : EventKey) (node queue selected : U64)
    (scans : U128) (final : DrrSchedulerState)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p) :
    let s := machine q d cursor xs
    let record := drrRecord k node queue ⟨q, d, cursor⟩ final scans xs selected
    DrrLog.checkRow (drrRow line record) = .ok () ↔
      k.phase.val = 2 ∧ Fits s v ∧ p.id = selected.val ∧ v - cursor.val = scans.val ∧
      after s v p (xs.val.map packet) = values final.deficits_bytes ∧
      v % q.len.val = final.current_class.val := by
  have pos : (values q).length > 0 := Nat.zero_lt_of_lt wf.1
  have len : (after (machine q d cursor xs) v p (xs.val.map packet)).length =
      (values q).length := by rw [after_size]; simp only [machine, List.size_toArray, wf.2.1]
  dsimp only
  simp only [DrrLog.checkRow, drrRow, drrRecord, key, (classes_refines q).2,
    (snapshot_refines xs).2, require_then, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, pos, wf.2.1,
    schedule_at_first _ _ wf first, served, true_and, and_true]
  by_cases fit : Fits (machine q d cursor xs) v
  · simp only [ite_eq_left fit, bind_success, finish,
      require_then, require_ok, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨phase, _, _, _, h⟩
      exact ⟨phase, fit, h⟩
    · rintro ⟨phase, _, id, step, balances, i⟩
      have width := congrArg List.length balances
      exact ⟨phase, width.symm.trans len, wf.2.2, ⟨word_entries d, word_entries q⟩,
        id, step, balances, i⟩
  · simp only [fit, ↓reduceIte, false_and, and_false, bind_failure, reduceCtorEq]

end RoundProof.Drr

namespace RoundProof.Wrr

open Aeneas.Std (U64 Slice)
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.MechanismEventLog
open RustRound.model RustRound.event RustRound.image

/-- An accepted WRR service snapshot reports exactly the selected
    payload, class and complete sent vector of the visit loop. -/
theorem row_iff (line : Nat) (k : EventKey) (node queue selected : U64)
    (initial final : WrrSchedulerState) (xs : Slice PacketDescriptor)
    (wf : Valid (values initial.weights) (values initial.packets_sent_in_round)
      initial.current_class.val) :
    let n := initial.weights.len
    let record := wrrRecord k node queue initial final xs selected
    WrrLog.checkRow (wrrRow line record) = .ok () ↔
      k.phase.val = 2 ∧ ∃ p, p.id = selected.val ∧
        visit (modelHeads xs n) (values initial.weights).toArray n.val
          (2 * n.val) (values initial.packets_sent_in_round).toArray initial.current_class.val =
            some (p, final.current_class.val, values final.packets_sent_in_round) := by
  have pos : (values initial.weights).length > 0 := Nat.zero_lt_of_lt wf.1
  have current : initial.current_class.val < initial.weights.len.val := by
    rw [← length_eq]
    exact wf.1
  dsimp only
  simp only [WrrLog.checkRow, wrrRow, wrrRecord, key, (classes_refines initial.weights).2,
    (snapshot_refines xs).2, require_then, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, pos, wf.2.1, true_and, and_true,
    schedule_refines _ _ _ _ _ _ _ (length_eq _) (heads_refine xs initial.weights.len) wf]
  cases h : visit (modelHeads xs initial.weights.len) (values initial.weights).toArray
      initial.weights.len.val (2 * initial.weights.len.val)
      (values initial.packets_sent_in_round).toArray initial.current_class.val with
  | none => simp only [output, bind_failure, reduceCtorEq, and_false, exists_false]
  | some pick =>
    obtain ⟨p, i, after⟩ := pick
    obtain ⟨_, _, width⟩ := location current h
    rw [List.size_toArray, wf.2.1] at width
    simp only [output, bind_success, require_then, require_ok, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨phase, _, _, id, eq, cls⟩
      exact ⟨phase, p, id, rfl, cls, eq⟩
    · rintro ⟨phase, packet, id, rfl, cls, eq⟩
      exact ⟨phase, eq ▸ width, wf.2.2, id, eq, cls⟩

end RoundProof.Wrr
