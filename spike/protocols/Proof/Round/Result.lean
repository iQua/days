import Proof.Round.History

namespace RoundProof.Drr

open Aeneas.Std (U64 U128 Slice)
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.MechanismEventLog
open RustRound.model RustRound.event RustRound.image

variable {q d : Vec U64} {cursor : U64} {xs : Slice PacketDescriptor} {v : Nat} {p : Packet}

/-- The service-only checker has no visibility into paused backlog.
    Even different drain predicates agree if the debit clears the grant. -/
theorem physical_row_iff (line : Nat) (k : EventKey) (node queue selected : U64)
    (scans : U128) (final : DrrSchedulerState) (waiting : List Packet)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p) (fits : Fits (machine q d cursor xs) v)
    (payload : p.id = selected.val) (steps : v - cursor.val = scans.val)
    (credit : after (machine q d cursor xs) v p waiting = values final.deficits_bytes)
    (current : v % q.len.val = final.current_class.val) :
    let s := machine q d cursor xs
    let record := drrRecord k node queue ⟨q, d, cursor⟩ final scans xs selected
    DrrLog.checkRow (drrRow line record) = .ok () ↔
      k.phase.val = 2 ∧ (p.sizeBytes = (paid s v)[v % s.count]! ∨
        nonempty s.count (v % s.count) p waiting =
        nonempty s.count (v % s.count) p (xs.val.map packet)) := by
  let s := machine q d cursor xs
  have valid := machine_valid wf xs
  have width : s.credit.size = s.count := by
    simp only [s, machine, List.size_toArray, length_eq, machine_width wf]
  have same : (paid s v)[v % s.count]! ≤ p.sizeBytes ↔
      p.sizeBytes = (paid s v)[v % s.count]! := by
    have le : p.sizeBytes ≤ (paid s v)[v % s.count]! := no_underflow valid first width
    omega
  have row := row_iff line k node queue selected scans final wf first
  dsimp only at row ⊢
  rw [row]
  refine and_congr_right fun _ => ?_
  have view := service_projection_iff s v p waiting (xs.val.map packet)
    (Nat.zero_lt_of_lt valid.1) width
  rw [same] at view
  rw [← view]
  constructor
  · rintro ⟨_, _, _, balances, _⟩
    exact credit.trans balances.symm
  · intro agree
    exact ⟨fits, payload, steps, agree.symm.trans credit, current⟩

theorem record_step_iff (line : Nat) (k : EventKey) (node queue selected : U64)
    (scans : U128) (final : DrrSchedulerState) (before next : DrrLog.ReplayState)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p) :
    let s := machine q d cursor xs
    let r := drrRow line (drrRecord k node queue ⟨q, d, cursor⟩ final scans xs selected)
    DrrLog.stepRow before r = .ok next ↔
      ordered before.lastKey r.key ∧ drrContinue before r ∧
      Candidates before.retired node.val (xs.val.map packet) ∧
      (k.phase.val = 2 ∧ Fits s v ∧ p.id = selected.val ∧ v - cursor.val = scans.val ∧
        after s v p (xs.val.map packet) = values final.deficits_bytes ∧
        v % q.len.val = final.current_class.val) ∧ drrNext before r = next := by
  have row := row_iff line k node queue selected scans final wf first
  dsimp only at row ⊢
  rw [drr_step_iff, row]
  simp only [drrRow, drrRecord, (snapshot_refines xs).2]

end RoundProof.Drr

namespace RoundProof.Wrr

open Aeneas.Std (U64 Slice)
open LeanGuard.Days.MechanismEventLog
open RustRound.model RustRound.event RustRound.image

theorem record_step_iff (line : Nat) (k : EventKey) (node queue selected : U64)
    (initial final : WrrSchedulerState) (xs : Slice PacketDescriptor)
    (before next : WrrLog.ReplayState)
    (wf : Valid (values initial.weights) (values initial.packets_sent_in_round)
      initial.current_class.val) :
    let n := initial.weights.len
    let r := wrrRow line (wrrRecord k node queue initial final xs selected)
    WrrLog.stepRow before r = .ok next ↔
      ordered before.lastKey r.key ∧ wrrContinue before r ∧
      Candidates before.retired node.val (xs.val.map packet) ∧
      (k.phase.val = 2 ∧ ∃ p, p.id = selected.val ∧
        visit (modelHeads xs n) (values initial.weights).toArray n.val
          (2 * n.val) (values initial.packets_sent_in_round).toArray initial.current_class.val =
            some (p, final.current_class.val, values final.packets_sent_in_round)) ∧
      wrrNext before r = next := by
  have row := row_iff line k node queue selected initial final xs wf
  dsimp only at row ⊢
  rw [wrr_step_iff, row]
  simp only [wrrRow, wrrRecord, (snapshot_refines xs).2]

end RoundProof.Wrr
