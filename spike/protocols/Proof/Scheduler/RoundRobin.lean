import Proof.Scheduler.Service

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.image RustScheduler.model RustScheduler.scalar
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.eligible LeanGuard.Days.LinkReplay.select
  LeanGuard.Days.LinkReplay.candidate LeanGuard.Days.LinkReplay.candidates
  from LeanGuard.Days.LinkReplay

variable {net : Network} {packets : Packets} {ps : Pauses} {id : Nat} {state : Option PfcQueueState}
  {xs : List Resident}

private theorem filter_scan (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ ys : List Resident, (∀ y ∈ ys, Represents net packets ps id state y) ∧
      ∀ acc, List.filterAuxM (canServe state) xs acc = ok (ys.reverse ++ acc) ∧
        List.filterAuxM (LeanGuard.Days.LinkReplay.eligible net packets ps id)
          (xs.map Resident.pos) (acc.map Resident.pos) =
            .ok ((ys.reverse ++ acc).map Resident.pos) := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ => ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    have first := rows x (by simp)
    obtain ⟨b, run, allowed⟩ := can_serve_refines x first
    obtain ⟨ys, resolved, tail⟩ := ih (fun y mem => rows y (List.mem_cons_of_mem _ mem))
    cases b
    · refine ⟨ys, resolved, ?_⟩
      intro acc
      rw [List.map_cons, List.filterAuxM.eq_2, List.filterAuxM.eq_2, run, allowed, bind_tc_ok]
      exact tail acc
    · refine ⟨x :: ys, List.forall_mem_cons.mpr ⟨first, resolved⟩, ?_⟩
      intro acc
      rw [List.map_cons, List.filterAuxM.eq_2, List.filterAuxM.eq_2, run, allowed, bind_tc_ok,
        List.reverse_cons, List.append_assoc]
      exact tail (x :: acc)

theorem eligible_list_refines (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ ys : List Resident, (∀ y ∈ ys, Represents net packets ps id state y) ∧
      xs.filterM (canServe state) = ok ys ∧
      (xs.map Resident.pos).filterM (LeanGuard.Days.LinkReplay.eligible net packets ps id) =
        .ok (ys.map Resident.pos) := by
  obtain ⟨ys, resolved, scan⟩ := filter_scan rows
  obtain ⟨run, check⟩ := scan []
  simp only [List.append_nil, List.map_nil] at run check
  refine ⟨ys, resolved, ?_, ?_⟩
  · simp only [List.filterM, run, bind_tc_ok, List.reverse_reverse]
    rfl
  · simp only [List.filterM, check, Bind.bind, Except.bind, Pure.pure, Except.pure,
      ← List.map_reverse, List.reverse_reverse]

private theorem candidates_scan (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ snapshot, xs.mapM (fun x => scheduler_packet x.desc) = ok snapshot ∧
      LeanGuard.Days.LinkReplay.candidates packets (xs.map Resident.pos) =
        .ok (snapshot.map certificatePacket) := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨p, _, found, _, payload, flow, bytes, _⟩ := rows x (by simp)
    have lookup' : lookup packets x.pos.1 "candidate" = .ok p := by
      unfold lookup at found ⊢
      cases h : packets.get? x.pos.1 <;> rw [h] at found
      · contradiction
      · exact found
    obtain ⟨snapshot, run, replay⟩ := ih (fun y mem => rows y (List.mem_cons_of_mem _ mem))
    obtain ⟨record, read, value⟩ := scheduler_packet_refines x.desc
    refine ⟨record :: snapshot, ?_, ?_⟩
    · rw [List.mapM_cons, read, run, bind_tc_ok, bind_tc_ok]
      rfl
    · unfold LeanGuard.Days.LinkReplay.candidates at replay ⊢
      rw [List.map_cons, List.mapM_cons, replay]
      simp [lookup', LeanGuard.Days.LinkReplay.candidate, packet, value,
        payload, flow, bytes, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The extracted predicates and record projection build the exact ordered
    physical and eligible candidate lists for DRR and WRR. The choice between
    those candidates still uses the Lean scheduler, including any errors. -/
theorem round_robin_inputs_refine (s : SchedulerKind) (line : Nat) (q : Queue)
    (same : SameKind s q.scheduler) (round : scheduler_serves_head s = ok false)
    (waiting : q.waiting = xs.map Resident.pos)
    (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ ys full allowed, xs.filterM (canServe state) = ok ys ∧
      xs.mapM (fun x => scheduler_packet x.desc) = ok full ∧
      ys.mapM (fun x => scheduler_packet x.desc) = ok allowed ∧
      LeanGuard.Days.LinkReplay.select net packets ps id line q = (do
        if ys.isEmpty then return ({q with ready := false}, none)
        let (scheduler, chosen) ← q.scheduler.select line
          (full.map certificatePacket) (allowed.map certificatePacket)
        let some pos := (ys.map Resident.pos).find? (·.1 == chosen)
          | throw "selected an ineligible packet"
        return ({q with ready := false, scheduler, busy := some pos, waiting := q.waiting.erase pos},
          some pos)) := by
  obtain ⟨ys, resolved, scan, check⟩ := eligible_list_refines rows
  obtain ⟨full, run, physical⟩ := candidates_scan rows
  obtain ⟨allowed, run', active⟩ := candidates_scan resolved
  refine ⟨ys, full, allowed, scan, run, run', ?_⟩
  rw [scheduler_serves_head_refines s q.scheduler same] at round
  cases hs : q.scheduler <;> simp [hs, servesHead] at round <;>
    simp only [LeanGuard.Days.LinkReplay.select, hs, waiting, check, physical, active,
      List.isEmpty_map, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

end SchedulerProof
