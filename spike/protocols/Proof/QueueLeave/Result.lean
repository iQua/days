import Proof.QueueLeave.Update
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueueLeaveProof

open Aeneas Aeneas.Std Result
open RustQueueLeave.image RustQueueLeave.scalar
open LeanGuard.Shared.Witness LeanGuard.Days.LinkReplay
open LeanGuard.Days.MechanismEventLog.EcmpLog (Network RunFlow)
open private LeanGuard.Days.LinkReplay.Pacer LeanGuard.Days.LinkReplay.Pacer.mk
  LeanGuard.Days.LinkReplay.Pacer.armed LeanGuard.Days.LinkReplay.Pacer.unfinished
  LeanGuard.Days.LinkReplay.park from LeanGuard.Days.LinkReplay

abbrev PacerRows := Std.HashMap (Nat × Nat) (LeanGuard.Days.LinkReplay.Pacer × Nat)

private theorem replay (ps : Pauses) (net : Network) (state : PacerRows)
    (step stop line : Nat) (e : Event) (pkt : Packet) (child : List Event) (sent : List Nat)
    (f : RunFlow) (held : Pause) (token anchor interval : Nat) (armed remaining : Bool)
    (nonframe : pkt.kind ≠ "pfc") (nontick : e.kind ≠ "pacing_timer")
    (flow : lookup net.flows pkt.flow "paced flow" = .ok f) (source : f.source = e.target)
    (pause : ps.getD (e.target, f.priority) {} = held) (paused : held.controllers ≠ [])
    (nodup : held.parked.Nodup)
    (pacer : pkt.flow ∈ held.parked → lookup state (step, pkt.flow) "paused pacer" = .ok
      (LeanGuard.Days.LinkReplay.Pacer.mk token anchor armed remaining, interval)) :
    ∃ after, LeanGuard.Days.LinkReplay.park ps net state step stop line e pkt child sent = .ok after ∧
      (pkt.flow ∈ (after.getD (e.target, f.priority) {}).parked ↔
       pkt.flow ∈ held.parked ∧ (!armed && remaining) = true) := by
  have nonempty : held.controllers.isEmpty = false := by simpa using paused
  rw [LeanGuard.Days.LinkReplay.park]
  by_cases present : pkt.flow ∈ held.parked
  · simp [nonframe, nontick, flow, source, pause, nonempty, present, pacer present,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases remaining <;> cases armed <;> simp [List.mem_mergeSort, nodup.not_mem_erase]
  · simp [nonframe, nontick, flow, source, pause, nonempty, present,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The scalar ACK/NACK and timeout paths call leave_parked_list after
    updating the generator. At a paused source the corresponding non-tick
    replay step preserves the relation between generator positions and
    parked flow IDs. No pacer row is needed for an absent flow. -/
theorem leave_parked_list_replay_refines
    (p : HostPfcState) (priority : U8) (pos : Usize) (g : FlowGeneratorState) (r : RoceGenerator)
    (valid : priority.val < 8) (distinct : (positions p priority.val).Nodup)
    (ps : Pauses) (net : Network) (state : PacerRows) (step stop line : Nat)
    (e : Event) (pkt : Packet) (child : List Event) (sent : List Nat) (f : RunFlow)
    (held : Pause) (token anchor interval : Nat)
    (nonframe : pkt.kind ≠ "pfc") (nontick : e.kind ≠ "pacing_timer")
    (id : pkt.flow = g.flow.val) (flow : lookup net.flows pkt.flow "paced flow" = .ok f)
    (source : f.source = e.target) (classId : priority.val = f.priority)
    (pause : ps.getD (e.target, f.priority) {} = held) (paused : held.controllers ≠ [])
    (nodup : held.parked.Nodup)
    (same : pos ∈ positions p priority.val ↔ g.flow.val ∈ held.parked)
    (pacer : pkt.flow ∈ held.parked → lookup state (step, pkt.flow) "paused pacer" = .ok
      (LeanGuard.Days.LinkReplay.Pacer.mk token anchor r.pacer_armed (unfinished g r), interval)) :
    ∃ out after, leave_parked_list (some p) priority pos g r = ok (some out) ∧
      LeanGuard.Days.LinkReplay.park ps net state step stop line e pkt child sent = .ok after ∧
      (pos ∈ positions out priority.val ↔
        g.flow.val ∈ (after.getD (e.target, priority.val) {}).parked) := by
  obtain ⟨out, run, final⟩ :=
    leave_parked_list_membership p priority pos g r valid distinct
  obtain ⟨after, applied, parked⟩ := replay ps net state step stop line e pkt child sent
    f held token anchor interval r.pacer_armed (unfinished g r)
    nonframe nontick flow source pause paused nodup pacer
  refine ⟨out, after, run, applied, ?_⟩
  rw [final, same, classId, ← id, parked]
  simp [keep]

end QueueLeaveProof
