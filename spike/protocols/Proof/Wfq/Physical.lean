import Proof.Wfq.Replay

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.model RustWfq.image
open LeanGuard.Days LeanGuard.Days.MechanismEventLog

/-- The physical inventory used by checkInitial, with waiting order
    forgotten because only counts per class are observed. -/
def heldFlows (q : WfqLog.QueueReplay) : List Nat :=
  (q.inService.map (·.2.flow)).toList ++ q.waiting.toList.map (·.2.flow)

def heldCount (q : WfqLog.QueueReplay) (n i : Nat) :=
  ((heldFlows q).filter (fun f => f % n = i)).length

def heldFinish (q : WfqLog.QueueReplay) (i : Nat) : Option Rat :=
  match q.inService with
  | some (k, t) => if k = i then some t.finish else q.waiting[i]?.map (·.finish)
  | none => q.waiting[i]?.map (·.finish)

structure Physical (s : WfqSchedulerState) (q : WfqLog.QueueReplay) : Prop where
  clock : q.state = clockState s
  weights : q.weights = WfqProof.weights s
  counts : ∀ i < s.weights.val.length,
    (clockState s).activePackets.getD i 0 = heldCount q s.weights.val.length i
  tags : ∀ i, readTag i s.packet_finish_times = heldFinish q i
  separated : ∀ k t, q.inService = some (k, t) → q.waiting[k]? = none

theorem held_in_service (q : WfqLog.QueueReplay) (p : PacketDescriptor) (tag : WfqLog.Tagged)
    (time : U64) (serving : Serving q p tag time) (n i : Nat) :
    heldCount q n i =
      let waiting := ((q.waiting.toList.map (·.2.flow)).filter fun f => f % n = i).length
      if p.flow.val % n = i then waiting + 1 else waiting := by
  simp [heldCount, heldFlows, serving.busy, serving.flow, List.filter_cons]
  split <;> rfl

theorem serving_present (s : WfqSchedulerState) (q : WfqLog.QueueReplay)
    (p : PacketDescriptor) (tag : WfqLog.Tagged) (time : U64)
    (cfg : Configured s) (physical : Physical s q) (serving : Serving q p tag time) :
    Ready s p ∧ readTag p.id.val s.packet_finish_times = some tag.finish := by
  constructor
  · have bound : classId s p < s.weights.val.length := Nat.mod_lt _ cfg.nonempty
    rw [ready_iff _ _ cfg, count, physical.counts _ bound, held_in_service q p tag time serving]
    simp [classId, Semantics.packetClass, packet]
  · rw [physical.tags]
    simp [heldFinish, serving.busy]

theorem held_after (s out : WfqSchedulerState) (q : WfqLog.QueueReplay) (p : PacketDescriptor)
    (tag : WfqLog.Tagged) (time : U64)
    (cfg : Configured s) (physical : Physical s q) (serving : Serving q p tag time)
    (i : Nat) (bound : i < s.weights.val.length) :
    (remainingCounts s p).getD i 0 =
      heldCount (retired q out p) s.weights.val.length i := by
  rw [remainingCounts, List.getD_eq_getElem?_getD]
  by_cases eq : classId s p = i
  · subst i
    have valid : classId s p < (clockState s).activePackets.length := by
      simpa [clockState, cfg.active] using bound
    rw [List.getElem?_set_self valid, count, physical.counts _ bound,
      held_in_service q p tag time serving]
    simp [classId, Semantics.packetClass, packet, heldCount, heldFlows, retired]
  · rw [List.getElem?_set_ne eq, ← List.getD_eq_getElem?_getD, physical.counts _ bound,
      held_in_service q p tag time serving]
    change p.flow.val % s.weights.val.length ≠ i at eq
    simp [eq, heldCount, heldFlows, retired]

theorem physical_after (s out : WfqSchedulerState) (q : WfqLog.QueueReplay) (p : PacketDescriptor)
    (tag : WfqLog.Tagged) (time rate : U64)
    (cfg : Configured s) (physical : Physical s q) (serving : Serving q p tag time)
    (ws : out.weights = s.weights) (clock : clockState out = completedClock s p time rate)
    (tags : out.packet_finish_times = erased p.id.val s.packet_finish_times) :
    Physical out (retired q out p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change q.weights = weights out
    simp only [physical.weights, weights, ws]
  · intro i bound
    rw [ws] at bound
    have counts : (clockState out).activePackets = remainingCounts s p := by
      rw [clock, completedClock]
      split <;> rfl
    rw [counts, ws]
    exact held_after s out q p tag time cfg physical serving i bound
  · intro i
    rw [tags, read_erased, physical.tags]
    by_cases eq : p.id.val = i
    · subst i
      simp [heldFinish, retired, physical.separated _ _ serving.busy]
    · simp [heldFinish, retired, serving.busy, eq]
  · intro k t impossible
    cases impossible

end WfqProof
