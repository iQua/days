import Proof.Sp.Replay

/-! Local acceptance by the SP certificate checker. Queue order here is
the checker's canonical arrival order. The first eligible physical waiter
determines all five packet fields and the occurrence to erase. -/
namespace SpSpec

open LeanGuard.Days.Sp.Semantics LeanGuard.Shared

/-- The typed fields consumed by the checker for a packet transition. -/
def event (key : DaysExecutor.EventKey) (kind : Kind) (scheduler classes : Nat)
    (p : QueuedPacket) (departure rate : Option Nat) : Event :=
  ⟨key, kind, scheduler, classes, p.key.2, p.key.1, p.classId, p.priority, p.sizeBytes,
    departure, p.pfcPriority, rate⟩

def pending (p : QueuedPacket) (deadline line : Nat) : PendingPacket :=
  ⟨p.key, p.classId, p.priority, p.sizeBytes, p.pfcPriority, deadline, line⟩

variable {st : SchedulerState} {p : QueuedPacket} {key : DaysExecutor.EventKey}
  {kind : Kind} {scheduler classes line deadline : Nat} {rate : Option Nat}

theorem enqueue_checked (positive : 0 < p.sizeBytes)
    (fresh : queueContains p.key st.queue = false)
    (free : ∀ b ∈ st.pending, b.key ≠ p.key) :
    stepEnqueue line st (event key kind scheduler classes p none rate) =
      .ok { st with queue := st.queue ++ [p] } := by
  cases busy : st.pending with
  | none => simp [stepEnqueue, event, packetKey, require, positive, fresh, busy, bind, pure,
      Except.bind, Except.pure]
  | some b =>
    have ne := free b busy
    simp [stepEnqueue, event, packetKey, require, positive, fresh, busy, ne, bind, pure,
      Except.bind, Except.pure]

theorem initial_service_checked (idle : st.pending = none)
    (fresh : queueContains p.key st.queue = false) :
    stepInitialInService line st (event key .initialInService scheduler classes p
      (some deadline) rate) = .ok { st with pending := some (pending p deadline line) } := by
  simp [stepInitialInService, event, pending, requireSome, packetKey, require,
    idle, fresh, bind, pure, Except.bind, Except.pure]

theorem depart_checked {start : Nat}
    (busy : st.pending = some (pending p key.timeNs start)) :
    stepDepart line st (event key .depart scheduler classes p (some key.timeNs) rate) =
      .ok { st with pending := none } := by
  simp [stepDepart, event, requireSome, packetKey, require, busy, pending, bind,
    pure, Except.bind, Except.pure]

variable {α : Type} {level : α → Nat} {allowed : α → Bool} {physical history : List α}
  {x : α} {project : α → QueuedPacket}

private theorem eligible_map
    (mask : ∀ z, allowed z = !st.paused.contains (project z).pfcPriority)
    (queue : st.queue = history.map project) :
    (if st.paused.isEmpty then st.queue
      else st.queue.filter fun r => !st.paused.contains r.pfcPriority) =
        (history.filter allowed).map project := by
  rw [queue, List.filter_map]
  split
  · rename_i empty
    have all : ∀ z, allowed z = true := by
      intro z
      rw [mask, List.isEmpty_iff.mp empty]
      rfl
    have same : history.filter allowed = history := List.filter_eq_self.mpr fun z _ => all z
    rw [same]
  · rw [show allowed = (fun r => !st.paused.contains r.pfcPriority) ∘ project from funext mask]

/-- The checker consumes the very occurrence removed by the physical
queue, even when a higher or equally ranked packet was bypassed. -/
theorem schedule_checked (rep : Represents level physical history)
    (hit : physical.find? allowed = some x) (priority : ∀ z, (project z).priority = level z)
    (mask : ∀ z, allowed z = !st.paused.contains (project z).pfcPriority)
    (unique : (history.map fun z => (project z).key).Nodup)
    (queue : st.queue = history.map project) (idle : st.pending = none)
    (positive : key.timeNs < deadline)
    (duration : ∀ r ∈ rate, deadline = key.timeNs +
      DaysExecutor.serializationTimeNs (project x).sizeBytes r) :
    stepSchedule line st (event key .schedule scheduler classes (project x) (some deadline) rate) =
      .ok { st with
        queue := (remaining level allowed history).map project
        pending := some (pending (project x) deadline line) } := by
  have win := rep.best hit project priority line
  rw [← eligible_map mask queue] at win
  simp at win
  have remove := rep.erase hit project unique
  rw [← queue] at remove
  cases rate with
  | none =>
    simp [stepSchedule, event, packetKey, requireSome, require, positive, idle,
      win, remove, pending, bind, pure, Except.bind, Except.pure]
  | some r =>
    have time := duration r rfl
    simp [stepSchedule, event, packetKey, requireSome, require, positive, idle,
      win, remove, pending, bind, pure, Except.bind, Except.pure, ← time]

end SpSpec
