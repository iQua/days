import Proof.Roce.PulseResponse
import Proof.Pfc.HostWake

/-! Transport inputs to M10's host reservation. Sender rows contain
the resident data plus the future pacing count. Receiver rows contain
the same data bound plus replies already in flight. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime.event PfcControl PfcControl.Validated
open LeanGuard.Days.Roce

/-- Fold the validated sender rows in the order used by reserve::host.
Include the timer allowance before M10 deducts the per-send credits. -/
inductive Outgoing : List SenderCounts → Nat → Nat → Nat → Prop where
  | nil : Outgoing [] 0 0 0
  | cons {c x stop first replies held bill} {data ticks timeout : U64}
      {tail remaining consumed budget}
      (sender : Funded c x stop first ticks.val replies held bill)
      (mode : timeout.val = c.rtoNs)
      (charged : ticks.val ≤ data.val)
      (rest : Outgoing tail remaining consumed budget) :
      Outgoing ((data, ticks, timeout) :: tail)
        (bill.ordinary + remaining) (bill.timers + consumed)
        (RoceSpec.installations first x.timer stop c.rtoNs ticks.val replies + budget)

theorem Outgoing.budget {rows data timers reserved}
    (h : Outgoing rows data timers reserved) :
    residentData rows + data ≤ pacedData rows ∧
      timers + timerSlots rows ≤ reserved := by
  induction h with
  | nil => simp [residentData, pacedData, timerSlots]
  | cons sender mode charged _ ih =>
    have timeout := sender.timeout
    have bounds := sender.data
    simp only [residentData, pacedData, timerSlots, List.map_cons, List.sum_cons, mode] at ih ⊢
    unfold wakeCredit at timeout
    omega

def replyVolume (rows : List ReceiverCounts) := (rows.map fun r => r.2.val).sum

/-- One optional allocation per data arrival. Which of the responses
are silent, including suppressed NACKs, is immaterial to this bound. -/
inductive Incoming : List ReceiverCounts → Nat → Prop where
  | nil : Incoming [] 0
  | cons {data replies : U64} {tail remaining} (received : List (Option PayloadId))
      (unique : received.length ≤ data.val)
      (charged : data.val ≤ replies.val)
      (rest : Incoming tail remaining) :
      Incoming ((data, replies) :: tail) ((received.filterMap id).length + remaining)

theorem Incoming.budget {rows issued} (h : Incoming rows issued) :
    residentReplies rows + issued ≤ replyVolume rows := by
  induction h with
  | nil => simp [residentReplies, replyVolume]
  | cons received unique charged _ ih =>
    have atMost := List.length_filterMap_le (f := id) (l := received)
    simp only [residentReplies, replyVolume, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Occupancy between control frames. An append consumes a new
descriptor, selection removes one at its actual physical position.
Checks that do not change the queue need no constructor. -/
inductive Service : List Waiting → List Waiting → List Waiting → Prop where
  | cut (q) : Service q [] q
  | enqueue {q new pending} (h : Service q new pending) (w) :
      Service q (new ++ [w]) (pending ++ [w])
  | select {q new front w tail} (h : Service q new (front ++ w :: tail)) :
      Service q new (front ++ tail)

theorem Service.occupied {q new pending} (h : Service q new pending) :
    pending.length ≤ q.length + new.length := by
  induction h with
  | cut => simp
  | enqueue _ _ ih => simp; omega
  | select _ ih => simp at ih ⊢; omega

/-- The chronological history identifies the visible prefix of the
enqueue stream at each control frame. The stream comprises at most
one packet per ordinary tick, one per reply and the other sources'
productions. Initial non-RoCE packets are charged to those sources. -/
structure AtHost (sending : List SenderCounts) (receiving : List ReceiverCounts)
    (queued tx : U128) (xs : List HostWake.Item) (timers reserved : Nat) : Prop where
  trace : ∃ (initial new : List Waiting) (oldRoce oldOther data feedback other : Nat),
    initial.length = queued.val ∧ initial.length = oldRoce + oldOther ∧
    oldRoce ≤ residentData sending + residentReplies receiving ∧
    Outgoing sending data timers reserved ∧ Incoming receiving feedback ∧
    new.length ≤ data + feedback + other ∧
    pacedData sending + replyVolume receiving + oldOther + other ≤ tx.val ∧
    ∀ x ∈ xs, ∃ issued later, new = issued ++ later ∧ Service initial issued x.input.waiting

variable {sending : List SenderCounts} {receiving : List ReceiverCounts}
  {queued tx : U128} {xs : List HostWake.Item} {timers reserved : Nat}

/-- This is the entire ordinary-transport argument of Tally.reserved,
including when the discounted count is zero. -/
theorem AtHost.ordinary (traffic : AtHost sending receiving queued tx xs timers reserved) :
    ∀ x ∈ xs, x.input.waiting.length ≤
      tx.val - (residentData sending + residentReplies receiving - queued.val) := by
  obtain ⟨initial, new, oldRoce, oldOther, data, feedback, other, size, split, imported,
    outgoing, incoming, generated, routes, trace⟩ := traffic.trace
  have covered := outgoing.budget.1
  have answers := incoming.budget
  intro x hx
  obtain ⟨issued, later, part, service⟩ := trace x hx
  have bound := service.occupied
  rw [part, List.length_append] at generated
  omega

theorem AtHost.credits (traffic : AtHost sending receiving queued tx xs timers reserved)
    {wakes events used : Nat} (validated : events + (wakes - timerSlots sending) ≤ used) :
    events + wakes + timers ≤ used + reserved := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, outgoing, _⟩ := traffic.trace
  have := outgoing.budget.2
  omega

end RoceProof
