import Proof.Dispatch.TimerEffect

/-! # A feedback event changes its own flow's arm

The ordinary protocols use `Swap`. A Falcon endpoint uses the deadline read
on the new state. Its token is pinned and a first arm is possible only if
the previous deadline was absent or beyond the stop. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

abbrev HostRoles := family (Role Kept)

/-- The sender's part of a feedback call. Stage releases follow it. -/
inductive Exchange (image : SimulationImage HostRoles) (n : NodeDescriptor)
    (st st' : RoleState HostRoles n.kind) (flow now : Nat)
    (old next gone : Option ArmedTimer) (sent : List Event) : Prop where
  | ordinary (other : OrdinaryTimer image flow)
      (swap : Swap n.id now old next gone sent)
  | falcon {token : Nat} {due : (n : NodeDescriptor) → RoleState HostRoles n.kind → Option Nat}
      (sender : image.tickSenders.lookup flow = some (.falcon token due))
      (pinned : timerTokenOwned image n st flow (.roce token) = true)
      (before : old = none → ∀ d ∈ (due n st).toList, image.stopTimeNs < d)
      (after : next = (((due n st').map (max now)).filter (· ≤ image.stopTimeNs)).map fun d => ⟨.roce token, d⟩)
      (later : ∀ child ∈ sent, now < child.key.timeNs ∨
        (now = child.key.timeNs ∧ ∃ t ∈ next.toList, t.carries n.id child))
      (arm : if old = next then gone = none ∧ sent = []
        else gone = old ∧ timerScheduleMatches n.id old next sent (if old = none then next else none) = true)

variable {image : SimulationImage HostRoles} {n : NodeDescriptor} {st st' : RoleState HostRoles n.kind}
  {flow now : Nat} {old next gone : Option ArmedTimer} {sent : List Event}

/-- The parent leaves no arm of its own when it starts new TCP stages. -/
theorem Exchange.finished (one : Exchange image n st st' flow now old none gone sent) :
    gone = old ∧ sent = [] ∧
    ∀ token due, image.tickSenders.lookup flow = some (.falcon token due) →
      ((due n st').map (max now)).filter (· ≤ image.stopTimeNs) = none := by
  cases one with
  | ordinary other swap =>
    refine ⟨?_, ?_, fun token due eq => absurd eq (other token due)⟩
    · cases swap <;> rfl
    · cases swap <;> rfl
  | @falcon token due sender pinned before after later arm =>
    refine ⟨?_, ?_, ?_⟩
    · split at arm
      · exact arm.1.trans (Eq.symm (by assumption))
      · exact arm.1
    · split at arm
      · exact arm.2
      · have schedule := arm.2
        cases sent with
        | nil => rfl
        | cons => cases schedule
    · intro token' due' other
      cases sender.symm.trans other
      exact Option.map_eq_none_iff.mp after.symm

theorem Exchange.effect {e : Event} {r : TransitionResult HostRoles n.kind}
    (armed : image.armedTimers = armedTimers) (host : n.kind = .host)
    (owner : ¬OrdinaryTimer image (image.packetIdentity e.payload).flow → n.id = e.target)
    (remote : e.kind = .remoteArrival)
    (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (others : (besides (image.packetIdentity e.payload).flow (armedAt r.nextState)).Perm
      (besides (image.packetIdentity e.payload).flow (armedAt st)))
    (one : Exchange image n st r.nextState (image.packetIdentity e.payload).flow e.key.timeNs
      ((armedAt st).lookup (image.packetIdentity e.payload).flow)
      ((armedAt r.nextState).lookup (image.packetIdentity e.payload).flow) r.supersededTimer
      (r.children.filter fun child => child.kind == .retransmissionTimeout)) :
    FeedbackTimerEffect image n e st r := by
  cases one with
  | ordinary other swap => exact swap.effect armed host remote feedback other others
  | @falcon token due sender pinned before after later arm =>
    have owner := owner (fun ordinary => ordinary _ _ sender)
    have quiet := none_released (node := n) (st := st) (st' := r.nextState) armed others
    unfold FeedbackTimerEffect
    dsimp only
    rw [ite_eq_left ⟨host, remote, feedback⟩, sender]
    simp only [SimulationImage.armedTimer, armed, show armedTimers n st = armedAt st from rfl,
      show armedTimers n r.nextState = armedAt r.nextState from rfl, owner.symm, pinned, true_and]
    refine ⟨⟨after, later⟩, ?_, ?_⟩
    · split
      · exact quiet
      · rename_i absent
        split at arm
        · rw [arm.2]; exact quiet
        · have no := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr absent))
          have schedule := arm.2
          rw [no] at schedule
          cases eq : r.children.filter (fun child => child.kind == .retransmissionTimeout) with
          | nil => exact quiet
          | cons => rw [eq] at schedule; cases schedule
    · split at arm
      · rw [ite_eq_left ⟨by assumption, arm.2⟩]
        exact arm.1
      · rename_i changed
        rw [ite_eq_right (fun eq => changed eq.1)]
        refine ⟨arm.1, ?_⟩
        have schedule := arm.2
        generalize (armedAt st).lookup (image.packetIdentity e.payload).flow = was at schedule before ⊢
        generalize (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow = new at schedule ⊢
        generalize r.children.filter (fun child => child.kind == .retransmissionTimeout) = batch at schedule ⊢
        cases new with
        | none => rfl
        | some t =>
          cases was with
          | none =>
            rw [ite_eq_left (show (some t).isSome = true from rfl), ite_eq_left (before rfl)]
            exact schedule
          | some u =>
            cases batch with
            | nil => cases schedule
            | cons child tail =>
              cases tail with
              | cons => cases schedule
              | nil =>
                cases t with
                | mk tok time =>
                  cases tok <;> simpa only [timerScheduleMatches, Option.isSome_some, ite_true] using schedule

end DispatchProof.HostArm
