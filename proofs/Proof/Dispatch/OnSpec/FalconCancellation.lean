import Proof.Dispatch.OnSpec.FalconPrefix

/-! # A Falcon timeout survives a cancellation for another sender

The feedback and tick rules identify the old timer by flow. The two
uniqueness checks on the pre-state timer table prevent a cancellation
from matching another sender's payload. Even a re-arm with the same
identity has to leave its matching child in the future-event list. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}

variable {model : SimulationImage Rows} {n : NodeDescriptor} {parent e : DaysExecutor.Event}
    {before : RoleState Rows n.kind} {result : TransitionResult Rows n.kind}
    {old next : ArmedTimer} {f : Nat}

private theorem lookup_mem {v : ArmedTimer} {l : List (Nat × ArmedTimer)} (found : l.lookup f = some v) : (f, v) ∈ l := by
  induction l with
  | nil => cases found
  | cons pair l ih =>
    obtain ⟨key, value⟩ := pair
    by_cases same : f = key
    · subst key
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      cases found; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup_cons, show (f == key) = false by simp [same]] using found))

theorem same_owner (valid : senderTimersValid model n before = true)
    (first : model.armedTimer n before f = some old)
    {f' : Nat} {t : ArmedTimer} (other : model.armedTimer n before f' = some t)
    (eq : old.token.payload = t.token.payload) : f = f' := by
  have distinct := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  exact congrArg Prod.fst (List.inj_on_of_nodup_map (f := fun entry => entry.2.token.payload)
    distinct (lookup_mem first) (lookup_mem other) eq)

theorem scheduled {timers : List DaysExecutor.Event} {on first : Option ArmedTimer}
    (ok' : timerScheduleMatches id on (some next) timers first = true) :
    ∃ e ∈ timers, next.carries id e := by
  match timers with
  | [] => cases ok'
  | [c] => exact ⟨c, .head _, of_decide_eq_true (Bool.and_eq_true_iff.mp ok').2⟩
  | _ :: _ :: _ => cases ok'

/-- The cancelled carrier belonged to this sender. If the sender remains
    armed, its new arm is in the children, even at the same payload. -/
theorem replaced {timer' : ArmedTimer} (action : TimerAction model n parent before result)
    (valid : senderTimersValid model n before = true)
    (was : model.armedTimer n before f = some old) (post : model.armedTimer n result.nextState f = some next)
    (retired : result.supersededTimer = some timer')
    (hit : old.token.payload = timer'.token.payload) :
    ∃ e ∈ result.children, next.carries n.id e := by
  have effects : FeedbackTimerEffect model n parent before result ∨ TickTimerEffect model n parent before result := by
    unfold TimerAction at action
    split at action
    · exact .inl action
    · exact action
  rcases effects with feedback | tick
  · unfold FeedbackTimerEffect at feedback
    dsimp only at feedback
    split at feedback
    swap; · cases feedback.symm.trans retired
    have exchange := feedback.2.2
    split at exchange
    · cases exchange.symm.trans retired
    obtain ⟨cancel, schedule⟩ := exchange
    have same := same_owner valid was (cancel.symm.trans retired) hit
    rw [← same, post] at schedule
    obtain ⟨e, mem, carries⟩ := scheduled schedule
    exact ⟨e, (List.mem_filter.mp mem).1, carries⟩
  · unfold TickTimerEffect at tick
    rw [retired] at tick
    obtain ⟨_, _, _, _, active, _, _, _, _, schedule, _⟩ := tick
    have same := same_owner valid was active hit
    rw [← same, post] at schedule
    obtain ⟨e, mem, carries⟩ := scheduled schedule
    exact ⟨e, (List.mem_filter.mp mem).1, carries⟩

end DispatchProof.OnSpec.Falcon
