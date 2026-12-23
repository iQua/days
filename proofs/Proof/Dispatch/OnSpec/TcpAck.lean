import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.Occurs
import Proof.Dispatch.TcpAckSpec

/-! # An acknowledgment at a TCP sender

`tcp_ack` says that the step is the one of the specification: Reno, CUBIC or DCTCP takes the acknowledgment, and the
sender sends what its window allows. An acknowledgment that ends the stage of a collective may also start other
senders; that part is a row of its own. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **An acknowledgment at a TCP sender**, if it does not end a stage. -/
def TcpAck (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ packet header note plan timer, (lastAck note header = none ∨ ¬Staged input.privateState.rest.state.stages.val) ∧
    AckSpec (Brings content) input a packet header note plan timer ∧
    Follows input a mark seq plan res timer ∧ besides res.nextState.privateState.rest = besides input.privateState.rest

variable {net : RustTime.image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat}
  {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}

/-- **Each acknowledgment of a run is a step of the specification**, or it ends a stage. -/
theorem tcp_ack (now : Occurs net input.privateState.rest) (all : Controlled net)
    (does : tcpAckReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    TcpAck content a mark seq input res ∨
      ∃ packet header note first, AckSpec (Brings content) input a packet header note first timer ∧ lastAck note header ≠ none ∧
        Staged input.privateState.rest.state.stages.val := by
  obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
  have spec := credits.refines (fun g mem s kind => by
      have T := ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1
      exact ⟨T.valid, T.sent, fun flow route => now.controlled all mem kind (now.image ▸ route)⟩)
    (fun i position flow g index found sender => now.named index found sender)
  by_cases open' : lastAck note header = none ∨ ¬Staged input.privateState.rest.state.stages.val
  case neg =>
    obtain ⟨some', staged⟩ := not_or.mp open'
    exact .inr ⟨packet, header, note, first, spec, some', not_not.mp staged⟩
  refine .inl ?_
  obtain ⟨index, later, stages, aside⟩ : first.rest.index = some i ∧ first.join.later = [] ∧
      first.rest.state.stages = input.privateState.rest.state.stages ∧
      besides first.rest = besides input.privateState.rest := by
    cases credits with
    | rests hears _ => exact ⟨hears.index, rfl, rfl, rfl⟩
    | sends hears _ _ _ _ => exact ⟨hears.index, rfl, rfl, rfl⟩
  obtain rfl := unstaged_step open' counts
  have quiet : withStarts first i c ms = first := by
    obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
    refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
    simp only [boardAfter, stages]
  rw [quiet] at follows
  exact ⟨packet, header, note, first, timer, open', spec, follows, by rw [follows.rest, aside]⟩

end DispatchProof.OnSpec
