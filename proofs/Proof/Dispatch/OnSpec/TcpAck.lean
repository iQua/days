import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs
import Proof.Dispatch.TcpAckSpec

/-! # An acknowledgment at a TCP sender

`tcp_ack` says that the step is the one of the specification: Reno, CUBIC or DCTCP takes the acknowledgment, and the
sender sends what its window allows. An acknowledgment that ends the stage of a collective may also start other
senders; that part is a row of its own. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- A plan with no start of a stage is the plan itself. -/
theorem withStarts_quiet {input : RoleState Rows .host} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot}
    (index : first.rest.index = some i) (later : first.join.later = []) :
    withStarts first i (boardAfter input first i) [] = first := by
  obtain ⟨⟨⟨_⟩, _, _, _, _⟩, _, _, ⟨_⟩, _, _⟩ := first
  simp only at index later
  subst index later
  simp [withStarts, boardAfter, portAfter, Kept.after]

/-- **An acknowledgment at a TCP sender**, if it does not end a stage. -/
def TcpAck (content : Nat → Nat → Option Content) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ packet header note plan timer, lastAck note header = none ∧ AckSpec (Brings content) input a packet header note plan timer ∧
    Follows a seq plan res ∧ besides res.nextState.privateState.rest = besides input.privateState.rest

variable {net : RustTime.image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {seq : Nat}
  {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}

/-- **Each acknowledgment of a run is a step of the specification**, or it ends a stage. -/
theorem tcp_ack (now : Occurs net input.privateState.rest) (all : Controlled net)
    (does : tcpAckReplies content .host input a plan timer) (follows : Follows a seq plan res) :
    TcpAck content a seq input res ∨
      ∃ packet header note first, AckSpec (Brings content) input a packet header note first timer ∧ lastAck note header ≠ none := by
  obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
  have spec := credits.refines (fun g mem s kind => by
      have T := ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1
      exact ⟨T.valid, T.sent, fun flow route => now.controlled all mem kind (now.image ▸ route)⟩)
    (fun i position flow g index found sender => now.named index found sender)
  cases ended : lastAck note header with
  | some t => exact .inr ⟨packet, header, note, first, spec, by rw [ended]; simp⟩
  | none =>
  refine .inl ?_
  rw [ended] at counts
  obtain rfl := counts
  obtain ⟨index, later, stages, aside⟩ : first.rest.index = some i ∧ first.join.later = [] ∧
      first.rest.state.stages = input.privateState.rest.state.stages ∧
      besides first.rest = besides input.privateState.rest := by
    cases credits with
    | rests hears _ => exact ⟨hears.index, rfl, rfl, rfl⟩
    | sends hears _ _ _ _ => exact ⟨hears.index, rfl, rfl, rfl⟩
  have quiet : withStarts first i c ms = first := by
    rcases starts with ⟨_, rfl, rfl⟩ | ⟨some', _⟩
    · refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
      simp only [boardAfter, stages]
    · exact absurd rfl some'
  rw [quiet] at follows
  exact ⟨packet, header, note, first, timer, ended, spec, follows, by rw [follows.rest, aside]⟩

end DispatchProof.OnSpec
