import Proof.Dispatch.Plain
import DaysExecutor.DecisionPointScope

/-! # F4 for the unpaused non-credit FIFO host

A ready call ignores the old wake flag. The old departure counter is
carried through. Replacing either private field leaves all public effects
unchanged and cannot turn a previously successful selection into failure.
The check covers empty wakes, service and completion with or without a wake. -/

namespace DispatchProof.Plain

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof

variable {image : SimulationImage Ports} {n : NodeDescriptor} {e : Event}
    {input : RoleState Ports n.kind} {result : TransitionResult Ports n.kind}

private theorem ledger (tr : graph (Fired image) n e input result) :
    (result.decisions.length ≤ 1 ∧ ∀ decision ∈ result.decisions,
      e.kind = .txReady ∧ decision.node = n.id ∧ decision.decisionKey = e.key ∧
        decision.committedNonPreemptively = true) ∧
    (∀ packet, SelectionIntroduced input result.nextState packet ↔
        ∃ decision ∈ result.decisions, decision.packet = packet) ∧
    ServiceDecisionChildrenMatch image result ∧
    CommittedServiceTransitionValid e result.decisions input result.nextState := by
  obtain ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, ret⟩ := tr
  have op : Fired image h n p ce input seq rows req result := ret.called
  cases op with
  | idle _ _ ready =>
    simp [idleResult, SelectionIntroduced, CommittedServiceTransitionValid, port,
      ServiceDecisionChildrenMatch, wire, ready, kind]
  | @complete _ a pending reserve flag mark q departed count start last blank out marks
      member host done owner unique absent valid snapshot empty phase room complete issue =>
    cases reserve <;>
      simp [Egress.finishFrame, port, SelectionIntroduced, CommittedServiceTransitionValid,
        ServiceDecisionChildrenMatch, Host.wake, Recorded.wire, wire, done, kind]
  | @serve _ s pending departed q rest d a next last blank out marks
      member host ready owner head unique valid snapshot route call time =>
    refine ⟨?_, ?_, (service_decision s d a next image route.lane _ rfl).mpr rfl, ?_⟩
    · simp [Egress.startFrame, wire, ready, kind]
    · simp [Egress.startFrame, SelectionIntroduced, port, eq_comm]
    · simp [CommittedServiceTransitionValid, Egress.startFrame, port, wire, ready, kind]

theorem private_choice (image : SimulationImage Ports) :
    TxReadySelectionPrivateIrrelevant (graph (Fired image)) := by
  rintro n e input r ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, ret⟩ ready priv
  have op : Fired image h n p ce input seq rows req r := ret.called
  cases op with
  | @idle _ a pending departed start link member host tag owner call =>
    have changed := Fired.idle (n := n) (a := p) (seq := seq) (link := link)
      (pending := priv.1) (departed := priv.2) member host tag owner call
    obtain ⟨_, _, _, witness⟩ := returned changed
    exact ⟨_, ⟨_, _, _, rfl, witness⟩, by simp [SameServiceSelectionResult, idleResult, port]⟩
  | complete _ _ done => simp [wire, done, kind] at ready
  | @serve _ s pending departed q rest d a next last blank out marks
      member host tag owner head unique valid snapshot route call time =>
    have changed := Fired.serve (n := n) (s := s) (q := q) (rest := rest)
      (pending := priv.1) (departed := priv.2) (marks := marks)
      member host tag owner head unique valid snapshot route call time
    obtain ⟨_, _, _, witness⟩ := returned changed
    exact ⟨_, ⟨_, _, _, rfl, witness⟩, by simp [SameServiceSelectionResult, Egress.startFrame]⟩

theorem discipline (image : SimulationImage Ports) :
    CompleteActualServiceStartDiscipline image (graph (Fired image)) :=
  ⟨fun _ _ _ _ tr => (ledger tr).1, fun _ _ _ _ tr => (ledger tr).2.1, private_choice image,
    fun _ _ _ _ tr => (ledger tr).2.2.1, fun _ _ _ _ tr => (ledger tr).2.2.2⟩

end DispatchProof.Plain
