import Proof.Time.Funs
import Proof.Collective.Position

/-! The executor keeps the algorithm position as well as the physical task.
A local notification is still addressed by the algorithm position. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open CollectiveProof

def stagePlace (s : CollectiveStageIdentity) : RustEndpoints.scenario.compile.rendezvous.StagePlace :=
  let original := RustEndpoints.scenario.compile.rendezvous.StagePlace.Message {
    phase := s.phase, channel := s.channel, rank := s.rank, step := s.step }
  match s.rendezvous with
  | none => original
  | some p =>
    match p.task with
    | .Local => original
    | .Cts => .Chunk { task := .Cts, connection := p.connection, chunk := p.chunk }
    | .Data => .Chunk { task := .Data, connection := p.connection, chunk := p.chunk }

private theorem routed (t : RendezvousTask) :
    core.cmp.PartialEq.ne.trait_default RendezvousTask.Insts.CoreCmpPartialEqRendezvousTask
      t .Local = ok (match t with | .Local => false | _ => true) := by
  cases t <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    RendezvousTask.Insts.CoreCmpPartialEqRendezvousTask.eq] <;> decide

theorem flow_position_spec (s : CollectiveStageIdentity) :
    s.flow_position = ok (positionWords (stagePlace s)) := by
  unfold CollectiveStageIdentity.flow_position stagePlace
  cases ht : s.rendezvous with
  | none => cases hp : s.phase <;> simp only [lift, bind_ok, positionWords, phaseCode] <;> rfl
  | some p =>
    cases p with
    | mk task slots consumes connection chunk =>
      cases task <;> simp only [routed, lift, bind_ok, Bool.false_eq_true, ite_false,
        ite_true, positionWords]
      · cases hp : s.phase <;> rfl
      · rfl
      · rfl

theorem position_agrees (s : CollectiveStageIdentity) :
    s.flow_position = (stagePlace s).seed_fields := by
  rw [flow_position_spec, seed_fields_spec]

end StageProof
