import Proof.Endpoints.Funs
import Proof.Words

/-! Routing, predecessor deduplication and the generator seed all use the same four words.
The six algorithm phases and the three tasks occupy disjoint positions. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result RustEndpoints
open RustEndpoints.scenario.compile.rendezvous

def phaseCode : days_executor.image.CollectivePhase → U8
  | .ReduceScatter => 0#u8
  | .AllGather => 1#u8
  | .AllToAll => 2#u8
  | .SendRecv => 3#u8
  | .Reduce => 4#u8
  | .Broadcast => 5#u8

def taskCode : scenario.compile.rendezvous.Task → U8
  | .Cts => 6#u8
  | .Data => 7#u8
  | .Copy => 8#u8

abbrev PositionWords := U8 × U32 × U32 × U32

def positionWords : StagePlace → PositionWords
  | .Message s => (phaseCode s.phase, s.channel, s.rank, s.step)
  | .Chunk p => (taskCode p.task, 0#u32, p.connection, p.chunk)

private theorem add_task (t : scenario.compile.rendezvous.Task) :
    6#u8 + IScalar.hcast .U8 (read_discriminant t) = ok (taskCode t) := by
  have code : (IScalar.hcast .U8 (read_discriminant t)).val + 6 = (taskCode t).val := by
    cases t
    · change (IScalar.hcast .U8 0#isize).val + 6 = 6
      simp
    · change (IScalar.hcast .U8 1#isize).val + 6 = 7
      simp
    · change (IScalar.hcast .U8 2#isize).val + 6 = 8
      simp
  have bound : (taskCode t).val ≤ U8.max := by rw [U8.max_eq]; cases t <;> decide
  obtain ⟨x, hx, hv⟩ := Protocols.success (U8.add_spec (x := 6#u8)
    (y := IScalar.hcast .U8 (read_discriminant t)) (by simp only [show (6#u8).val = 6 by rfl]; omega))
  change x.val = 6 + (IScalar.hcast .U8 (read_discriminant t)).val at hv
  rw [hx, show x = taskCode t by apply UScalar.eq_of_val_eq; omega]

theorem seed_fields_spec (s : StagePlace) : StagePlace.seed_fields s = ok (positionWords s) := by
  cases s with
  | Message p =>
    cases p with
    | mk ph ch rank step =>
      cases ph <;> simp only [StagePlace.seed_fields,
        scenario.compile.rendezvous.CollectiveStagePosition.seed_fields, lift, bind_ok,
        positionWords, phaseCode] <;> rfl
  | Chunk p =>
    cases p with
    | mk t chunk conn =>
      simp only [StagePlace.seed_fields, scenario.compile.rendezvous.Position.seed_fields,
        lift, bind_ok, positionWords, add_task]

private def readPosition (w : PositionWords) : StagePlace :=
  let (code, channel, rank, step) := w
  let message := fun phase => StagePlace.Message {phase, channel, rank, step}
  let chunk := fun task => StagePlace.Chunk {task, connection := rank, chunk := step}
  match code.val with
  | 0 => message .ReduceScatter
  | 1 => message .AllGather
  | 2 => message .AllToAll
  | 3 => message .SendRecv
  | 4 => message .Reduce
  | 5 => message .Broadcast
  | 6 => chunk .Cts
  | 7 => chunk .Data
  | _ => chunk .Copy

private theorem read_position (s : StagePlace) : readPosition (positionWords s) = s := by
  cases s with
  | Message p => cases p with | mk ph ch rank step => cases ph <;> rfl
  | Chunk p => cases p with | mk t chunk conn => cases t <;> rfl

theorem position_injective (s t : StagePlace) : positionWords s = positionWords t ↔ s = t :=
  ⟨fun h => by simpa only [read_position] using congrArg readPosition h, congrArg positionWords⟩

end CollectiveProof
