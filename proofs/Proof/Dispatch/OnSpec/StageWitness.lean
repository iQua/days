import Proof.Accept.Checked
import Proof.Accept.Stages
import Proof.Accept.Images.StagesSelective
import Proof.Dispatch.OnSpec.StageRun

/-! # The hosts of a run from an accepted image

`accepted_stands` says that each host of a shipped run is in a valid state at each of its steps (`HostStands`), if the validator accepted
the image. It has no other premise about the image. `accepted_swift_stands` says the same of a run with Swift.

The image of [StagesSelective.toml](../../../../tests/accept/StagesSelective.toml) is a ring all-reduce of two hosts with selective recovery, on
links that PFC can pause. Two of its four pairs wait for a stage that has not started. The validator accepts it (`image_accepted`), and
`sleeping_does_not_stand` shows on it why `HostStands` treats such a pair apart. No run from this image is evaluated. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept

variable {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage}
  {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows}
  {y : Y} {frames : List (Frame Rows)} {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-- **Each host of a run without Swift from an accepted image is in a valid state** at each of its steps. -/
theorem accepted_stands {HPCC SPRAY TRIM : Bool} {last'} (accepted : Accepted HPCC SPRAY false TRIM im last') (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames) : OnSpec.HostStands im input.privateState.rest :=
  (OnSpec.shipped_stands accepted.premises.1 accepted.checked.toHostsStart start init o run mem).1

/-- **Each host of a run with Swift from an accepted image is in a valid state** at each of its steps. -/
theorem accepted_swift_stands {SPRAY TRIM : Bool} {last'} (accepted : Accepted false SPRAY true TRIM im last') (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (o : Start.Driven (Start.first false SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames) : OnSpec.HostStands im input.privateState.rest := by
  obtain ⟨_, p⟩ := accepted.premises.1
  exact (OnSpec.swift_stands p accepted.checked.toHostsStart start init o run mem).1

end DispatchProof.Accept

namespace DispatchProof.Accept.StagesSelective

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false false compiled last := by accepted

/-- **A pair whose stage has not started does not stand.** The second pair of the first host has data left, but it neither waits at the
    card nor has a tick. So `HostStands` says of such a pair that it is fresh (`PairFresh`). -/
theorem sleeping_does_not_stand : ∃ g, hosts[0].generators.val[1]? = some g ∧ OnSpec.Dormant hosts[0].stages.val 1 ∧
    ¬OnSpec.PairStands hosts[0].roce_selective g := by
  refine ⟨_, rfl, ⟨_, rfl, rfl⟩, fun stands => ?_⟩
  rcases stands with ⟨record, _⟩ | ⟨record, _, stands⟩ | ⟨_, _, ctrl⟩ | stands | stands
  · exact absurd (record.symm.trans (HostArm.recordFor_some (by compute; exact ⟨rfl, rfl, rfl⟩))) (by simp)
  · cases record.symm.trans (HostArm.recordFor_some (by compute; exact ⟨rfl, rfl, rfl⟩))
    have kind := stands.kind
    cases kind
    exact absurd (by decide) (show _ ≠ LeanGuard.Days.Turn.Need.send from stands.kept.fits)
  · cases ctrl
  · cases stands.kind
  · cases stands.kind

end DispatchProof.Accept.StagesSelective
