import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.StagePair
import Proof.Dispatch.TcpAck

/-! # The end of a pair at a host without stages

The last acknowledgment of a flow looks for the stages that wait for the flow. A host without stages has none, so the
acknowledgment changes nothing else and starts no sender. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The host has a stage of a collective. -/
def Staged (stages : List (Option image.CollectiveStage)) : Prop := ∃ s, some s ∈ stages

/-- A record that a table answers with is in the table. -/
theorem joined_mem {T : Type} {l : List (Option T)} {i : Nat} {s : T} (is : l[i]?.join = some s) : some s ∈ l := by
  cases here : l[i]? with
  | none => rw [here] at is; cases is
  | some o => rw [here] at is; obtain rfl : o = some s := is; exact List.mem_of_getElem? here

variable {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}
  {ack : image.PacketDescriptor} {b c : Board} {ms : List Begun}

theorem unstaged_ends {number origin bytes : U64} (alone : ¬Staged b.stages.val) (ends : PairEnds net ack number origin bytes b c) :
    c = b := by
  obtain ⟨position, _, ends⟩ := ends
  split at ends
  · exact ends
  · rename_i s is
    obtain ⟨p, _, is⟩ := Option.bind_eq_some_iff.mp is
    exact absurd ⟨s, joined_mem is⟩ alone

theorem unstaged_ensues (none' : b.causes = noCauses) (starts : Ensues net node now sel b ms c) : ms = [] ∧ c = b := by
  rcases starts with ⟨_, rfl, rfl⟩ | ⟨some', _⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd (by rw [none']; rfl) some'

theorem unstaged_follows {ended : Option (U64 × U64 × U64)} (alone : ¬Staged b.stages.val) (none' : b.causes = noCauses)
    (follows : PairFollows net node now sel ended ack b ms c) : ms = [] ∧ c = b := by
  cases ended with
  | none => exact follows
  | some t =>
    obtain ⟨_, ends, starts⟩ := follows
    obtain rfl := unstaged_ends alone ends
    exact unstaged_ensues none' starts

/-- A plan with no start of a stage is the plan itself. -/
theorem withStarts_quiet {input : RoleState Rows .host} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot}
    (index : first.rest.index = some i) (later : first.join.later = []) :
    withStarts first i (boardAfter input first i) [] = first := by
  obtain ⟨⟨⟨_⟩, _, _, _, _⟩, _, _, ⟨_⟩, _, _⟩ := first
  simp only at index later
  subst index later
  simp [withStarts, boardAfter, portAfter, Kept.after]

end DispatchProof.OnSpec
