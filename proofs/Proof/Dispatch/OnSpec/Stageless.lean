import Proof.Dispatch.Occurs
import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.StagePair
import Proof.Dispatch.TcpAck
import Proof.Dispatch.StageLaws
import Proof.Dispatch.StageReceive

/-! # The end of a pair at a host without stages

The last acknowledgment of a flow looks for the stages that wait for the flow. A host without stages has none, so the
acknowledgment changes nothing else and starts no sender. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The host has a stage of a collective. -/
def Staged (stages : List (Option image.CollectiveStage)) : Prop := ∃ s, some s ∈ stages

/-- The plan of the stages does not change, so a host never gets its first stage. -/
theorem Staged.planned {l l' : List (Option image.CollectiveStage)} (same : planned l' = planned l) (has : Staged l') : Staged l := by
  obtain ⟨s, mem⟩ := has
  have there : (some s).map plannedOf ∈ HostArm.planned l' := List.mem_map_of_mem mem
  rw [same] at there
  obtain ⟨o, mem, eq⟩ := List.mem_map.mp there
  cases o with
  | none => cases eq
  | some s => exact ⟨s, mem⟩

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

theorem unstaged_step {ended : Option (U64 × U64 × U64)} (alone : ended = none ∨ ¬Staged b.stages.val)
    (step : PairStep net ack ended b c) : c = b := by
  cases ended with
  | none => exact step
  | some t => exact unstaged_ends (alone.resolve_left (by simp)) step

theorem unstaged_ensues (none' : b.causes = noCauses) (starts : Ensues net node now b ms c) : ms = [] ∧ c = b := by
  rcases starts with ⟨_, rfl, rfl⟩ | ⟨some', _⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd (by rw [none']; rfl) some'

theorem unstaged_follows {ended : Option (U64 × U64 × U64)} (alone : ¬Staged b.stages.val) (none' : b.causes = noCauses)
    (follows : PairFollows net node now ended ack b ms c) : ms = [] ∧ c = b := by
  cases ended with
  | none => exact follows
  | some t =>
    obtain ⟨_, ends, starts⟩ := follows
    obtain rfl := unstaged_ends alone ends
    exact unstaged_ensues none' starts

/-- A delivery at a host without stages moves no counter and releases nothing. The index only counts the look-up. -/
theorem unstaged_counts {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {progress : scalar.InboundProgress} {causes causes' : scalar.PendingCauses}
    (alone : ¬Staged stages.items.val)
    (run : scalar.record_inbound_progress gens stages index inbound progress node causes =
      ok (.Ok (), gens', stages', index', causes')) : stages' = stages ∧ causes' = causes := by
  have loop : ∀ (give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex)
      (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
      (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.record_inbound_progress_loop give back gens stages.items inbound progress node causes successors releasable i)
        fun res => (∀ s, back s = s) → res.2.2.2 = stages.items ∧ res.2.2.1 = causes := by
    intro give gens successors
    refine scalar.record_inbound_progress_loop.fixpoint_induct give gens inbound progress node successors
      (motive := fun f => ∀ back causes releasable i, Sizes.Holds (f back stages.items causes releasable i)
        fun res => (∀ s, back s = s) → res.2.2.2 = stages.items ∧ res.2.2.1 = causes) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run⟩ := bound run
        obtain ⟨g, _, run⟩ := bound run
        obtain ⟨stage, look, run⟩ := bound run
        have look : stages.items.val[position.val]?.join = stage := stage_at (l := stages.items) look
        cases stage with
        | some s => exact absurd ⟨s, joined_mem look⟩ alone
        | none =>
          obtain ⟨j, received, run⟩ := bound run
          cases same received
          obtain ⟨_, whole, run⟩ := bound run
          cases same whole
          obtain ⟨_, _, run⟩ := bound run
          exact fun keeps => step _ _ _ _ res run keeps
      · cases same run
        exact fun keeps => ⟨keeps _, rfl⟩
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, _, run⟩ := bound run
  cases o with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨successors, releasable⟩ := p
    obtain ⟨⟨r, index1, causes1, l'⟩, all, run⟩ := bound run
    cases same run
    obtain ⟨rfl, rfl⟩ := loop give gens.items successors _ causes releasable 0#usize _ all (fun _ => rfl)
    exact ⟨rfl, rfl⟩

/-- Data that arrives at a host without stages changes only the index of the stages, which counts the look-up. -/
theorem unstaged_arrived {flow : event.FlowId} {progress : scalar.InboundProgress} (alone : ¬Staged b.stages.val)
    (none' : b.causes = noCauses) (arrived : Arrived net node now flow progress b ms c) :
    ms = [] ∧ ∃ index, c = { b with index := index } := by
  obtain ⟨stages, index, causes, run, starts⟩ := arrived
  obtain ⟨rfl, rfl⟩ := unstaged_counts (by exact alone) run
  obtain ⟨rfl, rfl⟩ := unstaged_ensues (by exact none') starts
  exact ⟨rfl, index, rfl⟩

/-- A plan with no start of a stage changes only the index. -/
theorem withStarts_indexed {input : RoleState Rows .host} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot}
    {index : stage_index.HostStageIndex} (later : first.join.later = []) :
    withStarts first i { boardAfter input first i with index := index } [] =
      { first with rest := { first.rest with index := some { i with index := index } } } := by
  obtain ⟨⟨⟨_⟩, _, _, _, _⟩, _, _, ⟨_⟩, _, _⟩ := first
  simp only at later
  subst later
  simp [withStarts, boardAfter, portAfter, Kept.after]

/-- A plan with no start of a stage and the same index is the plan itself. -/
theorem withStarts_quiet {input : RoleState Rows .host} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot}
    (index : first.rest.index = some i) (later : first.join.later = []) :
    withStarts first i (boardAfter input first i) [] = first := by
  refine (withStarts_indexed later).trans ?_
  rw [← index]

/-! ## A run without stages -/

/-- No host has a stage of a collective. -/
def Unstaged (net : image.SimulationImage) : Prop := ∀ s ∈ net.host_states.val, ¬Staged s.stages.val

/-- In an image without stages no host gets one. -/
theorem OccursAt.unstaged {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) (flat : Unstaged net) : ¬Staged k.state.stages.val := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.planned
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at same
  obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [state]
  exact fun has => flat s₀ (List.mem_of_getElem? first) (Staged.planned eq.symm has)

end DispatchProof.OnSpec
