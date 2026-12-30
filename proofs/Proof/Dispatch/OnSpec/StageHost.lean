import Proof.Dispatch.OnSpec.StageStep
import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.StageArrival
import Proof.Dispatch.StagePair

/-! # The stages of a host in a whole run

`Joined` is what the validator checks of the parents of each stage of the image, and `Hosted` is what the tables of a host then
have in each state of the run. With it, the three ways in which an event counts for a stage are one step of the specification
and all the starts that follow (`Feeds`): data or a message from another host, the end of a timer, and the last acknowledgment
of a flow. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The parents of the stages of the image** (`validate_stage_dependencies`). The flows of a join ascend, so no stage lists a flow
    twice. Each local parent is a flow of the same host with a stage of its own. -/
structure Joined (net : image.SimulationImage) : Prop where
  listing : ∀ s ∈ net.host_states.val, Listing net.stage_joins.deref s.stages.val
  owned : ∀ s ∈ net.host_states.val, ∀ (p : Nat) (r : image.CollectiveStage), s.stages.val[p]? = some (some r) →
    ∀ f ∈ parents net.stage_joins.deref r.dependencies.local,
      ∃ (q : Nat) (g : image.FlowGeneratorState) (t : image.CollectiveStage), s.generators.val[q]? = some g ∧ g.flow = f ∧
        s.stages.val[q]? = some (some t)

/-- What the tables of a host have in each state of the run. -/
structure Hosted (net : image.SimulationImage) (b : Board) : Prop where
  sound : HostArm.Sound b
  counted : ∀ g ∈ b.senders.val, Windowed g
  indexed : StageIndexed net.stage_joins.deref b.senders.val.length b.stages.val b.index
  listing : Listing net.stage_joins.deref b.stages.val
  owned : ∀ (p : Nat) (r : image.CollectiveStage), b.stages.val[p]? = some (some r) →
    ∀ f ∈ parents net.stage_joins.deref r.dependencies.local,
      ∃ (q : Nat) (g : image.FlowGeneratorState) (t : image.CollectiveStage), b.senders.val[q]? = some g ∧ g.flow = f ∧
        b.stages.val[q]? = some (some t)

/-- The tables of a host with the port `port`, before anything has counted. -/
def boardOn (k : HostArm.Kept) (i : stage_index.HostStageSlot) (port : TcpBurst.Port) : Board :=
  ⟨k.state.generators, k.state.stages, k.state.next_payload_seq, i.index, noCauses, port, k.state.roce_selective⟩

/-- **Each host of a run is `Hosted`.** -/
theorem OccursAt.hosted {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) (one : OneSender net)
    (joined : Joined net) {i : stage_index.HostStageSlot} (index : k.index = some i) (port : TcpBurst.Port) :
    Hosted net (boardOn k i port) := by
  obtain ⟨x, s, still, host, state, idx, _⟩ := now
  have idx : (indices x.hosts)[slot]? = some i := idx.symm.trans index
  have fixed := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at fixed
  obtain ⟨s₀, first, gens⟩ := Option.map_eq_some_iff.mp fixed.symm
  have plan := congrArg (·[slot]?) still.planned
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, first, Option.map_some, Option.some.injEq] at plan
  have plan : planned s.stages.val = planned s₀.stages.val := plan
  have inside := List.mem_of_getElem? first
  unfold boardOn
  rw [state]
  refine ⟨⟨keyed_none, fun is => at_host still.finds host (by rw [idx]; exact is), fun a b flow => (one.still still host host a b flow).2⟩,
    (fun g mem => Counted.windowed (by have := at_host still.counted host; exact this g mem)), ?_, (joined.listing s₀ inside).planned plan, fun p r at' f mem => ?_⟩
  · have := at_host still.indexed host
    exact this i.index.stage_views (by simp only [idx, Option.map_some])
  · obtain ⟨r₀, was, eq⟩ := planned_back plan at'
    have same' : r₀.dependencies.local = r.dependencies.local := congrArg (·.dependencies.local) eq
    obtain ⟨q, g₀, t₀, there, flow, stage⟩ := joined.owned s₀ inside p r₀ was f (same' ▸ mem)
    have here := congrArg (·[q]?) gens
    simp only [List.getElem?_map, there, Option.map_some] at here
    obtain ⟨g, now, eq'⟩ := Option.map_eq_some_iff.mp here.symm
    obtain ⟨t, there', _⟩ := planned_back plan.symm stage
    exact ⟨q, g, t, now, (congrArg Prod.fst eq').trans flow, there'⟩

/-- **The step of the stages of a host at one event.** `step` of `flow` counts at the stages that list the flow in `side`, and then
    each stage that has all its inputs starts. If no counter moves, two results are allowed: nothing happens, or a stage that was ready before the
    event starts. They differ only if such a stage waits, and no theorem here excludes that. The shipped code looks for ready stages also after a
    segment that extends the prefix by zero bytes. -/
def Feeds (net : image.SimulationImage) (node : event.NodeId) (now : U64) (sel : Option roce_selective.HostSelectiveRoceState)
    (side : image.StageDependencies → image.StagePredecessors) (flow : event.FlowId) (step : StageSpec.Progress)
    (t : Tables) (ms : List Begun) (t' : Tables) : Prop :=
  ∃ stages, CountedAt net.stage_joins.deref side t.senders.length flow step t.stages stages ∧
    Launching net node now sel (stages ≠ t.stages) { t with stages := stages } ms t'

variable {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState} {b c : Board}
  {ms : List Begun}

/-- The tables stay sound when their stages have counted. -/
theorem Hosted.counts (H : Hosted net b) {b' : Board} (senders : b'.senders = b.senders) (keyed : Keyed b'.causes)
    (table : b'.index.generators_by_flow = b.index.generators_by_flow)
    (indexed : StageIndexed net.stage_joins.deref b.senders.val.length b'.stages.val b'.index)
    (plan : planned b'.stages.val = planned b.stages.val) : Hosted net b' where
  sound := ⟨keyed, by rw [table, senders]; exact H.sound.finds, by rw [senders]; exact H.sound.sole⟩
  counted := by rw [senders]; exact H.counted
  indexed := by rw [senders]; exact indexed
  listing := H.listing.planned plan
  owned p r at' f mem := by
    obtain ⟨r₀, was, eq⟩ := planned_back plan at'
    have same' : r₀.dependencies.local = r.dependencies.local := congrArg (·.dependencies.local) eq
    obtain ⟨q, g, t, there, flow, stage⟩ := H.owned p r₀ was f (same' ▸ mem)
    obtain ⟨t', stage', _⟩ := planned_back plan.symm stage
    exact ⟨q, g, t', by rw [senders]; exact there, flow, stage'⟩

/-- The tables stay sound when senders have moved and keep their flows. -/
theorem Hosted.reflowed (H : Hosted net b) {b' : Board} (stages : b'.stages = b.stages) (causes : b'.causes = b.causes) (index : b'.index = b.index)
    (same' : b'.senders.val.map (·.flow) = b.senders.val.map (·.flow)) (counted : ∀ g ∈ b'.senders.val, Windowed g) : Hosted net b' := by
  have flows : ∀ {i : Nat} {h : image.FlowGeneratorState}, b'.senders.val[i]? = some h → ∃ h0, b.senders.val[i]? = some h0 ∧ h0.flow = h.flow := by
    intro i h at'
    have here := congrArg (·[i]?) same'
    simp only [List.getElem?_map, at', Option.map_some] at here
    exact Option.map_eq_some_iff.mp here.symm
  have count : b'.senders.val.length = b.senders.val.length := by simpa using congrArg List.length same'
  refine ⟨⟨by rw [causes]; exact H.sound.keyed, fun is first at' => ?_, fun one two eq => ?_⟩, counted, by rw [stages, index, count]; exact H.indexed,
    by rw [stages]; exact H.listing, fun p r at' f mem => ?_⟩
  · obtain ⟨h0, there, flow⟩ := flows at'
    rw [← flow]; exact H.sound.finds (by rw [← index]; exact is) first there
  · obtain ⟨h0, there, flow⟩ := flows one
    obtain ⟨h1, there', flow'⟩ := flows two
    exact H.sound.sole there there' (flow.trans (eq.trans flow'.symm))
  · rw [stages] at at'
    obtain ⟨q, g, t, there, flow, stage⟩ := H.owned p r at' f mem
    have here := congrArg (·[q]?) same'
    simp only [List.getElem?_map, there, Option.map_some] at here
    obtain ⟨g', now, eq⟩ := Option.map_eq_some_iff.mp here
    exact ⟨q, g', t, now, eq.trans flow, by rw [stages]; exact stage⟩

/-- The tables stay sound when one sender has moved and keeps its flow and its counters. -/
theorem Hosted.moved (H : Hosted net b) {b' : Board} (stages : b'.stages = b.stages) (causes : b'.causes = b.causes) (index : b'.index = b.index)
    (fixed : b'.senders.val.map fixedOf = b.senders.val.map fixedOf) (counted : ∀ g ∈ b'.senders.val, Windowed g) : Hosted net b' :=
  H.reflowed stages causes index (by have := congrArg (List.map Prod.fst) fixed; simpa [List.map_map, Function.comp_def, fixedOf] using this) counted

/-- **Bytes from another host.** The shipped calls count them and start what is ready, as the specification says. -/
theorem _root_.DispatchProof.HostArm.Arrived.feeds {flow : event.FlowId} {q size n : U64} (H : Hosted net b)
    {stop : U64} (stands : SendersStand stop sel b.senders.val b.stages.val) (none' : b.causes = noCauses)
    (does : Arrived net node now flow (.Segment q size n) b ms c) :
    Feeds net node now sel (·.inbound) flow (.delivered n.val) (tablesOf b) ms (tablesOf c) := by
  obtain ⟨stages, index, causes, run, starts⟩ := does
  obtain ⟨-, C, table, keys⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) run
  have H' : Hosted net { b with stages := keptStages stages, index := index, causes := causes } :=
    H.counts rfl (keys H.sound.keyed) table (counted_indexed run H.indexed) C.same
  have counts := delivered_at run H.indexed H.listing
  refine ⟨stages.items.val, counts, ?_⟩
  refine starts.launching H'.sound H'.counted (stands.counted counts).1 H'.indexed fun empty moved => moved ?_
  have quiet := (delivered_quiet run).2 (by rw [none', empty]; rfl)
  exact congrArg (·.val) quiet

/-- **The end of a flow at its own host**, before the starts. -/
theorem Hosted.completes {flow : event.FlowId} {signal : scalar.CompletionSignal} {gens stages index causes} (H : Hosted net b)
    (none' : b.causes = noCauses) (within : Within b.stages.val)
    (run : scalar.complete_local_successors (lentSenders b.senders) (lentStages b.stages) b.index flow signal b.causes =
      ok (gens, stages, index, causes)) :
    CountedAt net.stage_joins.deref (·.local) b.senders.val.length flow .completed b.stages.val stages.items.val ∧
      Hosted net { b with stages := keptStages stages, index := index, causes := causes } ∧
      (causes.causes.val = [] → stages.items.val = b.stages.val) := by
  obtain ⟨-, C, table, keys⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) run
  refine ⟨completed_at run H.indexed H.listing within, H.counts rfl (keys H.sound.keyed) table (completed_indexed run H.indexed).1 C.same, fun empty => ?_⟩
  exact congrArg (·.val) ((completed_spec run).2.2 (by rw [none', empty]; rfl))

/-- A flow without a stage is no parent, so its end counts nowhere. -/
theorem Hosted.parentless {flow : event.FlowId} (H : Hosted net b)
    (alone : ∀ (q : Nat) (g : image.FlowGeneratorState) (t : image.CollectiveStage), b.senders.val[q]? = some g → g.flow = flow →
      b.stages.val[q]? ≠ some (some t)) :
    CountedAt net.stage_joins.deref (·.local) b.senders.val.length flow .completed b.stages.val b.stages.val := by
  refine ⟨rfl, fun p s at' => ⟨s, at', rfl, rfl, ?_⟩⟩
  rw [ite_eq_right]
  rintro ⟨⟨_, mem⟩, _⟩
  obtain ⟨q, g, t, there, own, stage⟩ := H.owned p s at' flow mem
  exact alone q g t there own stage

/-- **The last feedback of a pair or of a TCP flow** (`PairEnds`): the end of its flow counts. `found` says that the index has the
    sender `g` of the flow. -/
theorem _root_.DispatchProof.HostArm.PairEnds.completes {ack : image.PacketDescriptor} {number origin bytes : U64} (H : Hosted net b)
    (none' : b.causes = noCauses) (within : Within b.stages.val) {position : Usize} {g : image.FlowGeneratorState}
    (found : stage_index.HostStageIndex.first_generator b.index ack.flow = ok (some position, b.index))
    (here : b.senders.val[position.val]? = some g) (own : g.flow = ack.flow) (ends : PairEnds net ack number origin bytes b c) :
    CountedAt net.stage_joins.deref (·.local) b.senders.val.length ack.flow .completed b.stages.val c.stages.val ∧ Hosted net c ∧
      (c.causes.causes.val = [] → c.stages.val = b.stages.val) ∧ c.senders = b.senders ∧ c.next = b.next ∧ c.port = b.port ∧ c.pairs = b.pairs := by
  obtain ⟨o, first, ends⟩ := ends
  obtain rfl := (Prod.mk.inj (same (first.symm.trans found))).1
  simp only [Option.bind_some] at ends
  split at ends
  · rename_i none''
    subst ends
    refine ⟨H.parentless fun q g' t there flow stage => ?_, H, fun _ => rfl, rfl, rfl, rfl, rfl⟩
    rw [H.sound.sole there here (flow.trans own.symm)] at stage
    rw [stage] at none''; cases none''
  · obtain ⟨delay, stages, index, causes, _, run, rfl⟩ := ends
    obtain ⟨counts, H', quiet⟩ := H.completes none' within run
    exact ⟨counts, H', quiet, rfl, rfl, rfl, rfl⟩

/-- **The end of a flow whose own feedback may be its last** (`PairFollows`): nothing happens, or the end of the flow counts and the
    stages that are ready start. -/
theorem _root_.DispatchProof.HostArm.PairFollows.feeds {ack : image.PacketDescriptor} {ended : Option (U64 × U64 × U64)} (H : Hosted net b)
    {stop : U64} (stands : SendersStand stop sel b.senders.val b.stages.val)
    (none' : b.causes = noCauses) (within : Within b.stages.val) {position : Usize} {g : image.FlowGeneratorState}
    (found : stage_index.HostStageIndex.first_generator b.index ack.flow = ok (some position, b.index))
    (here : b.senders.val[position.val]? = some g) (own : g.flow = ack.flow) (does : PairFollows net node now ended ack b ms c) :
    ended = none ∧ ms = [] ∧ c = b ∨
      ended ≠ none ∧ Feeds net node now sel (·.local) ack.flow .completed (tablesOf b) ms (tablesOf c) := by
  cases ended with
  | none => obtain ⟨rfl, rfl⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
  | some t =>
  obtain ⟨number, origin, bytes⟩ := t
  obtain ⟨b1, ends, starts⟩ := does
  obtain ⟨counts, H1, quiet, senders, next, port, pairs⟩ := ends.completes H none' within found here own
  refine .inr ⟨by simp, b1.stages.val, counts, ?_⟩
  have := starts.launching H1.sound H1.counted (by rw [senders]; exact (stands.counted counts).1) H1.indexed (moved := b1.stages.val ≠ b.stages.val) fun empty moved => moved (quiet empty)
  have same' : tablesOf b1 = { tablesOf b with stages := b1.stages.val } := by unfold tablesOf; rw [senders, next, port, pairs]
  rw [← same']; exact this

/-- **The senders of the host stay in order** when stages count and start. No stage goes back to a state before its start. -/
theorem Feeds.stands {stop : U64} {side flow step} {t t' : Tables} (all : Feeds net node now sel side flow step t ms t')
    (old : SendersStand stop sel t.senders t.stages) (within : Within t.stages) :
    SendersStand stop sel t'.senders t'.stages ∧ Within t'.stages ∧ ∀ i, Dormant t'.stages i → Dormant t.stages i := by
  obtain ⟨stages, counts, starts⟩ := all
  obtain ⟨mid, same'⟩ := old.counted counts
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact ⟨mid, counts.within within, fun i => (same' i).mp⟩
  · obtain ⟨within', less⟩ := starts.fewer (counts.within within)
    exact ⟨starts.stands mid, within', fun i d => (same' i).mp (less i d)⟩

/-- Counting a completed step and starting eligible stages can reset a controller.
    The sender and receiver rows and the set of controllers are unchanged. -/
theorem Feeds.recovery {side flow step} {t t' : Tables} (all : Feeds net node now sel side flow step t ms t') :
    SameRecovery t.pairs t'.pairs ∧ ∀ f, (controlFor t'.pairs f).isSome = (controlFor t.pairs f).isSome := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact ⟨.refl _, fun _ => rfl⟩
  · exact starts.recovery

/-! ## The table of the senders

No step of the stages changes the table by which the host finds its senders. -/

theorem openings_table {b c : Board} {ms : List Begun} (all : Openings net node now b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  induction all with
  | done => rfl
  | more one _ ih => obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := one; exact ih.trans (refresh_table run)

theorem ensues_table {b c : Board} {ms : List Begun} (all : Ensues net node now b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  rcases all with ⟨_, _, rfl⟩ | ⟨_, all⟩
  · rfl
  · exact openings_table all

theorem arrived_table {flow progress} {b c : Board} {ms : List Begun} (all : Arrived net node now flow progress b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, _, counts, all⟩ := all
  exact (ensues_table all).trans (noted (fixed := plannedOf) (fun _ _ => rfl) counts).2.2.1

theorem ends_table {ack number origin bytes} {b c : Board} (ends : PairEnds net ack number origin bytes b c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, ends⟩ := ends
  split at ends
  · rw [ends]
  · obtain ⟨_, _, _, _, _, run, rfl⟩ := ends
    exact (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1

theorem step_table {packet last} {b c : Board} (step : PairStep net packet last b c) : c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairStep at step
  split at step
  · rw [step]
  · exact ends_table step

theorem follows_table {ended ack} {b c : Board} {ms : List Begun} (all : PairFollows net node now ended ack b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairFollows at all
  split at all
  · obtain ⟨_, rfl⟩ := all; rfl
  · obtain ⟨_, ends, starts⟩ := all; exact (ensues_table starts).trans (ends_table ends)

theorem ticks_table {message flow b mark} {k : HostArm.Kept} {port : TcpBurst.Port} {a : Raw} (does : StageTicks message flow k port a b mark) :
    (reindex k.index mark).map (·.index.generators_by_flow) = k.index.map (·.index.generators_by_flow) := by
  obtain ⟨slot, _, _, _, _, _, _, _, _, _, _, _, has, _, _, _, run, _, starts, _, rfl⟩ := does
  rw [has]
  exact congrArg some ((ensues_table starts).trans (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1)

end DispatchProof.OnSpec
