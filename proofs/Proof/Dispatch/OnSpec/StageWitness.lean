import Proof.Accept.Stages
import Proof.Accept.Images.StagesSelective
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.OnSpec.StageRate

/-! # Compiled images that meet the premises of the rows with stages

Two ring all-reduces of two hosts, from [Stages.toml](../../../../tests/accept/Stages.toml) and
[StagesSelective.toml](../../../../tests/accept/StagesSelective.toml). The second one uses selective recovery on a link that PFC can pause. In
both, two of the four pairs wait for a stage that has not started. `startable` checks `Startable` on the exact definitions, and `resting_run`
says without a premise about the image that a shipped run from it never has a packet of a pair that waits. Neither image has a rate source,
so `rates_all` holds for them because there is nothing to check. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.OnSpec

theorem parents_none {joins : Slice event.FlowId} : HostArm.parents joins .None = [] := by
  unfold HostArm.parents image.StagePredecessors.join_run
  simp [Std.Array.empty]

theorem parents_one {joins : Slice event.FlowId} {flow : event.FlowId} : HostArm.parents joins (.One flow) = [flow] := rfl

/-- `Startable`, from one check for each stage and one for each sender with a stage. -/
theorem startable_of {im : image.SimulationImage} (staffed : HostArm.Staffed im)
    (stages : ∀ h ∈ im.host_states.val, ∀ o ∈ h.stages.val, ∀ r, o = some r →
      ((HostArm.parents im.stage_joins.deref r.dependencies.local).Nodup ∧ (HostArm.parents im.stage_joins.deref r.dependencies.inbound).Nodup) ∧
        (StageProof.current r.dependencies).finished ≤ (StageProof.required r.dependencies).finished ∧
        ∀ f ∈ HostArm.parents im.stage_joins.deref r.dependencies.local, 
          ((h.generators.val.zip h.stages.val).any fun p => decide (p.1.flow = f) && p.2.isSome) = true)
    (waiting : ∀ h ∈ im.host_states.val, ∀ p ∈ h.generators.val.zip h.stages.val, ∀ t, p.2 = some t → t.activated = false →
      ∀ r, p.1.kind = .Roce r → (r.window_parked = false ∧ r.pacer_armed = false ∧ p.1.bytes_emitted.val ≤ r.snd_una.val) ∧
        ∀ q ∈ im.initial_packets.val, travels q = true → p.1.flow ≠ q.flow) : Startable im where
  staffed := staffed
  joined :=
    { listing := fun h mh p r at' => (stages h mh _ (List.mem_of_getElem? at') r rfl).1
      owned := fun h mh p r at' f mem => by
        obtain ⟨x, inside, both⟩ := List.any_eq_true.mp ((stages h mh _ (List.mem_of_getElem? at') r rfl).2.2 f mem)
        obtain ⟨flow, some'⟩ := Bool.and_eq_true_iff.mp both
        have flow := of_decide_eq_true flow
        obtain ⟨t, stage⟩ := Option.isSome_iff_exists.mp some'
        obtain ⟨q, there⟩ := List.mem_iff_getElem?.mp inside
        obtain ⟨g, s⟩ := List.getElem?_zip_eq_some.mp there
        exact ⟨q, x.1, t, g, flow, by rw [s, stage]⟩ }
  within h mh p r at' := (stages h mh _ (List.mem_of_getElem? at') r rfl).2.1
  idle h mh i g r off at' kind := by
    obtain ⟨t, stage, off⟩ := off
    obtain ⟨parked, armed, sent⟩ := (waiting h mh _ (paired at' stage) t rfl off r kind).1
    exact ⟨parked, armed, sent⟩
  unsent q mq moves h mh i g r off at' kind := by
    obtain ⟨t, stage, off⟩ := off
    exact (waiting h mh _ (paired at' stage) t rfl off r kind).2 q mq moves

/-- Each queue pair has a tick to come, or its stage has not started. -/
@[simp] def Set' (gens : List image.FlowGeneratorState) (stages : List (Option image.CollectiveStage)) : Prop :=
  gens.length = stages.length ∧ ((gens.zip stages).all fun p => match p.1.kind with
    | .Roce r => r.pacer_armed || p.2.any (!·.activated)
    | _ => true) = true

theorem Set'.quiet {gens : List image.FlowGeneratorState} {stages : alloc.vec.Vec (Option image.CollectiveStage)}
    (set : Set' gens stages.val)
    {i : Nat} {g : image.FlowGeneratorState} {r : image.RoceGenerator} (at' : gens[i]? = some g)
    (kind : g.kind = .Roce r) (on : PfcControl.Host.activeAt stages.deref i = true) : r.pacer_armed = true := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨o, stage⟩ : ∃ o, stages.val[i]? = some o := ⟨_, List.getElem?_eq_getElem (set.1 ▸ inside)⟩
  have here := List.all_eq_true.mp set.2 _ (paired at' stage)
  simp only [kind, Bool.or_eq_true] at here
  rcases here with armed | off
  · exact armed
  · cases o with
    | none => cases off
    | some t =>
      have off : t.activated = false := by simpa using off
      simp [PfcControl.Host.activeAt, slice_val, stage, off] at on

/-- **No queue pair waits for a link that nothing has paused**, if each pair whose stage has started has a tick to come. -/
theorem quiet_link {net : image.SimulationImage} {s : image.HostState} {l : image.HostPfcState}
    (free : ∀ c ∈ l.paused_by_controller.val, c.entries = []) (none' : ∀ w ∈ l.pause_parked.val, w.entries = [])
    (set : Set' s.generators.val s.stages.val) :
    HostArm.LinkSound net s s.generators.val s.stages.deref l where
  sets c mem := by simp [SwitchArm.Ascending, free c mem]
  order w mem := by simp [none' w mem]
  stalled i g₀ r₀ g r cls _ _ _ _ at' kind c w here := by
    simp only [HostArm.members, none' w (List.mem_of_getElem? here), List.map_nil, List.not_mem_nil, false_iff, not_and]
    intro _ on
    have := Set'.quiet (stages := s.stages) set at' kind on
    simp [HostArm.Stalled, PfcControl.HostRole.ParkedWork, PfcControl.Grid.senderState, PfcControl.Grid.pacerFor, this]

/-- `Recovery` for an image in which no pair waits for the link, and each pair whose stage has started has a tick to come. -/
theorem recovery_of {im : image.SimulationImage}
    (empty : ∀ h ∈ im.host_states.val, ∀ l, h.pfc = some l → ∀ w ∈ l.pause_parked.val, w.entries = [])
    (set : ∀ h ∈ im.host_states.val, Set' h.generators.val h.stages.val)
    (cursors : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∃ s, HostArm.recordFor h.roce_selective g.flow = some s ∧ s.repair_cursor.val = 0)
    (receivers : ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state → ∀ p ∈ state.receivers.val,
      ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.kind = .Roce r ∧ HostArm.recordFor h'.roce_selective g.flow = some s ∧
        validate.selective.receiver r s p = ok (.Ok ())) : Recovery im where
  cursors h mh g mg r s _ is x _ := by
    obtain ⟨s', look, first⟩ := cursors h mh g mg
    cases is.symm.trans look
    rw [first]; exact Nat.zero_le x
  receivers := receivers
  waits h mh l link i g r s cls at' kind _ _ c w here := by
    simp only [HostArm.members, empty h mh l link w (List.mem_of_getElem? here), List.map_nil, List.not_mem_nil, false_iff, not_and]
    intro _ on
    have := Set'.quiet (stages := h.stages) (set h mh) at' kind on
    simp [SelectiveProof.Held, SelectiveProof.waitsOn, SelectiveProof.selectiveSenderState, SelectiveProof.selectivePacer, this]

set_option hygiene false in
/-- `Startable` for the image `compiled` of the open namespace. -/
macro "startable_premise" : command => `(
theorem startable : Startable compiled := by
  refine startable_of staging.staffed ?_ ?_
  · look [parents_none, parents_one, StageProof.current, StageProof.required]
  · intro h mh
    revert h
    pairs
    look [travels, Carrying, kindOf])

end DispatchProof.OnSpec

/-- **`shipped_resting` for an image that the validator accepted**, with the premises of a stage. -/
theorem DispatchProof.Accept.accepted_resting {HeapT M A Y : Type} [Ord M] {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A}
    {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {last'}
    (a : Accepted HPCC SPRAY SWIFT im last') (plain : SWIFT = false) (stages : OnSpec.Startable im) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, OnSpec.Resting (Start.first HPCC SPRAY c d sides im x log).setting s ∧ f.parent ∈ s.pending ∧
      f.input = s.localState f.node := by
  subst plain
  intro f mem
  obtain ⟨s, rests, _, rest⟩ := OnSpec.shipped_resting a.premises.1 a.recovery stages start o run f mem
  exact ⟨s, rests, rest⟩

/-- What `accepted_resting` says of each shipped run from the image `im`, in short. -/
def DispatchProof.Accept.RestingRun (im : image.SimulationImage) : Prop :=
  ∀ {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {x final : Rust}
    {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} (_ : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (_ : Driven (Start.first false false c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (_ : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after),
    ∀ f ∈ frames, ∃ s, OnSpec.Resting (Start.first false false c d sides im x log).setting s ∧ f.parent ∈ s.pending ∧
      f.input = s.localState f.node

namespace DispatchProof.Accept.Stages
open DispatchProof.OnSpec
attribute [local congr] lazy
set_option maxHeartbeats 4000000
startable_premise
/-- The image has no rate source, so there is nothing to check. -/
theorem rates_all : OnSpec.RatesAll compiled := fun h inS g inG r kind =>
  absurd kind ((by look [] : ∀ h ∈ compiled.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind ≠ .Rate r) h inS g inG r)

/-- **No state of a shipped run from this image has a packet of a pair that waits for its stage.** -/
theorem resting_run : RestingRun compiled := fun start _ o _ _ _ _ _ _ run => by
  obtain ⟨_, a⟩ := image_accepted
  exact accepted_resting a rfl startable start o run
end DispatchProof.Accept.Stages

namespace DispatchProof.Accept.StagesSelective
open DispatchProof.OnSpec
attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- `transport_premises` uses the lemma with this name. The image has pairs that wait for a stage, so it needs the one above. -/
theorem quiet_link {net : image.SimulationImage} {s : image.HostState} {l : image.HostPfcState}
    (free : ∀ c ∈ l.paused_by_controller.val, c.entries = []) (none' : ∀ w ∈ l.pause_parked.val, w.entries = [])
    (set : Set' s.generators.val s.stages.val) :
    HostArm.LinkSound net s s.generators.val s.stages.deref l := OnSpec.quiet_link free none' set

theorem recovery : OnSpec.Recovery compiled := by
  apply OnSpec.recovery_of
  · each []
    all_goals
      intro l has
      cases has
      look [Small.eight]
  · each []
    all_goals exact ⟨rfl, rfl⟩
  · each []
    all_goals exact ⟨_, HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), rfl⟩
  · each []
    all_goals
      intro state has
      obtain rfl := Option.some.inj has
      each []
      all_goals
        first
          | (refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_self, _, _, rfl, HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _, _, rfl,
               HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[1], List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self, _, _, rfl,
               HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[1], List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _, _, rfl,
               HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), ?_⟩
             compute [no_bits, first_word, first_bit]; done)

theorem vetted : OnSpec.Vetted compiled := by apply vetted_of; each [HostArm.receiversOf] <;> simp

theorem rates : OnSpec.Rates compiled := rates_of (by look [])

theorem constants : OnSpec.Constants compiled := by
  apply constants_of
  each []
  all_goals left; look []

theorem answered : ∀ s ∈ compiled.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
    ∃ t ∈ compiled.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf compiled g.flow = some f →
      ∃ bytes caused, validate.packets.reply (reads (replyBytes compiled)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
  apply answered_of
  each [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded]
  all_goals
    look [replyBytes, HostArm.receiversOf, HostArm.recorded]
    try compute [reads, replyBytes, HostArm.receiversOf, HostArm.recorded]

list_premises
extra_premises
table_premises 6#u64
notes_premise
path_premises
selective_premises
transport_premises false
staging_premise
startable_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false compiled last := by accepted
/-- The image has no rate source, so there is nothing to check. -/
theorem rates_all : OnSpec.RatesAll compiled := fun h inS g inG r kind =>
  absurd kind ((by look [] : ∀ h ∈ compiled.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind ≠ .Rate r) h inS g inG r)

/-- **No state of a shipped run from this image has a packet of a pair that waits for its stage.** -/
theorem resting_run : RestingRun compiled := fun start _ o _ _ _ _ _ _ run => by
  obtain ⟨_, a⟩ := image_accepted
  exact accepted_resting a rfl startable start o run
end DispatchProof.Accept.StagesSelective
