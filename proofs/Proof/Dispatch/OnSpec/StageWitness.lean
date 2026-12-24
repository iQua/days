import Proof.Accept.Stages
import Proof.Accept.Images.StagesSelective
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.OnSpec.StageRate
import Proof.Dispatch.OnSpec.HostControl

/-! # Compiled images that meet the premises of the rows with stages

Two ring all-reduces of two hosts, from [Stages.toml](../../../../tests/accept/Stages.toml) and
[StagesSelective.toml](../../../../tests/accept/StagesSelective.toml). The second one uses selective recovery on a link that PFC can pause. In
both, two of the four pairs wait for a stage that has not started. `Accepted` has `Startable` for both, and `resting_run`
says without a premise about the image that a shipped run from it never has a packet of a pair that waits. `linked_run` says the
same of the waiting sets of a link that PFC can pause, and `sleeping_waits` has a pair with data and no tick that is in no set. No run
from these images is evaluated. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

/-- **`shipped_resting` for an image that the validator accepted**, without a premise about its stages. -/
theorem DispatchProof.Accept.accepted_resting {HeapT M A Y : Type} [Ord M] {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A}
    {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {last'}
    (a : Accepted HPCC SPRAY SWIFT im last') (plain : SWIFT = false) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, OnSpec.Resting (Start.first HPCC SPRAY c d sides im x log).setting s ∧ f.parent ∈ s.pending ∧
      f.input = s.localState f.node := by
  subst plain
  intro f mem
  obtain ⟨s, rests, _, rest⟩ := OnSpec.shipped_resting a.premises.1 a.recovery a.startable start o run f mem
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
/-- **No state of a shipped run from this image has a packet of a pair that waits for its stage.** -/
theorem resting_run : RestingRun compiled := fun start _ o _ _ _ _ _ _ run => by
  obtain ⟨_, a⟩ := image_accepted
  exact accepted_resting a rfl start o run
end DispatchProof.Accept.Stages

namespace DispatchProof.Accept.StagesSelective
open DispatchProof.OnSpec
attribute [local congr] lazy
set_option maxHeartbeats 4000000

parking_premise

theorem received : OnSpec.Attended compiled := by
  apply received_of
  each []
  all_goals
    intro state has
    obtain rfl := Option.some.inj has
    each []
    all_goals
        first
          | (refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_self, _, _, rfl, ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _, _, rfl,
               ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[1], List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self, _, _, rfl,
               ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, ?_⟩
             compute [no_bits, first_word, first_bit]; done)
          | (refine ⟨hosts[1], List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, _, _, rfl,
               ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, ?_⟩
             compute [no_bits, first_word, first_bit]; done)

theorem vetted : OnSpec.Vetted compiled := by apply vetted_of; each [HostArm.receiversOf] <;> simp

theorem rates : OnSpec.RatesAll compiled := rates_of (by look [])

theorem constants : OnSpec.ConstantsAll compiled := by
  apply constants_of
  each [List.zipIdx_cons, List.zipIdx_nil]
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
sender_premises asked
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false compiled last := by accepted
/-- **No state of a shipped run from this image has a packet of a pair that waits for its stage.** -/
theorem resting_run : RestingRun compiled := fun start _ o _ _ _ _ _ _ run => by
  obtain ⟨_, a⟩ := image_accepted
  exact accepted_resting a rfl start o run

/-- **In each state of a shipped run from this image, the waiting sets of a host hold exactly the pairs whose stage has started and that wait
    for the link.** -/
theorem linked_run {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {x final : Rust}
    {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} (start : Start.Starts compiled mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides compiled x log).setting.image}
    (o : Driven (Start.first false false c d sides compiled x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first false false c d sides compiled x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, HostLinks compiled f.node f.input := by
  obtain ⟨_, a⟩ := image_accepted
  have p := a.premises.1
  exact linking (r := (Start.first false false c d sides compiled x log).setting) p.toPassed p.bound a.recovery p.separate a.startable rfl rfl
    (shipped_sided p a.recovery a.startable start o run) start run

/-- **The condition on the stage is needed**: at the first host, the second pair has data to send and no next tick, and its stage has not
    started. It is in no waiting set. -/
theorem sleeping_waits : ∃ s ∈ compiled.host_states.val, ∃ g r o l, s.generators.val[1]? = some g ∧ g.kind = .Roce r ∧
    HostArm.recordFor s.roce_selective g.flow = some o ∧ s.pfc = some l ∧ SelectiveProof.Held g r o ∧ ¬HasStarted s.stages 1 ∧
    ∀ w ∈ l.pause_parked.val, HostArm.members w = [] := by
  refine ⟨hosts[0], List.mem_cons_self, _, _, _, _, rfl, rfl, HostArm.recordFor_some (by compute; exact ⟨rfl, rfl⟩), rfl, ?_, ?_, ?_⟩
  · exact ⟨by rfl, rfl⟩
  · decide
  · look [Small.eight]
end DispatchProof.Accept.StagesSelective
