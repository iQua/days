import Proof.Dispatch.OnSpec.DcqcnSound
import Proof.Dispatch.OnSpec.HpccSound
import Proof.Dispatch.OnSpec.Records
import Proof.Dispatch.Occurs
import Proof.Dispatch.Frames
import Proof.Dispatch.StartArms
import Proof.Hpcc.SenderStart

/-! # The senders of queue pairs and of DCQCN

`Sound` says that a Go-back-N sender, an HPCC sender or a DCQCN source is in a good state. The checks of the validator give it at the start (`started`), each
call that writes a sender keeps it (`Good.moved`, `Fed.moved`), and the start of a stage does too (`Launches.sounds`). `resting` puts this
together: it holds in each state of a run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

/-- The sender is a queue pair without a selective record, so it recovers with Go-back-N. -/
def GoesBack (k : HostArm.Kept) (g : image.FlowGeneratorState) : Prop := ∃ r, g.kind = .Roce r ∧ Bare k.state.roce_selective g.flow

/-- A timer of the flow `n` is for a sender of the host that does not go back. -/
def OtherPair (k : HostArm.Kept) (n : Nat) : Prop := ∃ g ∈ k.state.generators.val, g.flow.val = n ∧ ¬GoesBack k g

/-- No host has a stage of a collective. -/
def Unstaged (net : image.SimulationImage) : Prop := ∀ s ∈ net.host_states.val, ¬Staged s.stages.val

/-- **The sender `g` that started as `g₀` is in a good state**: it is a Go-back-N sender, a DCQCN source or an HPCC sender if `g₀` is one.
    `s₀` is its host in the image. A queue pair with a selective record at its host is no Go-back-N sender. -/
structure Sound (net : image.SimulationImage) (s₀ : image.HostState) (g₀ g : image.FlowGeneratorState) : Prop where
  pair : ∀ r₀, g₀.kind = .Roce r₀ → Bare s₀.roce_selective g₀.flow → ∃ r, g.kind = .Roce r ∧ g.flow = g₀.flow ∧ Good g r
  source : ∀ d₀, g₀.kind = .Dcqcn d₀ → ∃ d, g.kind = .Dcqcn d ∧ Fed net.stop_time_ns g d
  window : ∀ q₀, g₀.kind = .Hpcc q₀ → ∃ q, g.kind = .Hpcc q ∧ Holding g q

/-- **Each sender of the LP is in a good state.** A switch has none. -/
def Senders (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ →
      List.Forall₂ (Sound net s₀) s₀.generators.val st.privateState.rest.state.generators.val
  | ⟨_, .switch, _⟩, _ => True

/-- The check of the rates includes the check of the controller. -/
theorem controlled (c : dcqcn.DcqcnController) (check : validate.dcqcn.controller_state c = ok (.Ok ())) :
    c.validate_state = ok (.Ok ()) := by
  unfold validate.dcqcn.controller_state at check
  obtain ⟨r, state, check⟩ := Start.bound check
  cases r with
  | Ok u => exact state
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at check

/-- The checks of the validator are about each sender of the image. -/
theorem started {im : image.SimulationImage} {via : Wiring.Choices} (p : Start.Passed im via) (bound : Bound im) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Sound im s g g := by
  intro s inS g inG
  refine ⟨fun r kind plain => ⟨r, kind, rfl, ?_⟩, fun d kind => ⟨d, kind, ?_⟩, fun q kind => ⟨q, kind, ?_⟩⟩
  · obtain ⟨mode, config, control⟩ := bound.pairs s inS g inG r kind
    have asked := p.asked s inS g inG
    unfold Asked at asked
    rw [kind] at asked
    obtain ⟨back, none'⟩ := plain
    exact Good.start mode config (controlled _ control) (asked.1 back none')
  · obtain ⟨_, _, _, _, _, _, _, check⟩ := bound.rated s inS g inG d kind
    exact Fed.start kind (bound.late s inS g inG d kind) check
  · obtain ⟨⟨_, _, config⟩, ⟨_, _, state⟩, closed⟩ := bound.windows s inS g inG q kind
    exact Holding.of (HpccProof.admitted config state closed)

section
variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k)
include now

/-- In an image without stages no host gets one. -/
theorem OccursAt.unstaged (flat : Unstaged net) : ¬Staged k.state.stages.val := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.planned
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at same
  obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [state]
  exact fun has => flat s₀ (List.mem_of_getElem? first) (Staged.planned eq.symm has)

/-- The host has a selective record for a flow exactly if it has one in the image. -/
theorem OccursAt.recorded {s₀ : image.HostState} (first : net.host_states.val[slot]? = some s₀) :
    recorded k.state.roce_selective = recorded s₀.roce_selective := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.records
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, first, Option.map_some, Option.some.injEq] at same
  rw [state]
  exact same

/-- The host has no selective record for a flow with cumulative feedback. -/
theorem OccursAt.bare (flow : event.FlowId) (plain : Edges.Cumulative net flow) : Bare k.state.roce_selective flow := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  rw [state]
  exact unrecorded_bare (plain.unrecorded still (slot := slot) (o := _) (by unfold others; rw [List.getElem?_mapIdx, host]; rfl))

end

section
variable {net : image.SimulationImage} {id slot : Nat} {input : RoleState Rows .host} {g : image.FlowGeneratorState}

/-- The host of a run has a host in the image. -/
theorem Senders.host (now : OccursAt net slot input.privateState.rest) : ∃ s₀, net.host_states.val[slot]? = some s₀ := by
  have ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s₀, first, _⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨s₀, first⟩

/-- What `Senders` says of the sender at one place of the host. -/
theorem Senders.at (all : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest) {i : Nat}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) : ∃ s₀ g₀, net.host_states.val[slot]? = some s₀ ∧
      s₀.generators.val[i]? = some g₀ ∧ recorded input.privateState.rest.state.roce_selective = recorded s₀.roce_selective ∧
      fixedOf g₀ = fixedOf g ∧ Sound net s₀ g₀ g := by
  have ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have here : s.generators.val[i]? = some g := by rw [state] at at'; exact at'
  have same := congrArg (·[i]?) eq
  simp only [List.getElem?_map, here, Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same
  have two := (List.forall₂_iff_get.mp (all s₀ first)).2 i (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] at two
  exact ⟨s₀, g₀, first, at₀, now.recorded first, eq, two⟩

/-- What `Senders` says of one sender of the host. -/
theorem Senders.one (all : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (mem : g ∈ input.privateState.rest.state.generators.val) : ∃ s₀ g₀, recorded input.privateState.rest.state.roce_selective = recorded s₀.roce_selective ∧
      fixedOf g₀ = fixedOf g ∧ Sound net s₀ g₀ g := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s₀, g₀, _, _, rest⟩ := all.at now at'
  exact ⟨s₀, g₀, rest⟩

/-- A Go-back-N sender of a run is in a good state. -/
theorem Senders.good (all : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (mem : g ∈ input.privateState.rest.state.generators.val) {r : image.RoceGenerator} (kind : g.kind = .Roce r)
    (plain : Bare input.privateState.rest.state.roce_selective g.flow) : Good g r := by
  obtain ⟨s₀, g₀, records, eq, sound⟩ := all.one now mem
  have flow : g₀.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  obtain ⟨r', kind', _, good⟩ := sound.pair _ old (flow ▸ bare_same records.symm plain)
  cases kind.symm.trans kind'
  exact good

/-- An HPCC sender of a run is in a good state. -/
theorem Senders.window (all : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (mem : g ∈ input.privateState.rest.state.generators.val) {q : hpcc.HpccGenerator} (kind : g.kind = .Hpcc q) : Holding g q := by
  obtain ⟨s₀, g₀, records, eq, sound⟩ := all.one now mem
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  obtain ⟨q', kind', holds⟩ := sound.window _ old
  cases kind.symm.trans kind'
  exact holds

/-- A DCQCN source of a run is admitted. -/
theorem Senders.fed (all : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (mem : g ∈ input.privateState.rest.state.generators.val) {d : image.DcqcnGenerator} (kind : g.kind = .Dcqcn d) :
    Fed net.stop_time_ns g d := by
  obtain ⟨s₀, g₀, records, eq, sound⟩ := all.one now mem
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  obtain ⟨d', kind', fed⟩ := sound.source _ old
  cases kind.symm.trans kind'
  exact fed

end

end DispatchProof.OnSpec
