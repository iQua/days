import Proof.Dispatch.OnSpec.DcqcnSound
import Proof.Dispatch.OnSpec.Records
import Proof.Dispatch.Occurs
import Proof.Dispatch.Frames
import Proof.Dispatch.StartArms

/-! # The senders of queue pairs and of DCQCN in a whole run

The checks of the validator put each Go-back-N sender and each DCQCN source in a good state. Each call that writes one
keeps it so (`Good.moved`, `Fed.moved`). So in each state of the run they are in a good state (`senders_sound`).

This holds for an image without stages. The start of a stage also writes its sender, and that call is not covered yet. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

/-- The sender is a queue pair without a selective record, so it recovers with Go-back-N. -/
def GoesBack (k : HostArm.Kept) (g : image.FlowGeneratorState) : Prop := ∃ r, g.kind = .Roce r ∧ Bare k.state.roce_selective g.flow

/-- A timer of the flow `n` is for a sender of the host that does not go back. -/
def OtherPair (k : HostArm.Kept) (n : Nat) : Prop := ∃ g ∈ k.state.generators.val, g.flow.val = n ∧ ¬GoesBack k g

/-- No host has a stage of a collective. -/
def Unstaged (net : image.SimulationImage) : Prop := ∀ s ∈ net.host_states.val, ¬Staged s.stages.val

/-- **The sender `g` that started as `g₀` is in a good state**: it is a Go-back-N sender or a DCQCN source if `g₀` is one.
    `s₀` is its host in the image. A queue pair with a selective record at its host is no Go-back-N sender. -/
structure Sound (net : image.SimulationImage) (s₀ : image.HostState) (g₀ g : image.FlowGeneratorState) : Prop where
  pair : ∀ r₀, g₀.kind = .Roce r₀ → Bare s₀.roce_selective g₀.flow → ∃ r, g.kind = .Roce r ∧ g.flow = g₀.flow ∧ Good g r
  source : ∀ d₀, g₀.kind = .Dcqcn d₀ → ∃ d, g.kind = .Dcqcn d ∧ Fed net.stop_time_ns g d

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
  refine ⟨fun r kind plain => ⟨r, kind, rfl, ?_⟩, fun d kind => ⟨d, kind, ?_⟩⟩
  · obtain ⟨mode, config, control⟩ := bound.pairs s inS g inG r kind
    have asked := p.asked s inS g inG
    unfold Asked at asked
    rw [kind] at asked
    obtain ⟨back, none'⟩ := plain
    exact Good.start mode config (controlled _ control) (asked.1 back none')
  · obtain ⟨_, _, _, _, _, _, _, check⟩ := bound.rated s inS g inG d kind
    exact Fed.start kind (bound.late s inS g inG d kind) check

private theorem compose {T : Type} {P Q : T → T → Prop} (step : ∀ {x y z}, P x y → Q y z → P x z) {l m n : List T}
    (one : List.Forall₂ P l m) (two : List.Forall₂ Q m n) : List.Forall₂ P l n := by
  induction one generalizing n with
  | nil => cases two; exact .nil
  | cons h _ ih => cases two with | cons h' t => exact .cons (step h h') (ih t)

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

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host keeps its senders in a good state.** -/
theorem Senders.step {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {h : model.TransitionHandler}
    (flat : Unstaged r.net) (now : OccursAt r.net slot input.privateState.rest)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val) (old : Senders r.net ⟨id, .host, slot⟩ input) :
    Senders r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have path := host_moves (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call
  have image := now.occurs.image
  have counted := now.occurs.counted
  have alone := now.unstaged flat
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have one : ∀ {g₀ g g'}, Relation.ReflTransGen (Moved r.HPCC input.privateState.rest a) g g' → Sound r.net s₀ g₀ g → Sound r.net s₀ g₀ g' := by
    intro g₀ g g' path sound
    induction path with
    | refl => exact sound
    | tail _ last ih =>
      refine ⟨fun r₀ kind₀ cumulative => ?_, fun d₀ kind₀ => ?_⟩
      · obtain ⟨r1, kind, flow, good⟩ := ih.pair r₀ kind₀ cumulative
        obtain ⟨r2, kind', flow', good'⟩ := good.moved last alone counted (plain _ (flow ▸ cumulative)) kind
        exact ⟨r2, kind', flow'.trans flow, good'⟩
      · obtain ⟨d1, kind, fed⟩ := ih.source d₀ kind₀
        rw [← image] at fed time ⊢
        exact fed.moved last alone time kind
  exact compose (P := Sound r.net s₀) (Q := Relation.ReflTransGen (Moved r.HPCC input.privateState.rest a)) (fun sound path => one path sound) (old s₀ first) path

/-- A switch step keeps no sender. The states of a run start and stay sound. -/
theorem senders_sound {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (bound : Bound im) (flat : Unstaged im) (own : r.net = im)
    (stop : r.image.stopTimeNs = im.stop_time_ns.val) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Senders im f.node f.input := by
  subst own
  refine (run.loop.always (Senders r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      intro s₀ first
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
        (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
        rw [state, copy.1]; rfl
      rw [same]
      exact List.forall₂_same.mpr (started p bound s₀ (List.mem_of_getElem? first))
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, _, eq⟩ := run.shown f mem
    have time := Run.within run.serial f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called eq time
    subst parent
    cases role with
    | switch => trivial
    | host => exact Senders.step flat (by subst eq; exact occurs sync member) called (time.trans_eq stop) old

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
