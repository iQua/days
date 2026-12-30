import Proof.Dispatch.OnSpec.NsccRows

/-! # One sender in the image and at every cut -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

/-- The unique host, table position and transport possible for this flow. -/
structure Located (p : Pair) (node : NodeDescriptor) (gens : List image.FlowGeneratorState) : Prop where
  unique : ∀ {i g}, gens[i]? = some g → g.flow = p.flow → node = p.source ∧ i = p.place ∧ QueuePair g
  has : node = p.source → ∃ g, gens[p.place]? = some g ∧ g.flow = p.flow

theorem Located.pair (loc : Located p node gens) (own : node = p.source) :
    ∃ g, gens[p.place]? = some g ∧ QueuePair g := by
  obtain ⟨g, at', flow⟩ := loc.has own
  exact ⟨g, at', (loc.unique at' flow).2.2⟩

theorem Located.tcps (loc : Located p node gens) : Tcps (· = p.flow) gens := by
  intro i g t at' kind own
  exact (Sourced.tcp (g := g) kind).other (loc.unique at' own).2.2

/-- The facts needed once from the initial image. -/
structure PlacedPair (run : Setting HeapT M A Y) (p : Pair) : Prop where
  member : p.source ∈ run.image.nodes
  host : p.source.kind = .host
  slot : ∃ initial g, run.net.host_states.val[p.source.stateSlot]? = some initial ∧
    initial.generators.val[p.place]? = some g ∧ g.flow = p.flow ∧ QueuePair g
  one : OneSender run.net
  owned : ExactStateOwnership run.image

theorem PlacedPair.located (known : PlacedPair run p) {id slot : Nat} {k : HostArm.Kept}
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes) (now : OccursAt run.net slot k) :
    Located p ⟨id, .host, slot⟩ k.state.generators.val := by
  obtain ⟨initial, g₀, first, at₀, flow, pair⟩ := known.slot
  constructor
  · intro i g here own
    obtain ⟨s, src⟩ := now.host
    obtain ⟨prev, was, same, kinds⟩ := now.before src here
    obtain ⟨slotEq, place⟩ := known.one src first was at₀ (same.trans (own.trans flow.symm))
    have source := sole known.owned mem known.member ⟨known.host.symm, slotEq⟩
    subst i
    rw [slotEq, first] at src
    cases src
    cases was.symm.trans at₀
    exact ⟨source, rfl, kinds.mp pair⟩
  · intro source
    have eq : slot = p.source.stateSlot := congrArg NodeDescriptor.stateSlot source
    rw [← eq] at first
    obtain ⟨g, at', same, _⟩ := now.after first at₀
    exact ⟨g, at', same.trans flow⟩

variable {id slot : Nat} {parent : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

theorem PlacedPair.around (known : PlacedPair run p)
    (step : Crossing run m ⟨⟨id, .host, slot⟩, parent, input, res⟩ u) :
    Located p ⟨id, .host, slot⟩ input.privateState.rest.state.generators.val ∧
    Located p ⟨id, .host, slot⟩ res.nextState.privateState.rest.state.generators.val := by
  obtain ⟨_, before⟩ := step.source
  obtain ⟨_, after⟩ := step.result
  have here : input = m.localState ⟨id, .host, slot⟩ := step.input
  have next : u.localState ⟨id, .host, slot⟩ = res.nextState := step.here
  rw [here, ← next]
  exact ⟨known.located step.member (occurs before step.member), known.located step.member (occurs after step.member)⟩

end DispatchProof.OnSpec.Nscc
