import Proof.Dispatch.OnSpec.SwiftRun

/-! # The pacing timer of a Swift sender in a run

`swift_run_on_spec` says that each step of a run is some step of the specifications. `swift_ticks` names the step: each pacing timer of a
Swift sender is the step `SwiftTick` of this sender. [StagesSwiftRun.lean](../../Accept/StagesSwiftRun.lean) uses it for a concrete run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- Each step runs at the LP that its event names. -/
theorem _root_.DispatchProof.Loop.targeted {H M A : Type} {S : StateFamily} {c : Containers H M A} {image : SimulationImage S} {body : Body S}
    {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}
    (loop : Loop c image body cut q before frames last after) : ∀ f ∈ frames, f.node ∈ image.nodes ∧ f.node.id = f.parent.target := by
  induction loop with
  | stop => exact fun f mem => absurd mem List.not_mem_nil
  | next dispatch _ _ _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have ⟨member, parent, _, _, returned, _⟩ := dispatch.call
      exact ⟨member, by rw [parent]; exact returned.target⟩
    · exact ih g mem

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {net : image.SimulationImage} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- **A pacing timer with the flow of a Swift sender of the host is a tick of this sender.** `g₀` is this sender in the image. -/
theorem swift_ticked (one : OneSender net) (sided : OneSided net) (now : OccursAt net slot input.privateState.rest) (all : Healthy net ⟨id, .host, slot⟩ input)
    {s₀ : image.HostState} (first : net.host_states.val[slot]? = some s₀) {i : Nat} {g₀ : image.FlowGeneratorState}
    (at₀ : s₀.generators.val[i]? = some g₀) {q₀ : image.SwiftGenerator} {flow : Nat} (has : g₀.flow.val = flow) (swift : g₀.kind = .Swift q₀)
    (named : (r.image.packetIdentity a.payload.val).flow = flow) (plain : ¬Deferred (r.image.packetIdentity a.payload.val).kind)
    (call : swiftBodies r .HostPacingTimer .HostPacingTimer (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftTick net a seq input res := by
  obtain ⟨g₁, at₁, fixed⟩ : ∃ g₁, input.privateState.rest.state.generators.val[i]? = some g₁ ∧ fixedOf g₁ = fixedOf g₀ := by
    have same := congrArg (·[i]?) (now.fixed first)
    simp only [List.getElem?_map, at₀, Option.map_some] at same
    exact Option.map_eq_some_iff.mp same
  have flow₁ : g₁.flow = g₀.flow := congrArg Prod.fst fixed
  have kind₁ : ∃ q, g₁.kind = .Swift q := by
    have := congrArg Prod.snd fixed
    simp only [fixedOf, swift] at this
    revert this
    cases g₁.kind <;> simp
  /- The sender that the call finds is this one. -/
  have own : ∀ {f : event.FlowId} {position : Usize} {g : image.FlowGeneratorState}, f.val = (r.image.packetIdentity a.payload.val).flow →
      input.privateState.rest.finds f (some position) → input.privateState.rest.state.generators.val[position.val]? = some g → ∃ q, g.kind = .Swift q := by
    intro f position g is finds at'
    have same : g.flow = g₁.flow := UScalar.eq_of_val_eq (by
      rw [now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at', is, named, flow₁, has])
    have place := now.single one _ _ _ _ at' at₁ same
    rw [place] at at'
    cases Option.some.inj (at'.symm.trans at₁)
    exact kind₁
  obtain ⟨_, _, _, _, _, _, plan, call⟩ := call
  have result := call.result
  have follows : Follows a seq plan res := ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
  obtain ⟨_, b, m, does, rfl⟩ := call.does
  cases does with
  /- The host has no Swift receiver of this flow. -/
  | drain _ named' _ does =>
    obtain ⟨rs, position, r', _, _, has', found, there, _⟩ := does
    obtain ⟨r₁, there', called⟩ := position_flow found
    obtain rfl := Option.some.inj (there'.symm.trans there)
    obtain ⟨x, s, still, host, state, _⟩ := now
    have has' : s.swift_receivers = some rs := by rw [state] at has'; exact has'
    refine absurd ?_ (sided.here still host (r := r₁) (g := g₁) (by simp only [receiversOf, has', Option.map_some, Option.getD_some]; exact List.mem_of_getElem? there)
      (List.mem_of_getElem? (by rw [state] at at₁; exact at₁)))
    exact UScalar.eq_of_val_eq (by rw [flow₁, has, ← named, ← named']; exact congrArg (·.val) (Result.ok_injective called).symm)
  | sender does =>
    cases does with
    | pair _ named' does =>
      rcases swift_tick now all does follows with row | ⟨position, g, finds, at', no⟩
      · exact row
      · obtain ⟨q, is⟩ := own named' finds at'
        exact absurd is (no q)
    | source carries => exact absurd carries plain
    | compute carries => exact absurd carries plain
    | message carries => exact absurd carries plain

end

section
open Start
variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Each pacing timer of a Swift sender is a step of the Swift specification**, in every run of an image that the validator accepts. The
    premises say that the packet `token` of the image is the timer of the event, and that the sender of its flow is a Swift sender of this host. -/
theorem swift_ticks (p : SwiftApproved im) (checks : Checked im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∈ frames) (kind : a.kind = .PacingTimer) {token : image.PacketDescriptor}
    (carried : token ∈ imported im) (payload : token.id = a.payload) (plain : ¬Deferred (kindOf token.kind))
    {s₀ : image.HostState} (first : im.host_states.val[slot]? = some s₀) {i : Nat} {g₀ : image.FlowGeneratorState} (at₀ : s₀.generators.val[i]? = some g₀)
    (flow : g₀.flow = token.flow) {q₀ : image.SwiftGenerator} (swift : g₀.kind = .Swift q₀) :
    ∃ seq, SwiftTick im a seq input res := by
  obtain ⟨member, h, a', mark', seq, rows, req, parent, branch, called, _⟩ := run.loop.called _ mem
  obtain ⟨x', s, sync, pending, eq⟩ := run.shown _ mem
  have all := healthy (r := (Start.first false false c d sides im x log).setting) p.bound checks.vetted rfl rfl rfl start run _ mem
  obtain rfl := wire_same parent
  simp only at eq all branch
  have now := occurs sync member
  rw [← eq] at now
  have named : (Start.first false false c d sides im x log).setting.image.packetIdentity a.payload.val = ⟨a.payload.val, token.flow.val, token.size_bytes.val, kindOf token.kind⟩ := by
    have := (runImage_listed (sides := sides) (values := valuesAt false (Edges.Fits im) im x log) (im := im) (x₀ := x)).packet (start.names carried)
    rw [← payload]; exact this
  have which : h = .HostPacingTimer := by cases h <;> simp_all [handler, EventProof.kind]
  subst which
  exact ⟨seq, swift_ticked p.single p.sided now all first at₀ (congrArg (·.val) flow) swift (by rw [named]) (by rw [named]; exact plain) called⟩

end

end DispatchProof.OnSpec
