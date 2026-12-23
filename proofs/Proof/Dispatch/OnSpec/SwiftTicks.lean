import Proof.Dispatch.OnSpec.SwiftRun

/-! # The pacing timer of a Swift sender in a run

`swift_run_on_spec` says that each step of a run is a step of the specifications. At a pacing timer of a Swift sender only the row `SwiftTick`
holds: `swift_ticks` reads it from that theorem. [StagesSwiftRun.lean](../../Accept/StagesSwiftRun.lean) uses it for a concrete run. -/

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
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64}
  {res : TransitionResult Rows .host}

/-- **The rows of a host, by the kind of the event.** -/
theorem SwiftOnSpec.rows (row : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
    Foreign r a input ∧ OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨
      a.kind = .RemoteArrival ∧ ((∃ said, SwiftReply said r.net r.values.content a mark seq input res) ∨
        SwiftSegment r.net r.values.content a mark seq input res ∨ Reopened r.net r.values.content a mark seq input res) ∨
      a.kind = .PacingTimer ∧ (SwiftTick r.net (tokenFlow r.image a) a mark seq input res ∨ SwiftDrained r.net (tokenFlow r.image a) a mark seq input res) ∨
      a.kind = .RetransmissionTimeout ∧ (SwiftExpires r.net (tokenFlow r.image a) a seq input res ∨ SwiftStale (tokenFlow r.image a) a seq input res ∨
        ¬Paired r.image r.values.loaded a) ∨
      a.kind = .TxReady ∧ (SwiftSends r a seq input res ∨ SwiftPays r a seq input res) := by
  generalize is : wire a mark = e at row
  cases row <;> (obtain rfl := wire_same is; obtain rfl := congrArg Event.ecnMarked is)
  case common free row => exact .inl ⟨free, row⟩
  case ack on row => exact .inr (.inl ⟨on, .inl ⟨_, row⟩⟩)
  case nack on row => exact .inr (.inl ⟨on, .inl ⟨_, row⟩⟩)
  case resourceNack on row => exact .inr (.inl ⟨on, .inl ⟨_, row⟩⟩)
  case segment on row => exact .inr (.inl ⟨on, .inr (.inl row)⟩)
  case reopened on row => exact .inr (.inl ⟨on, .inr (.inr row)⟩)
  case tick on row => exact .inr (.inr (.inl ⟨on, .inl row⟩))
  case drained on row => exact .inr (.inr (.inl ⟨on, .inr row⟩))
  case expires on row => exact .inr (.inr (.inr (.inl ⟨on, .inl row⟩)))
  case stale on row => exact .inr (.inr (.inr (.inl ⟨on, .inr (.inl row)⟩)))
  case unpaired on none' _ _ => exact .inr (.inr (.inr (.inl ⟨on, .inr (.inr none')⟩)))
  case sends on row => exact .inr (.inr (.inr (.inr ⟨on, .inl row⟩)))
  case pays on row => exact .inr (.inr (.inr (.inr ⟨on, .inr row⟩)))

/-- **The only row of a pacing timer of a Swift sender is its tick.** The host has no Swift receiver of the same flow. -/
theorem SwiftOnSpec.ticked (sided : OneSided r.net) (now : OccursAt r.net slot input.privateState.rest) (kind : a.kind = .PacingTimer)
    (ticks : HostArm.Ticks r.image a) (swift : SwiftSender input.privateState.rest (tokenFlow r.image a))
    (row : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) : SwiftTick r.net (tokenFlow r.image a) a mark seq input res := by
  rcases row.rows with ⟨free, _⟩ | ⟨on, _⟩ | ⟨_, row | row⟩ | ⟨on, _⟩ | ⟨on, _⟩
  · cases free with
    | paces _ sender _ => exact absurd swift (sender ticks)
    | ready on | sent on | enters on | arrives on | expires on => cases kind.symm.trans on
  · cases kind.symm.trans on
  · exact row
  · obtain ⟨rs, position, r₁, _, _, _, has, there, own, _⟩ := row
    obtain ⟨g, mem, flow, _⟩ := swift
    obtain ⟨x, s, still, host, state, _⟩ := now
    rw [state] at has mem
    have has : s.swift_receivers = some rs := has
    refine absurd (UScalar.eq_of_val_eq (flow.trans own.symm)) (sided.here still host (r := r₁) ?_ mem)
    simp only [receiversOf, has, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? there
  · cases kind.symm.trans on
  · cases kind.symm.trans on

end

section
open Start
variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Each pacing timer of a Swift sender is a step of the Swift specification**, in every run of an image that the validator accepts. The
    premises say that the packet `token` of the image is the timer of the event, and that the sender of its flow is a Swift sender of this host. -/
theorem swift_ticks [Ord M] (p : SwiftApproved im) (checks : Checked im) (free : HpccFree im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∈ frames) (kind : a.kind = .PacingTimer) {token : image.PacketDescriptor}
    (carried : token ∈ imported im) (payload : token.id = a.payload) (ticks : kindOf token.kind = .rocePacingTimer)
    {s₀ : image.HostState} (first : im.host_states.val[slot]? = some s₀) {i : Nat} {g₀ : image.FlowGeneratorState} (at₀ : s₀.generators.val[i]? = some g₀)
    (flow : g₀.flow = token.flow) {q₀ : image.SwiftGenerator} (swift : g₀.kind = .Swift q₀) :
    ∃ seq : U64, seq.val = input.privateState.cursor ∧ SwiftTick im token.flow.val a mark seq input res := by
  obtain ⟨member, _⟩ := run.loop.called _ mem
  obtain ⟨x', s, sync, _, eq⟩ := run.shown _ mem
  simp only at eq
  have now := occurs sync member
  rw [← eq] at now
  have named : (Start.first false false c d sides im x log).setting.image.packetIdentity a.payload.val = ⟨a.payload.val, token.flow.val, token.size_bytes.val, kindOf token.kind⟩ := by
    have := (runImage_listed (sides := sides) (values := valuesAt false (Edges.Fits im) im x log) (im := im) (x₀ := x)).packet (start.names carried)
    rw [← payload]; exact this
  /- The sender of the image is a Swift sender in each state. -/
  obtain ⟨g₁, at₁, fixed⟩ : ∃ g₁, input.privateState.rest.state.generators.val[i]? = some g₁ ∧ fixedOf g₁ = fixedOf g₀ := by
    have same := congrArg (·[i]?) (now.fixed first)
    simp only [List.getElem?_map, at₀, Option.map_some] at same
    exact Option.map_eq_some_iff.mp same
  have kind₁ : ∃ q, g₁.kind = .Swift q := by
    have := congrArg Prod.snd fixed
    simp only [fixedOf, swift] at this
    revert this
    cases g₁.kind <;> simp
  obtain ⟨seq, number, row⟩ := swift_run_on_spec p checks free start o init run _ mem
  have own : tokenFlow (Start.first false false c d sides im x log).setting.image a = token.flow.val := congrArg (·.flow) named
  have queue : HostArm.Ticks (Start.first false false c d sides im x log).setting.image a := by unfold HostArm.Ticks; rw [named]; exact ticks
  refine ⟨seq, number, own ▸ row.ticked p.sided now kind queue ⟨g₁, List.mem_of_getElem? at₁, ?_, kind₁⟩⟩
  exact (congrArg (·.val) ((congrArg Prod.fst fixed : g₁.flow = g₀.flow).trans flow)).trans own.symm

end

end DispatchProof.OnSpec
