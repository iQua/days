import Proof.Dispatch.OnSpec.SwiftRun
import Proof.Dispatch.OnSpec.WrongSteps

/-! # The pacing timer of a Swift sender in a run

`swift_run_on_spec` says that each step of a run is a step of the specifications. At a pacing timer of a Swift sender only the row `PairTick`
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
theorem SwiftOnSpec.rows (row : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩)
    (other : ¬FalconOnly r input.privateState.rest a) :
    Foreign r a ∧ OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨
      a.kind = .TxReady ∧ (SwiftTurns r a seq input res ∨ SwiftSends r a seq input res ∨ Rests r a mark seq input res) ∨
      a.kind = .RemoteArrival ∧ (SwiftSegment r.net r.values.content a mark seq input res ∨
        PairReply r.net r.values.content r.values.carried a mark seq input res) ∨
      a.kind = .PacingTimer ∧ ¬Paired r.image r.values.loaded a ∧ SwiftDrained r.net (tokenFlow r.image a) a mark seq input res ∨
      a.kind = .RetransmissionTimeout ∧ ¬Paired r.image r.values.loaded a := by
  generalize is : wire a mark = e at row
  cases row <;> (obtain ⟨rfl, rfl⟩ := wire_same is)
  case falcon event _ => exact (other event).elim
  case common free row => exact .inl ⟨free, row⟩
  case turns on row => exact .inr (.inl ⟨on, .inl row⟩)
  case sends on row => exact .inr (.inl ⟨on, .inr (.inl row)⟩)
  case rests on row => exact .inr (.inl ⟨on, .inr (.inr row)⟩)
  case segment on row => exact .inr (.inr (.inl ⟨on, .inl row⟩))
  case reply on row => exact .inr (.inr (.inl ⟨on, .inr row⟩))
  case drained on unpaired row => exact .inr (.inr (.inr (.inl ⟨on, unpaired, row⟩)))
  case tcpTimeout on unpaired row => exact .inr (.inr (.inr (.inr ⟨on, unpaired⟩)))
  case unwaited on unpaired _ _ => exact .inr (.inr (.inr (.inr ⟨on, unpaired⟩)))

/-- **The only row of a pacing timer of a Swift sender is its tick.** The host has no Swift receiver of the same flow. -/
theorem SwiftOnSpec.ticked (one : OneSender r.net) (sided : OneSided r.net) (now : OccursAt r.net slot input.privateState.rest) (kind : a.kind = .PacingTimer)
    (ticks : HostArm.Ticks r.image a) (swift : SwiftSender input.privateState.rest (tokenFlow r.image a))
    (row : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) : PairTick r.image r.net a seq input res := by
  rcases row.rows (by simp [FalconOnly, kind, swift]) with ⟨_, row⟩ | ⟨on, _⟩ | ⟨on, _⟩ | ⟨_, _, row⟩ | ⟨on, _⟩
  · rcases pacing_rows kind row with row | other | ⟨_, flow, plan, req, own, ⟨i, position, _, _, _, _, T, _⟩, _⟩
    · exact row
    · exact absurd ticks other.1
    · obtain ⟨g, s, at', tcp⟩ := BbrCall.ran_sender T.steps
      obtain ⟨g', mem, flow', _, is⟩ := swift
      obtain ⟨place, inside⟩ := List.mem_iff_getElem?.mp mem
      have same' := now.single one at' inside (UScalar.eq_of_val_eq
        ((congrArg UScalar.val (now.occurs.named T.index T.finds at')).trans (own.trans flow'.symm)))
      rw [same', inside] at at'
      obtain rfl := Option.some.inj at'
      cases is.symm.trans tcp
  · cases kind.symm.trans on
  · cases kind.symm.trans on
  · obtain ⟨rs, position, r₁, _, _, _, has, there, own, _⟩ := row
    obtain ⟨g, mem, flow, _⟩ := swift
    obtain ⟨x, s, still, host, state, _⟩ := now
    rw [state] at has mem
    refine absurd (UScalar.eq_of_val_eq (flow.trans own.symm)) (sided.here still host (r := r₁) ?_ mem)
    rw [← receivers_erased]
    simp only [receiversOf, has, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? there
  · cases kind.symm.trans on

end

section
open Start
variable {SPRAY TRIM : Bool} {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Each pacing timer of a Swift sender is a tick of the Swift specification**, in every run of an image that the validator accepts. The
    premises say that the packet `token` of the image is the timer of the event, and that the sender of its flow is a Swift sender of this host. -/
theorem swift_ticks [Ord M] (p : SwiftApproved SPRAY im) (checks : Checked im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first false SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∈ frames) (kind : a.kind = .PacingTimer) {token : image.PacketDescriptor}
    (carried : token ∈ imported im) (payload : token.id = a.payload) (ticks : kindOf token.kind = .rocePacingTimer)
    {s₀ : image.HostState} (first : im.host_states.val[slot]? = some s₀) {i : Nat} {g₀ : image.FlowGeneratorState} (at₀ : s₀.generators.val[i]? = some g₀)
    (flow : g₀.flow = token.flow) {q₀ : image.SwiftGenerator} (swift : g₀.kind = .Swift q₀) :
    SwiftSender input.privateState.rest token.flow.val ∧
      ∃ seq : U64, seq.val = input.privateState.cursor ∧ PairTick (Start.first false SPRAY TRIM c d sides im x log).setting.image im a seq input res := by
  obtain ⟨member, _⟩ := run.loop.called _ mem
  obtain ⟨x', s, sync, _, eq⟩ := run.shown _ mem
  simp only at eq
  have now := occurs sync member
  rw [← eq] at now
  have named : (Start.first false SPRAY TRIM c d sides im x log).setting.image.packetIdentity a.payload.val = ⟨a.payload.val, token.flow.val, token.size_bytes.val, kindOf token.kind⟩ := by
    have := (runImage_listed (sides := sides) (values := valuesAt SPRAY (Edges.Fits im) im x log) (im := im) (x₀ := x)).packet (start.names carried)
    have whole : (factsOf token).kind ≠ .roceTrimmed := by change kindOf token.kind ≠ _; rw [ticks]; decide
    rw [SwitchArm.Facts.intact whole] at this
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
  obtain ⟨seq, number, row⟩ := swift_run_on_spec p checks start o init run _ mem
  have own : tokenFlow (Start.first false SPRAY TRIM c d sides im x log).setting.image a = token.flow.val := congrArg (·.flow) named
  have queue : HostArm.Ticks (Start.first false SPRAY TRIM c d sides im x log).setting.image a := by unfold HostArm.Ticks; rw [named]; exact ticks
  have sender : SwiftSender input.privateState.rest token.flow.val :=
    ⟨g₁, List.mem_of_getElem? at₁, congrArg (·.val) ((congrArg Prod.fst fixed : g₁.flow = g₀.flow).trans flow), kind₁⟩
  exact ⟨sender, seq, number, row.ticked p.single p.sided now kind queue (own.symm ▸ sender)⟩

end

end DispatchProof.OnSpec
