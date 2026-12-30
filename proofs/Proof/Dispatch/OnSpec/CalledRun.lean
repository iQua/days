import Proof.Dispatch.OnSpec.Called
import Proof.Dispatch.OnSpec.StageWitness

/-! # No sender of a shipped run is left behind

`accepted_called` and `accepted_swift_called` say for a run from an image that the validator accepted what [Called.lean](Called.lean) says for
one state: at each step of a host, a pair that can send has its place at the card, or it has a tick, or its next turn is after the end of
the run. They have no other premise about the image. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Accept

variable {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage}
  {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows}
  {y : Y} {frames : List (Frame Rows)} {id slot i : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {g : image.FlowGeneratorState}

/-- **A pair that can send is called again**, at each step of a host in a run without Swift from an accepted image. -/
theorem accepted_called {HPCC SPRAY TRIM : Bool} {last'} (accepted : Accepted HPCC SPRAY false TRIM im last')
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames)
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (can : OnSpec.CanSend input.privateState.rest.state.roce_selective g) :
    OnSpec.Recalled im input.privateState.rest i g :=
  (OnSpec.occurs_in run mem rfl).called accepted.premises.1.flow_of accepted.premises.1.routed.classed at' can

/-- **No Swift sender is left behind**, at each step of a host in a run with Swift from an accepted image. -/
theorem accepted_swift_called {SPRAY TRIM : Bool} {last'} (accepted : Accepted false SPRAY true TRIM im last') (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (o : Start.Driven (Start.first false SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames)
    (at' : input.privateState.rest.state.generators.val[i]? = some g) {s : image.SwiftGenerator} (kind : g.kind = .Swift s)
    (awake : ¬OnSpec.Dormant input.privateState.rest.state.stages.val i)
    (left : s.snd_una.val < s.total_bytes.val) (idle : s.next_psn = s.snd_una) : OnSpec.Recalled im input.privateState.rest i g :=
  (OnSpec.occurs_in run mem rfl).swift_called (accepted_swift_stands accepted start init o run mem)
    accepted.premises.1.2.flow_of accepted.premises.1.2.routed.classed at' kind awake left idle

end DispatchProof.Accept
