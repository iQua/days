import Proof.Dispatch.OnSpec.AdaptiveIndex
import Proof.Dispatch.OnSpec.DepthRun

/-! # Applying the switch specifications to the execution frames -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {frames : List (Frame Rows)}
    {B : model.TransitionHandler → Body Rows} {q last : Queue H M} {mode : scalar.ObservationMode}
    {before after : MachineState Rows} {y : Y} {final : Rust}

/-- The queue layout, event, and result are those of the same frame. -/
def GroupedFrames (r : Setting H M A Y) (frames : List (Frame Rows)) : Prop :=
  ∀ {id slot a mark seq rows req h ps} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch},
    (⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames →
    input.privateState.layout = some ps →
    bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    input.privateState.rest.queues.length ≠ 1 ∧ Grouped r a mark seq input res

theorem grouped_frames (config : PortConfig r) (sub : SwitchBodies r B)
    (load : Start.Starts r.net mode r.x₀) (raised : Start.Raised r.net)
    (setup : Routing.adaptive r.net = true → Start.Tallied r.net ∧ ∃ plan, Adaptive.Network r plan)
    (run : Execution r.c r.d r.image (pinned (Dispatched B) origin) r.shape q before r.x₀ y last final r.log frames after) :
    GroupedFrames r frames := by
  intro id slot a mark seq rows req h ps input res mem layout call
  have member := (run.loop.called _ mem).1
  obtain ⟨z, s, sync, pending, state⟩ := run.shown _ mem
  have aligned : Aligned res.nextState := (paired_after run _ mem).1
  simp only at member state pending
  subst input
  have ports := local_ports config sync member pending layout
  refine ⟨ports.many, ports.adaptive, ⟨ps, layout, ?_⟩, ⟨id, slot, h, rows, req, at_switch rfl call⟩⟩
  rcases at_switch rfl call with wake | done | arrival
  · exact .inl (ready_at ports aligned wake)
  · exact .inr (.inl (completes_at ports done))
  have owns : id = a.target.val := by obtain ⟨_, _, _, _, _, arr⟩ := arrival; exact arr.owner
  obtain ⟨remote, received, kept⟩ := receives ports aligned arrival
  obtain ⟨tallied, plan, net⟩ := setup ports.adaptive
  have charges := balances config sub load tallied raised run _ mem
  exact .inr (.inr ⟨remote, Adaptive.routed net run charges mem member owns remote ports.many, received, kept⟩)

end DispatchProof.OnSpec
