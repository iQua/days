import Proof.Dispatch.OnSpec.DepthRaw
import Proof.Dispatch.OnSpec.DepthReceive
import Proof.Dispatch.OnSpec.DepthServe
import Proof.Dispatch.OnSpec.SwitchStep

/-! # Occupancy at every comparison of the run -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {B : model.TransitionHandler → Body Rows}
    {c : Containers H M A} {d : Driver A Rust Y} {mode : scalar.ObservationMode}
    {q last : Queue H M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit H M Rust)} {frames : List (Frame Rows)}

/-- The host protocol may vary without changing any of the switch calls. -/
def SwitchBodies (r : Setting H M A Y) (B : model.TransitionHandler → Body Rows) : Prop :=
  ∀ {h id slot a mark seq rows req} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch},
    B h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res

def OnSwitch (P : RoleState Rows .switch → Prop) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, _ => True
  | ⟨_, .switch, _⟩, input => P input

theorem paired_after {body : Body Rows}
    (run : Execution c d r.image body r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSwitch PortPairs f.node f.result.nextState := by
  have mapped {s : MachineState Rows} {w : Rust} (sync : Synced r.image r.shape w s)
      (n : NodeDescriptor) (mem : n ∈ r.image.nodes) : OnSwitch PortPairs n (s.localState n) := by
    obtain ⟨_, role, _⟩ := n
    cases role
    · trivial
    · exact paired sync mem
  refine (run.loop.outputs (OnSwitch PortPairs) (mapped run.synced) ?_).1
  intro f mem
  obtain ⟨_, _, sync, _, eq⟩ := run.shown f mem
  rw [eq]
  exact mapped sync _ (run.loop.called f mem).1

theorem balances (config : PortConfig r) (sub : SwitchBodies r B) (start : Start.Starts r.net mode x)
    (tallied : Start.Tallied r.net) (kinds : Start.Raised r.net)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSwitch BalancedPorts f.node f.input := by
  refine (run.loop.always (OnSwitch BalancedPorts) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ member
    cases role
    · trivial
    · exact (balance_iff run.began member).mpr fun _ found _ _ _ at' =>
        AdaptiveArm.balanced_start start tallied kinds found at'
  intro f mem counts
  have output := paired_after run f mem
  have length := layouts run f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨z, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  cases role
  · trivial
  simp only [OnSwitch, Layout] at member parent called pending eq counts output length ⊢
  subst e st
  have input := paired sync member
  cases layout : (s.localState ⟨id, .switch, slot⟩).privateState.layout with
  | none =>
    have first := layout_of sync _ member
    have last := length.2.2.mpr (first.2.2.mp layout)
    intro ps some'
    cases last.symm.trans some'
  | some ps =>
    have ports := local_ports config sync member pending layout
    rcases at_switch rfl (sub called) with serve | finish | arrive
    · obtain ⟨_, wake, others⟩ := ready_at ports output.1 serve
      exact counts.ready input output layout others wake
    · obtain ⟨_, done, others⟩ := completes_at ports finish
      exact counts.completed input output layout others done
    · obtain ⟨_, joined, others⟩ := receives ports output.1 arrive
      exact counts.received input output layout others joined

end DispatchProof.OnSpec
