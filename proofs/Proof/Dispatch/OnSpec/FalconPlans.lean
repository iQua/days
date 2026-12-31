import Proof.Dispatch.OnSpec.PairReplies
import Proof.Dispatch.SwiftBodies

/-! # What a Falcon step changes in the host tables -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

theorem falcon_changed {g g' : image.FlowGeneratorState} {h : image.FalconHandle}
    (kind : g.kind = .Falcon h) (same : fixedOf g' = fixedOf g) : ∃ h', g'.kind = .Falcon h' := by
  cases is : g'.kind <;> simp [fixedOf, is, kind] at same ⊢

theorem falcon_heard_fields {nodes spray bits was ends packet hops sel link place g out}
    {a : Raw} {net : image.SimulationImage}
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (heard : falconHears nodes spray bits was ends net packet hops sel link place g a out) :
    out.generator.flow = g.flow ∧ (∃ h, out.generator.kind = .Falcon h) ∧
      out.selective = sel ∧ out.link = link := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, count, _, settle, _, rfl⟩ := heard
  obtain ⟨n, rfl, _⟩ := RoceProof.note_spec count
  obtain ⟨h, done⟩ := settled_of time settle
  exact ⟨done.flow, ⟨h, done.kind⟩, rfl, rfl⟩

theorem reseat_gates {node port lane pos waits g after}
    (run : scalar.host.reseat node port lane pos waits g = ok (.Ok (), after)) :
    after.map (·.paused_by_controller) = port.map (·.paused_by_controller) := by
  rcases reseat_rest run with rfl | ⟨_, _, rfl, rfl⟩ <;> rfl

theorem issued_grows {node nodes flow busy pending next sourced label reply next' sourced' wake ack}
    (run : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack) :
    next.val ≤ next'.val := by
  cases ack with
  | none => rw [(run.fields.1 rfl).1]
  | some q => rw [(run.fields.2 q rfl).1.grows]; exact Nat.le_succ _

end DispatchProof.OnSpec
