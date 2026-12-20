import Proof.Roce.Signal

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

def Action (r : RoceGenerator) (h : RoceAckHeader) (now : U64)
    (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop :=
  if freeze r h then ∃ b, c.settle now = ok (b, d) ∧ Combined a b k
  else if feed r h then ∃ b, c.on_feedback now = ok (b, d) ∧ Combined a b k
  else d = c ∧ k = a

structure Acted (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (now : U64)
    (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop where
  prior : Prior r now a c
  action : Action r h now a c d k
  fixed : d.config = c.config
  alpha : d.alpha_q63.val ≤ alphaOne
  update : frontier r h < r.pacer.total_bytes.val → EchoUpdate (controlled r c) d (feed r h)
  view : (state d, counts k) = controlAt g r h now

theorem action_refines (steps : ControllerSteps) (g : FlowGeneratorState)
    (r : RoceGenerator) (h : RoceAckHeader) (now : U64) (ready : Ready r) :
    ∃ a c d k, Acted g r h now a c d k := by
  obtain ⟨a, c, prior⟩ := prior_refines r now ready
  have spec := control_split g h ready prior
  unfold controlAt at spec
  by_cases done : freeze r h = true
  · obtain ⟨live, bound, _⟩ := (freeze_iff r h).mp done
    obtain ⟨b, d, k, run, fix, alpha, plus, _, view⟩ := call_edge steps ready prior live true
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_, ?_⟩
    · rw [Action, ite_eq_left done]
      exact ⟨b, run, plus⟩
    · unfold frontier
      omega
    · rw [controlAt, spec, ite_eq_left done]
      exact view
  rw [ite_eq_right done] at spec
  by_cases fed : feed r h = true
  · have live := ((feed_iff r h).mp fed).2.1
    obtain ⟨b, d, k, run, fix, alpha, plus, one, view⟩ := call_edge steps ready prior live false
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_left fed]
      exact ⟨b, run, plus⟩
    · rw [fed]
      exact fun _ => echo_update ready prior live fix one
    · rw [controlAt, spec, ite_eq_left fed]
      exact view
  · refine ⟨a, c, c, a, prior, ?_, rfl, prior.alpha, ?_, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_right fed]
      exact ⟨rfl, rfl⟩
    · exact fun _ => ⟨rfl, rfl, fun _ => rfl, le_rfl⟩
    · rw [controlAt, spec, ite_eq_right fed]

end RoceProof
