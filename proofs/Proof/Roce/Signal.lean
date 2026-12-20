import Proof.Roce.Echo

/-! The reaction point freezes exactly once, on the transition to
completion. A late CE echo is effective only on an incomplete pair.
All three paths retain the prefix taken before acknowledging bytes. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

def controlAt (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (now : U64) :=
  RoceSpec.control (senderConfig r) (senderState g r) (cfg r.controller.config)
    (state r.controller) now.val h.acknowledgment.val h.ce_echo

theorem disabled (r : RoceGenerator) :
    (senderConfig r).congestionControl = .none ↔ enabled r = false := by
  cases hr : r.congestion_control <;> simp [senderConfig, enabled, hr]

theorem feed_iff (r : RoceGenerator) (h : RoceAckHeader) :
    feed r h = true ↔ h.ce_echo = true ∧ frozen r = false ∧
      h.acknowledgment.val < r.pacer.total_bytes.val ∧ enabled r = true := by
  simp [feed, frozen, frontier, max_lt_iff, and_assoc]

theorem freeze_iff (r : RoceGenerator) (h : RoceAckHeader) :
    freeze r h = true ↔ frozen r = false ∧ r.pacer.total_bytes.val ≤ h.acknowledgment.val ∧
      enabled r = true := by
  simp [freeze, frozen, frontier]
  grind

theorem exclusive {r : RoceGenerator} {h : RoceAckHeader} (finish : freeze r h = true) :
    feed r h = false := by
  obtain ⟨_, bound, _⟩ := (freeze_iff r h).mp finish
  rw [Bool.eq_false_iff, ne_eq, feed_iff]
  exact fun t => (Nat.not_lt_of_ge bound) t.2.2.1

theorem control_split {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (g : FlowGeneratorState) (h : RoceAckHeader) (ready : Ready r) (prior : Prior r now a c) :
    controlAt g r h now =
      if freeze r h then applyEdge true (cfg r.controller.config) (state r.controller) now.val
      else if feed r h then applyEdge false (cfg r.controller.config) (state r.controller) now.val
      else (state c, counts a) := by
  simp only [controlAt, RoceSpec.control, disabled, feed_iff, freeze_iff, applyEdge, ite_true,
    Bool.false_eq_true, ite_false, show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderState g r).sndUna = r.snd_una.val from rfl]
  by_cases off : enabled r = false ∨ r.pacer.total_bytes.val ≤ r.snd_una.val
  · have stop : frozen r = true ∨ r.controller.armed = false :=
      off.elim (fun h => .inr (ready.fixed h)) (fun h => .inl (decide_eq_true h))
    obtain ⟨hc, ha⟩ := prior.off stop
    rw [hc, ha, ite_eq_left off]
    have inactive : ¬(frozen r = false ∧ enabled r = true) := by
      simp [frozen]; grind
    split_ifs <;> first | rfl | grind
  · have live : frozen r = false := by simp [frozen]; omega
    have active : enabled r = true := Bool.eq_true_of_not_eq_false (not_or.mp off).1
    rw [ite_eq_right off, prior.view live]
    simp only [live, active, true_and, and_true]
    split <;> rename_i bound
    · rfl
    · simp [Nat.lt_of_not_ge bound]

/-- The two controller operations used by the transport. -/
structure ControllerSteps : Prop where
  settle : ∀ (c : DcqcnController) (now : U64),
    validConfig (cfg c.config) = true → c.alpha_q63.val ≤ alphaOne →
    Refines c (c.settle now) (LeanGuard.Days.Dcqcn.settle (cfg c.config) (state c) now.val)
  feedback : ∀ (c : DcqcnController) (now : U64),
    validConfig (cfg c.config) = true → c.alpha_q63.val ≤ alphaOne →
    Refines c (c.on_feedback now) (onFeedback (cfg c.config) (state c) now.val)

def edgeCall (finish : Bool) (c : DcqcnController) (now : U64) :=
  if finish then c.settle now else c.on_feedback now

theorem call_edge (steps : ControllerSteps) {r : RoceGenerator} {now : U64}
    {a : DcqcnAdvance} {c : DcqcnController} (ready : Ready r) (prior : Prior r now a c)
    (live : frozen r = false) (finish : Bool) :
    ∃ b d k, edgeCall finish c now = ok (b, d) ∧ d.config = c.config ∧
      d.alpha_q63.val ≤ alphaOne ∧ Combined a b k ∧
      state d = (applyEdge finish (cfg c.config) (state c) now.val).1 ∧
      (state d, counts k) =
        applyEdge finish (cfg r.controller.config) (state r.controller) now.val := by
  have hv : validConfig (cfg c.config) = true := by rw [prior.config]; exact ready.valid
  have run : Refines c (edgeCall finish c now) (applyEdge finish (cfg c.config) (state c) now.val) := by
    cases finish
    · exact steps.feedback c now hv prior.alpha
    · exact steps.settle c now hv prior.alpha
  obtain ⟨b, d, run, fixed, alpha, view⟩ := run
  have h := prefix_edge prior live finish
  rw [← view] at h
  obtain ⟨k, hk⟩ := combine_counts h.1
  exact ⟨b, d, k, run, fixed, alpha, hk, congrArg Prod.fst view, by rw [hk.2.2.2]; exact h.2⟩

end RoceProof
