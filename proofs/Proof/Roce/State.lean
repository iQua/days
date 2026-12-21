import Proof.Roce.Controller
import Proof.Source.Admit

/-! What an accepted image actually establishes. In particular the emitted
prefix can be clipped at the total when reading a checkpoint. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState pacerFor status widen_product)

theorem ran {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (h : Aeneas.Std.bind m f = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

theorem status_eq (s t : GeneratorStatus) :
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s t =
      ok (decide (status s = status t)) := by
  cases s <;> cases t <;> rfl

def prefixOk (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  g.bytes_emitted.val = RoceSpec.prefixBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val
    g.packets_emitted.val

/-- First transmissions left. The replay cursor is irrelevant to this count. -/
theorem remaining_refines (g : FlowGeneratorState) (r : RoceGenerator) (n : U64)
    (hm : 0 < r.pacer.mtu_bytes.val) :
    qp.remaining g r = ok (.Ok n) ↔ prefixOk g r ∧ n.val =
      RoceSpec.packets (r.pacer.total_bytes.val - g.bytes_emitted.val) r.pacer.mtu_bytes.val := by
  obtain ⟨p, hp, vp⟩ := widen_product g.packets_emitted r.pacer.mtu_bytes
  simp only [qp.remaining, lift, bind_ok, hp, rejectL, gt_iff_lt, UScalar.lt_equiv,
    not_lt, prefixOk, RoceSpec.prefixBytes]
  by_cases le : g.bytes_emitted.val ≤ r.pacer.total_bytes.val
  · obtain ⟨rest, hs, vs, _⟩ := success (U64.sub_spec le)
    obtain ⟨count, hc, vc⟩ := success (core.num.U64.div_ceil.spec rest r.pacer.mtu_bytes
      (Nat.ne_of_gt hm))
    simp [le, hs, hc, UScalar.eq_equiv, core.cmp.impls.OrdU128.min_val, vp, vc, vs,
      RoceSpec.packets, Nat.ceilDiv_eq_add_pred_div]
    grind
  · have bad : g.bytes_emitted.val ≠ min (g.packets_emitted.val * r.pacer.mtu_bytes.val)
        r.pacer.total_bytes.val := by omega
    simp [le, bad]

structure StateOk (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  period : 0 < r.pacer.pacing_interval_ns.val
  mtu : 0 < r.pacer.mtu_bytes.val
  total : 0 < r.pacer.total_bytes.val
  narrow : r.pacer.mtu_bytes.val < 2 ^ 32
  emitted : prefixOk g r
  sequence : RoceSpec.sequence (senderConfig r) (senderState g r) = true
  outstanding : g.feedback.outstanding_bytes.val = RoceSpec.outstanding (senderState g r)
  unacknowledged : g.feedback.unacknowledged_bytes.val = RoceSpec.outstanding (senderState g r)
  completion : status g.next_emission.status = .finished ↔ r.snd_una.val = r.pacer.total_bytes.val
  variableWindow : r.variable_window = true → r.window_bytes.val ≠ 0
  floor : r.window_parked = true → RoceSpec.parked (senderConfig r) (senderState g r) = true

theorem StateOk.order {g : FlowGeneratorState} {r : RoceGenerator} (h : StateOk g r) :
    r.snd_una.val ≤ r.next_psn.val ∧ r.next_psn.val ≤ g.bytes_emitted.val ∧
      g.bytes_emitted.val ≤ r.pacer.total_bytes.val := by
  have hs := h.sequence
  simp only [RoceSpec.sequence, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

theorem state_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (h : qp.state g r = ok (.Ok ())) : StateOk g r := by
  simp only [qp.state, lift, bind_ok, rejectL, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv,
    show (0#u64).val = 0 by rfl, not_lt] at h
  obtain ⟨period, mtu, total, narrow, h⟩ := h
  obtain ⟨res, hr, h⟩ := ran h
  cases res with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok n =>
    have hp := ((remaining_refines g r n (Nat.pos_of_ne_zero mtu)).mp hr).1
    have le : g.bytes_emitted.val ≤ r.pacer.total_bytes.val :=
      hp.trans_le (min_le_right _ _)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, boundary_refines,
      rejectL, rejectR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b, ⟨b1, _⟩, ⟨b2, _⟩, ⟨b3, _⟩, h⟩ := h
    have ord : r.snd_una.val ≤ r.next_psn.val := by omega
    have high : r.next_psn.val ≤ g.bytes_emitted.val := by omega
    obtain ⟨out, ho, vo, _⟩ := success (U64.sub_spec (ord.trans high))
    simp only [ho, bind_ok, status_eq, not_blocked, rejectL] at h
    obtain ⟨outstanding, unacked, finished, h⟩ := h
    refine ⟨Nat.pos_of_ne_zero period, Nat.pos_of_ne_zero mtu, Nat.pos_of_ne_zero total, ?_, hp,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change r.pacer.mtu_bytes.val ≤ 4294967295 at narrow
      omega
    · simp only [RoceSpec.sequence, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      exact ⟨ord, high, le, b1, b2, b3⟩
    · simpa [RoceSpec.outstanding, senderState, vo] using outstanding
    · simpa [RoceSpec.outstanding, senderState, vo] using unacked
    · simp only [bne_iff_ne, not_not] at finished
      have hf := Bool.eq_iff_iff.mp finished
      simp only [decide_eq_true_eq] at hf
      exact hf
    · intro hv
      simp only [hv, ite_true, rejectL] at h
      exact h.1
    · intro hw
      cases hv : r.variable_window <;>
        simp only [hv, hw, ite_true, Bool.false_eq_true, ite_false, rejectL,
          ge_iff_le, UScalar.le_equiv, not_le] at h <;>
        simp [RoceSpec.parked, senderConfig, senderState, pacerFor] at h ⊢ <;> grind

def tokenOk (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor) : Bool :=
  RoceSpec.token p.flow.val g.flow.val p.size_bytes.val
    (match p.kind with | .RocePacingTimer => true | _ => false) p.ecn_marked
    g.next_emission.payload.val r.pacing_timer_payload.val

theorem token_refines (g : FlowGeneratorState) (r : RoceGenerator) (resident : Option PacketDescriptor) :
    qp.token g r resident = ok (.Ok ()) ↔ ∃ p, resident = some p ∧ tokenOk g r p = true := by
  cases resident with
  | none => simp [qp.token]
  | some p =>
    cases kind : p.kind <;>
      simp only [qp.token, kind, SourceProof.ne_flow, SourceProof.ne_payload, bind_ok,
        rejectL, rejectR] <;>
      simp [tokenOk, kind, RoceSpec.token, UScalar.eq_equiv, and_assoc]

end RoceProof
