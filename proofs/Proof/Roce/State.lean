import Proof.Roce.Controller
import Proof.Roce.Packets
import Proof.Roce.Stands
import Proof.Source.Admit

/-!
# The positions of a sender in the first state of a run

`validate::qp::state` refuses an image unless the positions of each sender are in order (`Prefix`), the generator has its
outstanding bytes, and it is finished exactly if every byte is acknowledged.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran same statusOf)

/-- The first packets go from byte 0 to `bytes_emitted`, and there are `packets_emitted` of them. -/
def prefixOk (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  g.bytes_emitted.val = RoceSpec.prefixBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val g.packets_emitted.val

/-- The new packets that are left to send. A packet that is sent again does not count. -/
theorem remaining_refines (g : FlowGeneratorState) (r : RoceGenerator) (n : U64)
    (hm : 0 < r.pacer.mtu_bytes.val) :
    qp.remaining g r = ok (.Ok n) ↔ prefixOk g r ∧ n.val =
      RoceSpec.packets (r.pacer.total_bytes.val - g.bytes_emitted.val) r.pacer.mtu_bytes.val := by
  obtain ⟨p, hp, vp⟩ := widen_product g.packets_emitted r.pacer.mtu_bytes
  simp only [qp.remaining, lift, bind_ok, hp, rejectL, gt_iff_lt, UScalar.lt_equiv,
    not_lt, prefixOk, RoceSpec.prefixBytes]
  by_cases le : g.bytes_emitted.val ≤ r.pacer.total_bytes.val
  · obtain ⟨rest, hs, vs, _⟩ := Protocols.success (U64.sub_spec le)
    obtain ⟨count, hc, vc⟩ := Protocols.success (core.num.U64.div_ceil.spec rest r.pacer.mtu_bytes
      (Nat.ne_of_gt hm))
    simp [le, hs, hc, UScalar.eq_equiv, core.cmp.impls.OrdU128.min_val, vp, vc, vs,
      RoceSpec.packets, Nat.ceilDiv_eq_add_pred_div]
    grind
  · have bad : g.bytes_emitted.val ≠ min (g.packets_emitted.val * r.pacer.mtu_bytes.val)
        r.pacer.total_bytes.val := by omega
    simp [le, bad]

/-- What `validate::qp::pacing` asks of every sender. -/
structure Paced (r : RoceGenerator) : Prop where
  /-- The interval of the pacer is the time of a full frame at the maximum rate, as the compiler writes it. -/
  interval : r.pacer.pacing_interval_ns.val =
    Turn.frameNs r.pacer.mtu_bytes.val r.controller.config.maximum_rate_bps.val
  maximum : 0 < r.controller.config.maximum_rate_bps.val
  total : 0 < r.pacer.total_bytes.val
  mtu : 0 < r.pacer.mtu_bytes.val
  narrow : r.pacer.mtu_bytes.val < 2 ^ 32

theorem pacing_spec {r : RoceGenerator} (run : qp.pacing r = ok (.Ok ())) : Paced r := by
  unfold qp.pacing at run
  simp only [rejectL, lift, bind_ok, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv, not_lt] at run
  obtain ⟨mtu, total, narrow, run⟩ := run
  obtain ⟨o, time, run⟩ := ran run
  cases o with
  | none => simp at run
  | some period =>
    simp only [rejectR] at run
    obtain ⟨value, top, small⟩ := CardProof.frame_ns_spec time
    refine ⟨?_, top, Nat.pos_of_ne_zero total, small, ?_⟩
    · rw [← run.1]; exact value
    · change r.pacer.mtu_bytes.val ≤ 4294967295 at narrow
      omega

/-- **What `validate::qp::state` gives for a sender.** -/
structure StateOk (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  paced : Paced r
  order : Prefix (senderConfig r) (senderState g r)
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  completion : g.next_emission.status = .Finished ↔ r.snd_una = r.pacer.total_bytes
  variableWindow : r.variable_window = true → r.window_bytes.val ≠ 0

theorem state_spec {g : FlowGeneratorState} {r : RoceGenerator} (run : qp.state g r = ok (.Ok ())) : StateOk g r := by
  unfold qp.state at run
  obtain ⟨_, pacing, run⟩ := ran run
  pass run as u
  have paced := pacing_spec pacing
  have small := paced.mtu
  obtain ⟨left, count, run⟩ := ran run
  pass run as n
  have prefix_ := ((remaining_refines g r n small).mp count).1
  have most : g.bytes_emitted.val ≤ r.pacer.total_bytes.val := prefix_.trans_le (min_le_right _ _)
  simp only [boundary_refines, bind_ok, rejectL, rejectR, Bool.and_eq_true, gt_iff_lt, UScalar.lt_equiv,
    not_lt] at run
  obtain ⟨a, b, ⟨b1, _⟩, ⟨b2, _⟩, ⟨b3, _⟩, run⟩ := run
  obtain ⟨out, sub, run⟩ := ran run
  obtain ⟨_, vo⟩ := CardProof.less sub
  simp only [rejectL, bne_iff_ne, ne_eq, not_not, CardProof.status_eq, bind_ok] at run
  obtain ⟨outstanding, unacked, finished, run⟩ := run
  refine ⟨paced, ⟨small, a, b, most, b1, b2, b3, prefix_⟩, ?_, ?_, ?_, ?_⟩
  · rw [outstanding, vo]
  · rw [unacked, outstanding]
  · have hf := Bool.eq_iff_iff.mp finished
    simpa only [decide_eq_true_eq, CardProof.statusOf_inj] using hf
  · intro follows
    simp only [follows, ite_true, rejectL, UScalar.eq_equiv] at run
    exact run.1

theorem StateOk.scaled {g : FlowGeneratorState} {r : RoceGenerator} (h : StateOk g r) : Scaled r := fun _ => h.paced.maximum

/-- The token of a pacing timer: a packet of the flow without bytes, which stays in the packet store. -/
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
