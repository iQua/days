import Proof.Roce.Guards

/-! Run the extracted handler through both decision points. The
controller record includes both phases, even for a stale echo. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

variable {g j u : FlowGeneratorState} {r a b : RoceGenerator} {p : PacketDescriptor}
  {h : RoceAckHeader} {nack : Bool} {stop : U64} {parent : Event}
  {c d : DcqcnController} {x y : DcqcnAdvance} {t k : Option U64}

set_option maxHeartbeats 1000000 in
theorem execute_feedback (node : NodeId) (full : Bool)
    (before : BeforeEcho g (controlled r c) p h nack parent.key.time_ns stop j a t)
    (after : retest j a t d (feed r h) parent.key.time_ns stop = ok (k, u, b))
    (endCtrl : b.controller = d) (act : Acted g r h parent.key.time_ns x c d y) :
    qp.feedback g r node parent p h nack stop full =
      ok (.Ok (changes g r h.acknowledgment nack parent.key.time_ns k,
        record node parent p full r h d y, r.snd_una), u, b) := by
  have una : a.snd_una.val = frontier r h := before.una
  have mode : enabled a = enabled r := before.mode
  have ha : a.controller = c := before.control
  have run : qp.acknowledge g {r with controller := c} p h.acknowledgment nack
      parent.key.time_ns stop =
      ok (.Ok (changes g r h.acknowledgment nack parent.key.time_ns t), j, a) := before.run
  have left := freeze_test r h j a una mode
  simp only [ge_iff_le, UScalar.le_equiv] at left
  have right := feed_test r h a una mode
  have next := feed_test r h {a with controller := d} una mode
  have guard (hf : feed r h = true) :=
    guard_recheck j a (changes g r h.acknowledgment nack parent.key.time_ns t)
      parent.key.time_ns stop d u b k before.unique (hf ▸ after)
  simp only at guard
  have prior := act.prior.run
  unfold PrefixCall PfcControl.HostRole.frozen at prior
  have action := act.action
  unfold Action at action
  rcases prior with ⟨mat, rfl⟩ | mat <;>
    simp only [qp.feedback, ge_iff_le, UScalar.le_equiv, mat, uncurry, bind_ok, default_eq, run,
      core.result.Result.Insts.CoreOpsTry.branch, left]
  all_goals
    split at action
    · rename_i finish
      obtain ⟨v, settled, ticks, firings, cuts, _⟩ := action
      have quiet := exclusive finish
      simp only [finish, ite_true, ha, settled, bind_ok, uncurry, ticks, firings, cuts, next,
        quiet, Bool.false_eq_true, ite_false]
      simp [retest, quiet, controlled] at after
      obtain ⟨rfl, rfl, rfl⟩ := after
      cases full <;> simp [record, finish, quiet, dcqcn_record, changes]
    · rename_i keep
      simp only [ite_eq_right keep, bind_ok, uncurry, right]
      split at action
      · rename_i feeding
        obtain ⟨v, fed, ticks, firings, cuts, _⟩ := action
        simp only [feeding, ite_true, ha, fed, bind_ok, uncurry, ticks, firings, cuts,
          guard feeding, endCtrl]
        cases full <;> simp [record, feeding, dcqcn_record, changes]
      · rename_i skip
        obtain ⟨rfl, rfl⟩ := action
        simp [retest, skip, ← ha, controlled] at after
        obtain ⟨rfl, rfl, rfl⟩ := after
        cases full <;> simp [record, keep, skip, applied_rate_change_refines,
          dcqcn_record, changes, ← ha]
        split <;> rfl

end RoceProof
