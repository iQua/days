import Proof.Roce.HostTick

/-! Imported credit, cursors and timestamps can be close to their
word limits. Exactly the attempted send and the reschedule need space.
A blocked tick cannot reach either operation. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

variable {P : Type} (lookup : ClassRead P) (ctx : P) (g : FlowGeneratorState)
  (r : RoceGenerator) (next sourced : U64) (node : NodeId) (count : U64)
  (parent : Event) (flow : FlowId) (stop : U64)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame.from bind_tc_ok

set_option maxHeartbeats 800000 in
theorem pace_refused (ord : Sequence g r) (maximum : variableOk r) (free : ¬held g r)
    (bad : ¬tickFits g r next sourced node count parent.key.time_ns) :
    ∃ err j a k v, qp.pace lookup g r next sourced node count parent flow stop ctx =
      ok (.Err err, j, a, k, v) ∧ (err = .CounterOverflow node ∨ err = .PayloadSequenceOverflow node ∨
        err = .GeneratorTimeOverflow flow) := by
  have hp : r.next_psn.val < r.pacer.total_bytes.val := by
    by_contra done
    apply bad
    refine ⟨fun h => (done h).elim, ?_⟩
    have limit : ¬(senderState g r).nextPsn < (senderConfig r).totalBytes := done
    rw [pay, ite_eq_right limit]
    exact fun h => (limit h).elim
  have window : window_bound r = ok false := by
    rw [at_window g r hp maximum, Bool.eq_false_iff.mpr (fun closed => free ⟨hp, closed⟩)]
  by_cases fit : sendFits g r next sourced node count parent.key.time_ns
  · obtain ⟨e, timer, j, a, k, v, run, sent⟩ :=
      send_refines g r next sourced node count parent.key.time_ns flow ord hp fit
    have late := not_and.mp bad (fun _ => fit)
    rw [← sent.view] at late
    obtain ⟨more, overflow⟩ := not_imp.mp late
    have todo : a.next_psn.val < a.pacer.total_bytes.val := by
      change (senderState j a).nextPsn < (senderConfig a).totalBytes
      rw [sent.config]; exact more
    have time : maxU64 < parent.key.time_ns.val + a.pacer.pacing_interval_ns.val := by
      change maxU64 < parent.key.time_ns.val + (senderConfig a).pacingIntervalNs
      rw [sent.config]; exact Nat.lt_of_not_ge overflow
    have err := reschedule_overflow j a flow e parent.key.time_ns stop todo time
    refine ⟨.GeneratorTimeOverflow flow, j, a, k, v, ?_, .inr (.inr rfl)⟩
    simp [qp.pace, hp, window, run, err]
  · obtain ⟨err, j, a, k, v, run, reason⟩ :=
      send_refused g r next sourced node count parent.key.time_ns flow ord hp fit
    exact ⟨err, j, a, k, v, by simp [qp.pace, hp, window, run], reason⟩

end RoceProof
