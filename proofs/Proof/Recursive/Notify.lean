import Proof.Recursive.Funs
import Proof.Nvlink.Fold

/-! The progress record reports one duration, including a notification
which starts blocked and is only released beyond the observation window.
The two separate event horizons need not bound this sum on an import. -/

namespace StageBounds

open Aeneas Aeneas.Std Result Protocols RustRecursive

theorem notify_duration (lead lane : U64) :
    validate.notify_duration_fits lead lane =
      ok (decide (0 < lead.val ∧ lead.val + lane.val < 2^64)) := by
  simp only [validate.notify_duration_fits,bne_iff_ne,lift,bind_ok]
  by_cases zero : lead = 0#u64
  · subst lead; simp
  rw [ite_eq_left zero]
  have pos : 0 < lead.val := by scalar_tac
  have checked := U64.checked_add_bv_spec lead lane
  cases add : U64.checked_add lead lane with
  | none =>
    rw [add] at checked
    have tooLarge : ¬ lead.val + lane.val < 2^64 := by scalar_tac
    simp only [tooLarge,and_false,decide_false]; rfl
  | some n =>
    rw [add] at checked
    have small : lead.val + lane.val < 2^64 := by scalar_tac
    simp only [pos,small,and_true,decide_true]; rfl

theorem notify_exact {lead lane : U64} (h : validate.notify_duration_fits lead lane = ok true) :
    ∃ n, lead + lane = ok n ∧ n.val = lead.val + lane.val := by
  rw [notify_duration,Result.ok.injEq,decide_eq_true_eq] at h
  obtain ⟨n,eq,v⟩ := success (U64.add_spec (x := lead) (y := lane) (by scalar_tac))
  exact ⟨n,eq,v⟩

theorem compiled_notify {delay lane offset stop lead : U64} {root : Bool}
    {start : RustRail.scenario.compile.notify.Start} (hl : lane.val < delay.val)
    (run : RustRail.scenario.compile.notify.timer delay lane offset root stop = ok (some (lead,start))) :
    validate.notify_duration_fits lead lane = ok true ∧ lead + lane = ok delay := by
  obtain ⟨o,call,_,valid⟩ := NvlinkProof.timer_refines delay lane offset root stop hl
  obtain ⟨amount,pos⟩ := valid (lead,start) (Result.ok_injective (call.symm.trans run))
  change lead.val = delay.val - lane.val at amount
  have value : lead.val + lane.val = delay.val := by omega
  have ready : validate.notify_duration_fits lead lane = ok true := by
    rw [notify_duration,Result.ok.injEq,decide_eq_true_eq,value]
    exact ⟨pos,by scalar_tac⟩
  obtain ⟨n,eq,val⟩ := notify_exact ready
  exact ⟨ready, eq.trans (congrArg Result.ok (UScalar.eq_of_val_eq (val.trans value)))⟩

end StageBounds
