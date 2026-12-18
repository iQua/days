import Proof.Roce.Check
import Proof.Roce.Receiver
import LeanGuard.Days.DcqcnWitness
import Batteries.Tactic.OpenPrivate

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days LeanGuard.Shared.Witness
open private LeanGuard.Days.DcqcnWitness.receive LeanGuard.Days.DcqcnWitness.Receiver
  LeanGuard.Days.DcqcnWitness.Receiver.mk from LeanGuard.Days.DcqcnWitness

def cnpEnabled (s : DcqcnReceiverState) (now : U64) (ce : Bool) : Bool :=
  ce && (s.last_cnp_time_ns.map UScalar.val).all (· + s.cnp_interval_ns.val ≤ now.val)

def cnpAfter (s : DcqcnReceiverState) (now : U64) (send : Bool) : DcqcnReceiverState :=
  if send then {s with last_cnp_time_ns := some now} else s

theorem cnp_refines (s : DcqcnReceiverState) (now : U64) (ce : Bool) :
    notification_point_sends_cnp s now ce =
      ok (cnpEnabled s now ce, cnpAfter s now (cnpEnabled s now ce)) := by
  have hopen : core.option.Option.is_none_or
      notification_point_sends_cnp.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      s.last_cnp_time_ns (s.cnp_interval_ns, now) =
    ok ((s.last_cnp_time_ns.map UScalar.val).all (· + s.cnp_interval_ns.val ≤ now.val)) := by
    cases s.last_cnp_time_ns with
    | none => rfl
    | some last =>
      have ho := opened last s.cnp_interval_ns now
      simp [core.option.Option.is_none_or,
        notification_point_sends_cnp.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        lift]
      cases e : U64.checked_add last s.cnp_interval_ns <;> rw [e] at ho
      all_goals exact congrArg ok ho
  simp only [notification_point_sends_cnp, hopen, cnpAfter, cnpEnabled, bind_ok]
  cases ce
  · rfl
  · simp only [ite_true, Bool.true_and]
    split <;> simp_all

def cnpReceiver (s : DcqcnReceiverState) : LeanGuard.Days.DcqcnWitness.Receiver :=
  LeanGuard.Days.DcqcnWitness.Receiver.mk s.cnp_size_bytes.val s.cnp_interval_ns.val
    (s.last_cnp_time_ns.map UScalar.val)

/-- Metadata constraints checked on the wire by LeanGuard. -/
def matchesCnp (s : DcqcnReceiverState) (step : Transport.Step) (p : Packet) (send : Bool) : Bool :=
  p.kind == "data" &&
    if send then
      match step.enqueued with
      | [cnp] => cnp.kind == "dcqcn_cnp" && cnp.stamp == .step step.id &&
          cnp.flow == p.flow && cnp.trigger == some p.payload && cnp.bytes == s.cnp_size_bytes.val &&
          !cnp.ce
      | _ => false
    else step.enqueued.isEmpty

private theorem pure_iff {α : Type} (x out : α) :
    (pure x : Except String α) = .ok out ↔ out = x := by
  change Except.ok x = (Except.ok out : Except String α) ↔ out = x
  simp [eq_comm]

/-- The logged CNP obligation is exactly the extracted decision. On acceptance the checker
    returns exactly the projection of the extracted next state. -/
theorem cnp_witness_refines (s : DcqcnReceiverState) (now : U64) (ce : Bool)
    (step : Transport.Step) (p : Packet)
    (ht : step.row.event.key.time = now.val) (hc : step.row.ce = some ce) :
    ∃ send t, notification_point_sends_cnp s now ce = ok (send, t) ∧
      ∀ out, LeanGuard.Days.DcqcnWitness.receive step p (cnpReceiver s) = .ok out ↔
        matchesCnp s step p send = true ∧ out = cnpReceiver t := by
  refine ⟨_, _, cnp_refines s now ce, ?_⟩
  intro out
  simp only [LeanGuard.Days.DcqcnWitness.receive, ht, hc, cnpReceiver, matchesCnp, cnpAfter,
    require_iff, Bool.and_eq_true, and_assoc]
  cases h : cnpEnabled s now ce
  · have h' : ¬ (ce = true ∧ (s.last_cnp_time_ns.map UScalar.val).all
        (· + s.cnp_interval_ns.val ≤ now.val) = true) := by simpa [cnpEnabled] using h
    simp only [h', ite_false, Bool.false_eq_true, require_iff, pure_iff]
  · simp only [cnpEnabled, Bool.and_eq_true] at h
    simp only [h.1, h.2, and_self, ite_true]
    match step.enqueued with
    | [_] => simp only [require_iff, pure_iff, Option.map_some, Bool.and_eq_true]
    | [] | _ :: _ :: _ =>
      simp only [Bool.false_eq_true, false_and, and_false, iff_false]
      rintro ⟨_, hf⟩
      contradiction

end RoceProof
