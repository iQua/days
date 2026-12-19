import Proof.Pfc.InventoryMember
import Proof.Dcqcn.Materialize

/-!
The final action of a sender response implements LeanGuard's
`Roce.settle` and releases obsolete entries of the PFC inventory
(`Host.member` in the committed host specification). The input sender
already incorporates the transport's ACK, NACK or timeout decision.
-/

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce RustTime.scalar.pfc
open LeanGuard.Days LeanGuard.Days.Semantics DcqcnProof

private theorem status_after (g : FlowGeneratorState) (r : RoceGenerator)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    ∃ k, settled_status r g.next_emission.status = ok k ∧
      Grid.status k = (Roce.settle (Grid.senderConfig r) r.controller.current_rate_bps.val
        (Grid.senderState g r) (Grid.status g.next_emission.status)).status := by
  change ∃ k, settled_status r g.next_emission.status = ok k ∧ Grid.status k =
    (if r.snd_una.val ≥ r.pacer.total_bytes.val then Roce.Status.finished
     else if Grid.pacerFor r.pacer_armed (Grid.status g.next_emission.status) = .armed then
       Roce.armedStatus (Grid.senderConfig r) r.controller.current_rate_bps.val (Grid.senderState g r)
     else Grid.status g.next_emission.status)
  simp only [settled_status, ge_iff_le, UScalar.le_equiv, Grid.pacerFor]
  split
  · exact ⟨_, rfl, rfl⟩
  cases armed : r.pacer_armed with
  | false =>
    refine ⟨_, rfl, ?_⟩
    cases Grid.status g.next_emission.status <;> rfl
  | true =>
    by_cases pending : r.next_psn.val < r.pacer.total_bytes.val
    · exact Grid.armed_status_refines g r pending maximum
    have done := Nat.le_of_not_lt pending
    refine ⟨.Blocked, ?_, ?_⟩
    · simp [armed_status, UScalar.le_equiv, done]
    · simp [Roce.armedStatus, Grid.senderState, Grid.senderConfig, done, Grid.status]

/-- A response installs the settled pacer and both outstanding-byte counts.
The previous status only matters for an unarmed, unfinished pair. -/
theorem settle_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (outstanding : r.snd_una.val ≤ g.bytes_emitted.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    ∃ t, scalar.settle_roce_sender g r g.next_emission.status = ok t ∧
      t = { g with
        next_emission := { g.next_emission with status := t.next_emission.status }
        feedback := { g.feedback with
          outstanding_bytes := t.feedback.outstanding_bytes
          unacknowledged_bytes := t.feedback.outstanding_bytes } } ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      Grid.senderState t r = Roce.settle (Grid.senderConfig r) r.controller.current_rate_bps.val
        (Grid.senderState g r) (Grid.status g.next_emission.status) := by
  obtain ⟨bytes, sub, value, _⟩ := Protocols.success
    (U64.sub_spec (x := g.bytes_emitted) (y := r.snd_una) outstanding)
  obtain ⟨k, hk, hs⟩ := status_after g r maximum
  simp only [scalar.settle_roce_sender, hk, sub, bind_ok]
  refine ⟨_, rfl, rfl, value, ?_⟩
  simp only [Roce.settle, Grid.senderState, Grid.pacerFor, Grid.senderConfig] at hs ⊢
  simp only [← hs]
  cases armed : r.pacer_armed <;> cases old : g.next_emission.status <;>
    simp [armed, old, Grid.status] at hs ⊢
  all_goals by_cases done : r.pacer.total_bytes.val ≤ r.snd_una.val <;>
    simp_all

def responseInput : Response → RoceSenderKind × Option RoceAckHeader
  | .Ack h => (.Ack, some h)
  | .Nack h => (.Nack, some h)
  | .Timeout => (.Timeout, none)

def responseRecord (action : Response) (parent : event.Event) (priority : U8)
    (t : FlowGeneratorState) (r : RoceGenerator) (after : RoceSenderView) (due : U64)
    (before : RoceSenderView) : mechanism_trace.MechanismTransitionRecord :=
  .Roce (.Sender { Grid.resumeRecord parent.key parent.target t.flow priority r before after due with
    kind := (responseInput action).1
    input_acknowledgment := (responseInput action).2.map (·.acknowledgment)
    input_ce_echo := (responseInput action).2.map (·.ce_echo) })

private theorem record (action : Response) (parent : event.Event) (priority : U8)
    (t : FlowGeneratorState) (r : RoceGenerator) (before : Option RoceSenderView)
    (after : RoceSenderView) (due : U64) (hd : r.controller.due_ns = ok due)
    (ho : RoceSenderView.of t r = ok after) :
    core.option.Option.map
      Response.finish.closure.Insts.CoreOpsFunctionFnOnceTupleRoceSenderViewMechanismTransitionRecord
      before (action, parent.key, parent.target, t, priority, r) =
      ok (before.map (responseRecord action parent priority t r after due)) := by
  cases before with
  | none => rfl
  | some v =>
    cases action <;> simp only [core.option.Option.map,
      Response.finish.closure.Insts.CoreOpsFunctionFnOnceTupleRoceSenderViewMechanismTransitionRecord.call_once,
      uncurry, ho, scalar.roce_sender_record, hd, bind_ok, bind_tc_ok,
      scalar.roce_sender_record.closure.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderU64.call_once,
      scalar.roce_sender_record.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderBool.call_once] <;>
      rfl

/-- An existing entry survives precisely while the sender remains
parked and has more data to send and acknowledge. No set grows here. -/
def releaseSlot (tracked : Option Usize) (config : Roce.SenderConfig) (s : Roce.SenderState) :
    Option Usize :=
  if s.pacer = .parked ∧ s.nextPsn < config.totalBytes ∧ s.sndUna < config.totalBytes then
    none else tracked

theorem releaseSlot_member (mask : Pfc.PauseMask) (c : Nat) (i : Usize)
    (paused : Pfc.eligible mask c = false) (config : Roce.SenderConfig) (s : Roce.SenderState) :
    releaseSlot (some i) config s = none ↔ member true false mask c config s := by
  simp [releaseSlot, member, paused]

private theorem finish (action : Response) (parent : event.Event) (priority : U8)
    (g t : FlowGeneratorState) (r : RoceGenerator) (before : Option RoceSenderView)
    (tracked : Option Usize) (log : Option mechanism_trace.MechanismTransitionRecord)
    (settled : scalar.settle_roce_sender g r g.next_emission.status = ok t)
    (write : core.option.Option.map
      Response.finish.closure.Insts.CoreOpsFunctionFnOnceTupleRoceSenderViewMechanismTransitionRecord
      before (action, parent.key, parent.target, { t with kind := .Roce r }, priority, r) = ok log) :
    action.finish parent priority tracked g r before = ok
      ((releaseSlot tracked (Grid.senderConfig r) (Grid.senderState t r), log),
        { t with kind := .Roce r }) := by
  rcases t with ⟨flow, count, bytes, ⟨status, time, payload⟩, rng, feedback, kind⟩
  simp only [Response.finish, settled, bind_ok]
  split
  · rename_i armed
    simp only [bind_ok, uncurry, write]
    simp [releaseSlot, Grid.senderState, Grid.pacerFor, armed]
  · rename_i parked
    cases status <;> simp only [bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte] <;>
      (try split_ifs) <;> simp only [bind_ok, uncurry, write] <;>
      simp_all [releaseSlot, Grid.senderState, Grid.senderConfig, Grid.pacerFor, Grid.status,
        UScalar.lt_equiv]

/-- Installation, both outstanding counters, the exact release decision,
and the optional full typed row for each of the three transport inputs. -/
theorem response_refines (action : Response) (parent : event.Event) (priority : U8)
    (tracked : Option Usize) (g : FlowGeneratorState) (r : RoceGenerator)
    (before : Option RoceSenderView) (outstanding : r.snd_una.val ≤ g.bytes_emitted.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    ∃ t after due,
      action.finish parent priority tracked g r before =
        ok ((releaseSlot tracked (Grid.senderConfig r) (Grid.senderState t r),
          before.map (responseRecord action parent priority t r after due)), t) ∧
      t = { g with
        kind := .Roce r
        next_emission := { g.next_emission with status := t.next_emission.status }
        feedback := { g.feedback with
          outstanding_bytes := t.feedback.outstanding_bytes
          unacknowledged_bytes := t.feedback.outstanding_bytes } } ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      Grid.senderState t r = Roce.settle (Grid.senderConfig r) r.controller.current_rate_bps.val
        (Grid.senderState g r) (Grid.status g.next_emission.status) ∧
      Grid.senderView after = Grid.senderState t r ∧
      due.val = min (Dcqcn.increaseDue (state r.controller)) (Dcqcn.decreaseDue (state r.controller)) := by
  obtain ⟨t, settle, fields, bytes, state⟩ := settle_refines g r outstanding maximum
  let installed := { t with kind := FlowGeneratorKind.Roce r }
  obtain ⟨after, view, actual⟩ := Grid.sender_view_refines installed r
  obtain ⟨due, hd, deadline⟩ := due_ns_refines r.controller
  have written := record action parent priority installed r before after due hd view
  refine ⟨installed, after, due, finish action parent priority g t r before tracked _ settle written,
    ?_, bytes, state, actual, deadline⟩
  exact congrArg (fun x : FlowGeneratorState => { x with kind := FlowGeneratorKind.Roce r }) fields

end PfcControl.Host
