import Proof.Roce.Admission
import Proof.Selective.Release

/-!
# A selective sender in the first state of a run, with its timers and its receiver

**`first_stands`**: if the validator accepts a sender whose stage has started, `Stands` holds of it. A sender whose stage has not
started is `Fresh`, and it stands once the stage starts (`release_refines`).

As for Go-back-N, `Inventory` is what the look-ups of the validator return.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (rate Ready Inventory tokenOk reserved one_tick schedule_spec opportunities_spec rejectL rejectR)
open CardProof (ran needOf pacerOf Kept)

variable {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}

theorem token_refines (resident : Option PacketDescriptor) :
    selective.token g r resident = ok (.Ok ()) ↔ ∃ p, resident = some p ∧ tokenOk g r p = true := by
  cases resident with
  | none => simp [selective.token]
  | some p =>
    cases kind : p.kind <;>
      simp only [selective.token, kind, SourceProof.ne_flow, SourceProof.ne_payload, bind_ok,
        rejectL, rejectR] <;>
      simp [tokenOk, kind, RoceSpec.token, UScalar.eq_equiv, and_assoc]

/-- What `validate::selective::receiver` asks of the receiver of a sender. -/
structure PeerOk (r : RoceGenerator) (s : RoceSelectiveSenderState) (p : RoceSelectiveReceiverState) : Prop where
  inv : ReceiverInv p
  valid : validReceiverState (selectiveConfig r s p.ack_size_bytes.val) (receiverState p) = true
  total : p.total_bytes = r.pacer.total_bytes
  mtu : p.mtu_bytes = r.pacer.mtu_bytes
  reorder : p.reorder_packets = s.reorder_packets
  size : minAckSizeBytes ≤ p.ack_size_bytes.val
  /-- It expects a packet of the window of the sender. -/
  low : s.una_ord.val ≤ p.expected_ord.val
  high : p.high_ord.val ≤ s.high_ord.val

/-- **What the validator has checked about a selective sender.** -/
structure Admitted (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState)
    (i : Inventory RoceSelectiveReceiverState) : Prop where
  state : StateOk g r s
  token : ∃ p, i.resident = some p ∧ tokenOk g r p = true
  /-- An armed pacer has one pending tick, at the departure of the generator. A pacer that is not armed has none. -/
  ticks : if r.pacer_armed then (i.ticks none).val = 1 ∧ (i.ticks (some g.next_emission.departure_time_ns)).val = 1
    else (i.ticks none).val = 0
  /-- The status of a sender that has started says what it does next. -/
  kept : i.gated = false → Kept (need (conf r s) (rate r) (selectiveSenderState g r s)) g.next_emission r.pacer_armed
  /-- A stopped sender has its next turn after the end of the run. -/
  stopped : i.gated = false → ∀ t, (selectiveSenderState g r s).pacer = .stopped t → i.stop.val < t
  frames : reserved g.next_emission r.pacer_armed (i.first.map (·.val)) r.pacer.pacing_interval_ns.val i.stop.val < 2 ^ 64
  timeout : TimerOk r s (i.timers none) (i.timers (some r.rto_deadline_ns))
  fresh : i.gated = true → Fresh g r s
  reverse : i.reverse = true
  receiver : ∃ p, i.peer = some p ∧ PeerOk r s p

/-- **The call `validate::selective::validate_sender`.** The premises say what the look-ups return. -/
theorem admission_refines {T R P : Type}
    (ft : core.ops.function.Fn T (Option U64) Usize) (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceSelectiveReceiverState))
    (i : Inventory RoceSelectiveReceiverState) (ticks : T) (timers : R) (peer : P)
    (clock : ∀ t, ft.call ticks t = ok (i.ticks t)) (rt : ∀ t, fr.call timers t = ok (i.timers t))
    (other : fp.call_once peer () = ok i.peer)
    (run : selective.validate_sender ft fr fp g r s i.gated i.stop i.first i.resident ticks timers i.reverse peer = ok (.Ok ())) :
    Admitted g r s i := by
  unfold selective.validate_sender at run
  obtain ⟨_, state, run⟩ := ran run
  pass run as u₁
  obtain ⟨_, token, run⟩ := ran run
  pass run as u₂
  obtain ⟨n, pending, run⟩ := ran run
  obtain ⟨wants, asked, run⟩ := ran run
  obtain ⟨_, schedule, run⟩ := ran run
  pass run as u₃
  obtain ⟨_, opportunities, run⟩ := ran run
  pass run as k
  simp only [rt, bind_ok] at run
  obtain ⟨_, timeout, run⟩ := ran run
  pass run as u₄
  have checked := state_spec state
  have readAt :
      (selective.validate_sender.closure.Insts.CoreOpsFunctionFnOnceTupleU64 ft fr fp).call_once
        (timers, r) () = ok (i.timers (some r.rto_deadline_ns)) := rt _
  have timer := timer_spec readAt timeout
  obtain ⟨inv, cursor⟩ := checked.inv timer
  obtain ⟨one, status⟩ := schedule_spec schedule
  obtain ⟨m, again, alike⟩ := need_refines (g := g) minAckSizeBytes inv
  obtain rfl : wants = m := by simpa [asked] using again
  have ends : (i.gated = true → Fresh g r s) ∧ i.reverse = true ∧ ∃ p, i.peer = some p ∧ PeerOk r s p := by
    have last : ∀ {out}, (if i.reverse = true then do
          let o ← fp.call_once peer ()
          let q ← core.option.Option.ok_or o (qp.SenderRefusal.Invalid out)
          let cf ← core.result.Result.Insts.CoreOpsTry.branch q
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => selective.receiver r s val
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame qp.SenderRefusal) residual
        else ok (core.result.Result.Err (qp.SenderRefusal.Invalid (toStr "requires a reverse feedback route")))) =
          ok (.Ok ()) → i.reverse = true ∧ ∃ p, i.peer = some p ∧ PeerOk r s p := by
      intro out h
      simp only [rejectR, other, bind_ok] at h
      refine ⟨h.1, ?_⟩
      cases present : i.peer with
      | none =>
        simp [present, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | some p =>
        simp only [present, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        have f := inv.facts
        obtain ⟨a, b, c, d, e, f, g, h⟩ := validate_selective_receiver_admits f.mtu f.total f.reorder f.reorderMax h.2
        exact ⟨p, rfl, a, b, c, d, e, f, g, h⟩
    cases gated : i.gated
    · simp only [gated, Bool.false_eq_true, ite_false] at run
      exact ⟨by simp, last run⟩
    · simp only [gated, ite_true] at run
      obtain ⟨_, new, run⟩ := ran run
      pass run as u₅
      exact ⟨fun _ => unreleased_spec new, last run⟩
  refine ⟨checked, (token_refines i.resident).mp token, one_tick clock pending one, ?_, ?_, ?_, timer, ends.1, ends.2.1, ends.2.2⟩
  · intro off
    rw [← alike]
    exact (status off).1
  · intro off t at_
    have := (status off).2 t
    rw [show decide (needOf wants = .exhausted) = s.exhausted by
      rw [alike, Bool.eq_iff_iff, decide_eq_true_eq]; exact need_exhausted inv] at this
    exact this at_
  · rw [← opportunities_spec opportunities]
    have := U64.le_max k
    omega

/-- **Every selective sender in the first state of a run stands**, if its stage has started. -/
theorem first_stands {i : Inventory RoceSelectiveReceiverState} (kind : g.kind = .Roce r) (ready : Ready r)
    (admitted : Admitted g r s i) (started : i.gated = false) : Stands g r s :=
  have ⟨inv, cursor⟩ := admitted.state.inv admitted.timeout
  ⟨kind, inv, cursor, ready, admitted.kept started, admitted.state.outstanding, admitted.state.unacknowledged⟩

end SelectiveProof
