import Proof.Roce.Peer
import Proof.Roce.Release

/-!
# A sender in the first state of a run

**`first_stands`**: if the validator accepts a sender whose stage has started, `Stands` holds of it. A sender whose stage has
not started is `Fresh`, and it stands once the stage starts (`release_refines`).

The validator looks up the pending events, the packets and the receiver of a sender in tables. `Inventory` is what these
look-ups return.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran needOf pacerOf Kept)

/-- `Peer` is the state of a receiver. -/
structure Inventory (Peer : Type) where
  gated : Bool
  stop : U64
  first : Option U64
  resident : Option PacketDescriptor
  /-- The pending ticks of the sender: all of them, or those at one time. -/
  ticks : Option U64 → Usize
  /-- The pending timeouts of the sender: all of them, or those at one time. -/
  timers : Option U64 → U64
  reverse : Bool
  peer : Option Peer

/-- **What the validator has checked about a sender.** -/
structure Admitted (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory RoceReceiverState) : Prop where
  state : StateOk g r
  token : ∃ p, i.resident = some p ∧ tokenOk g r p = true
  /-- An armed pacer has one pending tick, at the departure of the generator. A pacer that is not armed has none. -/
  ticks : if r.pacer_armed then (i.ticks none).val = 1 ∧ (i.ticks (some g.next_emission.departure_time_ns)).val = 1
    else (i.ticks none).val = 0
  /-- The status of a sender that has started says what it does next. -/
  kept : i.gated = false → Kept (need (senderConfig r) (rate r) (senderState g r)) g.next_emission r.pacer_armed
  /-- A stopped sender has its next turn after the end of the run. -/
  stopped : i.gated = false → ∀ t, (senderState g r).pacer = .stopped t → i.stop.val < t
  frames : reserved g.next_emission r.pacer_armed (i.first.map (·.val)) r.pacer.pacing_interval_ns.val i.stop.val < 2 ^ 64
  timeout : RoceSpec.timerInventory r.rto_ns.val (g.bytes_emitted.val - r.snd_una.val)
    r.rto_deadline_ns.val (i.timers none).val (i.timers (some r.rto_deadline_ns)).val = true
  fresh : i.gated = true → Fresh g r
  reverse : i.reverse = true
  receiver : ∃ p, i.peer = some p ∧ peerOk g r p

theorem one_tick {T : Type} {f : core.ops.function.Fn T (Option U64) Usize} {ticks : T} {n : Usize}
    {g : FlowGeneratorState} {armed : Bool} {count : Option U64 → Usize} (reads : ∀ t, f.call ticks t = ok (count t))
    (run : qp.pending f g armed ticks = ok n) (one : n.val = armed.toNat) :
    if armed then (count none).val = 1 ∧ (count (some g.next_emission.departure_time_ns)).val = 1
    else (count none).val = 0 := by
  have top : core.num.Usize.MAX.val ≠ 1 := by
    have : core.num.Usize.MAX.val = Usize.max := by simp
    rw [this]
    have := Usize.bounds_eq
    rcases this with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
  unfold qp.pending at run
  simp only [reads, bind_ok] at run
  cases armed
  · simp only [Bool.false_eq_true, ite_false, ok.injEq] at run ⊢
    rw [run]
    exact one
  · simp only [ite_true] at run ⊢
    split at run
    · rename_i all
      cases CardProof.same run
      exact ⟨by rw [all]; rfl, one⟩
    · cases CardProof.same run
      exact absurd one top

/-- **The call `validate::qp::validate_sender`.** The premises say what the look-ups return. -/
theorem admission_refines {T R P : Type}
    (ft : core.ops.function.Fn T (Option U64) Usize) (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceReceiverState))
    (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory RoceReceiverState) (ticks : T) (timers : R) (peer : P)
    (clock : ∀ t, ft.call ticks t = ok (i.ticks t)) (rt : ∀ t, fr.call timers t = ok (i.timers t))
    (other : fp.call_once peer () = ok i.peer) (ready : Ready r)
    (run : qp.validate_sender ft fr fp g r i.gated i.stop i.first i.resident ticks timers i.reverse peer = ok (.Ok ())) :
    Admitted g r i := by
  unfold qp.validate_sender at run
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
  obtain ⟨one, status⟩ := schedule_spec schedule
  obtain ⟨m, again, alike, _⟩ := need_refines g checked.scaled
  obtain rfl : wants = m := by simpa [asked] using again
  have calm : needOf wants ≠ .exhausted := by
    rw [alike]
    unfold need
    split
    · simp
    · split <;> simp
  have readAt :
      (qp.validate_sender.closure.Insts.CoreOpsFunctionFnOnceTupleU64 ft fr fp).call_once
        (timers, r) () = ok (i.timers (some r.rto_deadline_ns)) := rt _
  have order : r.snd_una.val ≤ g.bytes_emitted.val := checked.order.una.trans checked.order.high
  have ends : (i.gated = true → Fresh g r) ∧ i.reverse = true ∧ ∃ p, i.peer = some p ∧ peerOk g r p := by
    have last : ∀ {out}, (if i.reverse = true then do
          let o ← fp.call_once peer ()
          let q ← core.option.Option.ok_or o (qp.SenderRefusal.Invalid out)
          let cf ← core.result.Result.Insts.CoreOpsTry.branch q
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => qp.receiver r g.bytes_emitted val
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame qp.SenderRefusal) residual
        else ok (core.result.Result.Err (qp.SenderRefusal.Invalid (toStr "requires a reverse feedback route")))) =
          ok (.Ok ()) → i.reverse = true ∧ ∃ p, i.peer = some p ∧ peerOk g r p := by
      intro out h
      simp only [rejectR, other, bind_ok] at h
      refine ⟨h.1, ?_⟩
      cases present : i.peer with
      | none =>
        simp [present, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | some p =>
        simp only [present, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact ⟨p, rfl, (receiver_refines g r p checked.order.mtu ready.rates.2).mp h.2⟩
    cases gated : i.gated
    · simp only [gated, Bool.false_eq_true, ite_false] at run
      exact ⟨by simp, last run⟩
    · simp only [gated, ite_true] at run
      obtain ⟨_, new, run⟩ := ran run
      pass run as u₅
      exact ⟨fun _ => (unreleased_refines g r).mp new, last run⟩
  refine ⟨checked, (token_refines g r i.resident).mp token, one_tick clock pending one, ?_, ?_, ?_, ?_, ends.1, ends.2.1,
    ends.2.2⟩
  · intro off
    rw [← alike]
    exact (status off).1
  · intro off t at_
    have := (status off).2 t
    simp only [calm, decide_false] at this
    exact this at_
  · rw [← opportunities_spec opportunities]
    have := U64.le_max k
    omega
  · exact (timeout_inventory _ r g.bytes_emitted _ _ _ readAt order).mp timeout

/-- **Every sender with Go-back-N in the first state of a run stands**, if its stage has started. -/
theorem first_stands {g : FlowGeneratorState} {r : RoceGenerator} {i : Inventory RoceReceiverState} (kind : g.kind = .Roce r) (ready : Ready r)
    (admitted : Admitted g r i) (started : i.gated = false) : Stands g r :=
  ⟨kind, admitted.state.order, ready, admitted.kept started, admitted.state.outstanding, admitted.state.unacknowledged⟩

end RoceProof
