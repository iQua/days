import Proof.Roce.Stop
import Proof.Roce.Peer

/-! One linked generator in the image. Counting and lookup callbacks have
the values at the indicated keys. No uniqueness or freshness assumption
is imposed on events by the proof. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

structure Inventory where
  gated : Bool
  stop : U64
  first : Option U64
  resident : Option PacketDescriptor
  ticks : Option U64 → Usize
  blocked : Bool
  timers : Option U64 → U64
  reverse : Bool
  peer : Option RoceReceiverState

def Inventory.departure (g : FlowGeneratorState) (r : RoceGenerator) : Option U64 :=
  if r.pacer_armed then some g.next_emission.departure_time_ns else none

structure Admitted (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory) : Prop where
  state : StateOk g r
  token : ∃ p, i.resident = some p ∧ tokenOk g r p = true
  schedule : RoceSpec.schedule (senderConfig r) (senderState g r) r.controller.current_rate_bps.val
    g.next_emission.departure_time_ns.val (i.ticks (some g.next_emission.departure_time_ns)).val
    (i.ticks none).val i.gated r.window_parked i.blocked = true
  stopped : RoceSpec.stopSafe (senderConfig r) (senderState g r) g.next_emission.departure_time_ns.val
    i.stop.val (i.first.map UScalar.val) r.window_parked = true
  slots : opportunityCount g r i.gated i.stop i.first ≤ maxU64
  credit : RoceSpec.creditRoom (senderConfig r) (senderState g r)
    (opportunityCount g r i.gated i.stop i.first) = true
  timeout : RoceSpec.timerInventory r.rto_ns.val (RoceSpec.outstanding (senderState g r))
    r.rto_deadline_ns.val (i.timers none).val (i.timers (some r.rto_deadline_ns)).val = true
  pristine : i.gated = true → pristineStage g r
  reverse : i.reverse = true
  receiver : ∃ p, i.peer = some p ∧ peerOk g r p

private theorem step {m : Result (core.result.Result Unit qp.SenderRefusal)}
    {k : core.result.Result Unit qp.SenderRefusal → Result (core.result.Result Unit qp.SenderRefusal)}
    (h : Aeneas.Std.bind m k = ok (.Ok ())) (err : ∀ e, k (.Err e) ≠ ok (.Ok ())) :
    m = ok (.Ok ()) ∧ k (.Ok ()) = ok (.Ok ()) := by
  obtain ⟨x, hx, h⟩ := ran h
  cases x with
  | Ok => exact ⟨hx, h⟩
  | Err e => exact (err e h).elim

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private theorem tick_counts (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory) :
    let n := (i.ticks (Inventory.departure g r)).val
    RoceSpec.schedule (senderConfig r) (senderState g r) r.controller.current_rate_bps.val
      g.next_emission.departure_time_ns.val n n i.gated r.window_parked i.blocked =
    RoceSpec.schedule (senderConfig r) (senderState g r) r.controller.current_rate_bps.val
      g.next_emission.departure_time_ns.val (i.ticks (some g.next_emission.departure_time_ns)).val
      (i.ticks none).val i.gated r.window_parked i.blocked := by
  cases h : r.pacer_armed <;>
    simp [Inventory.departure, RoceSpec.schedule, senderState, PfcControl.Grid.pacerFor, h]
  split <;> rfl

/-- The full sender decision, including the calls through the pending-event
and receiver lookups. Config validation precedes this decision. -/
theorem admission_refines {T B R P : Type}
    (ft : core.ops.function.FnOnce T (Option U64) Usize) (fb : core.ops.function.FnOnce B Unit Bool)
    (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceReceiverState))
    (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory) (ticks : T) (block : B)
    (timers : R) (peer : P)
    (clock : ft.call_once ticks (Inventory.departure g r) = ok (i.ticks (Inventory.departure g r)))
    (link : fb.call_once block () = ok i.blocked)
    (rt : ∀ t, fr.call timers t = ok (i.timers t))
    (other : fp.call_once peer () = ok i.peer)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)
    (bounds : r.controller.config.minimum_rate_bps.val ≤ r.controller.config.initial_rate_bps.val ∧
      r.controller.config.initial_rate_bps.val ≤ r.controller.config.maximum_rate_bps.val)
    (h : qp.validate_sender ft fb fr fp g r i.gated i.stop i.first i.resident ticks block timers
      i.reverse peer = ok (.Ok ())) : Admitted g r i := by
  have depart : core.bool.Bool.then_some r.pacer_armed g.next_emission.departure_time_ns =
      ok (Inventory.departure g r) := by simp only [core.bool.Bool.then_some, branch, Inventory.departure]
  simp only [qp.validate_sender, depart, bind_ok, clock] at h
  obtain ⟨hs, h⟩ := step h (by simp)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨ht, h⟩ := step h (by simp)
  simp only [bind_ok] at h
  obtain ⟨hp, h⟩ := step h (by simp)
  simp only [bind_ok] at h
  obtain ⟨he, h⟩ := step h (by simp)
  simp only [bind_ok] at h
  rw [token_refines] at ht
  have state := state_refines g r hs
  rw [schedule_refines _ _ _ _ _ _ _ link state.period maximum, tick_counts] at hp
  rw [stopped_refines _ _ _ _ state.period] at he
  rw [opportunities_refines _ _ _ _ _ state.period] at h
  cases count : checkedSlots (opportunityCount g r i.gated i.stop i.first) with
  | Err =>
    simp [count] at h
  | Ok k =>
    have vk := (checked_slots_ok _ k).mp count
    simp only [count, bind_ok, credit_room_refines g,
      vk, rt, other, rejectR] at h
    have readAt :
        (qp.validate_sender.closure.Insts.CoreOpsFunctionFnOnceTupleU64 ft fb fr fp).call_once
          (timers, r) () = ok (i.timers (some r.rto_deadline_ns)) := rt _
    obtain ⟨credit, h⟩ := h
    obtain ⟨timer, tail⟩ := step h (by simp)
    simp only [bind_ok] at tail
    rw [timeout_inventory _ _ _ _ _ _ readAt (state.order.1.trans state.order.2.1)] at timer
    have fits : k.val ≤ maxU64 := U64.le_max _
    rw [vk] at fits
    have endState : (i.gated = true → pristineStage g r) ∧ i.reverse = true ∧
        ∃ p, i.peer = some p ∧ peerOk g r p := by
      cases gated : i.gated
      · simp only [gated, Bool.false_eq_true, ite_false, rejectR] at tail
        cases present : i.peer <;> simp [present, core.option.Option.ok_or,
          receiver_refines _ _ _ state.mtu bounds] at tail ⊢
        exact tail
      · simp only [gated, ite_true] at tail
        obtain ⟨pristine, tail⟩ := step tail (by simp)
        rw [unreleased_refines] at pristine
        simp only [bind_ok, rejectR] at tail
        cases present : i.peer <;> simp [present, core.option.Option.ok_or, pristine,
          receiver_refines _ _ _ state.mtu bounds] at tail ⊢
        exact tail
    exact ⟨state, ht, hp, he, fits, credit, timer, endState.1, endState.2.1, endState.2.2⟩

end RoceProof
