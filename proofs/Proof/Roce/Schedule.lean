import Proof.Roce.State

/-! Pacing grid, legal parks, predicted status and retransmission inventory. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status pacerFor widen_product checked_word limit)

theorem checkWhen {ε : Type} (p : Prop) [Decidable p]
    (m : Result (core.result.Result Unit ε)) :
    (if p then m else ok (.Ok ())) = ok (.Ok ()) ↔ (p → m = ok (.Ok ())) := by
  split <;> simp_all

private theorem grid_check (r : RoceGenerator) (d : U64) (h : 0 < r.pacer.pacing_interval_ns.val) :
    (if d ≥ r.pacer.first_pacing_time_ns then
      Aeneas.Std.bind (d - r.pacer.first_pacing_time_ns) fun t =>
      Aeneas.Std.bind (t % r.pacer.pacing_interval_ns) fun m =>
        ok (decide (m = 0#u64))
    else ok false) = ok (onGrid (senderConfig r) r.pacer.first_pacing_time_ns.val d.val) := by
  by_cases early : r.pacer.first_pacing_time_ns.val ≤ d.val
  · obtain ⟨dt, he, ve, _⟩ := success (U64.sub_spec early)
    obtain ⟨m, hm, vm⟩ := success (U64.rem_spec dt (y := r.pacer.pacing_interval_ns) (Nat.ne_of_gt h))
    simp [ge_iff_le, UScalar.le_equiv, early, he, hm, onGrid, UScalar.eq_equiv, vm, ve, senderConfig]
    apply Bool.eq_iff_iff.mpr
    grind
  · simp [ge_iff_le, UScalar.le_equiv, early, onGrid]

theorem status_ne (s t : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s t =
      ok (decide (status s ≠ status t)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, status_eq]

private theorem credit_fit (credit tick : U128) :
    ¬core.option.Option.is_none (U128.checked_add credit tick) = true ↔
      credit.val + tick.val ≤ maxU128 := by
  have eq : U128.checked_add credit tick =
      UScalar.tryMkOpt .U128 (credit.val + tick.val) := checked_word _
  rw [eq]
  have hs := checked128 (credit.val + tick.val)
  cases he : UScalar.tryMkOpt .U128 (credit.val + tick.val) <;>
    simp [he, core.option.Option.is_none] at hs ⊢ <;> exact hs

/-- The caller counts all ticks for a parked token, and ticks at the
recorded departure for an armed token. The callback need only be read
in the parked case with pending data and no other reason for a park. -/
theorem schedule_refines {T : Type} (f : core.ops.function.FnOnce T Unit Bool)
    (g : FlowGeneratorState) (r : RoceGenerator) (gated : Bool) (count : Usize)
    (arg : T) (blocked : Bool) (block : f.call_once arg () = ok blocked)
    (period : 0 < r.pacer.pacing_interval_ns.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    qp.schedule f g r gated count arg = ok (.Ok ()) ↔
      RoceSpec.schedule (senderConfig r) (senderState g r) r.controller.current_rate_bps.val
        g.next_emission.departure_time_ns.val count.val count.val gated r.window_parked blocked = true := by
  cases armed : r.pacer_armed <;>
    simp only [qp.schedule, grid_check r _ period, bind_ok, block, status_eq, status_ne,
    show status .Stopped = .stopped by rfl, show status .Scheduled = .scheduled by rfl,
    show status .Blocked = .blocked by rfl, RoceSpec.schedule, senderState, armed]
  · have off : pacerFor false (status g.next_emission.status) ≠ .armed := by
      unfold pacerFor
      simp
      split <;> decide
    rcases Bool.eq_false_or_eq_true r.window_parked with held | held <;>
      simp only [held, off, Bool.false_eq_true, ite_false, ite_true, rejectL, rejectR, checkWhen,
        UScalar.lt_equiv] <;>
      simp [UScalar.eq_equiv, senderConfig]
    grind
  · simp only [show pacerFor true (status g.next_emission.status) = .armed by rfl, ite_true,
      UScalar.lt_equiv, rejectL, rejectR, checkWhen, decide_eq_true_eq, bne_iff_ne, not_not,
      UScalar.eq_equiv, Bool.and_eq_true, Bool.or_eq_true, show (1#usize).val = 1 by rfl]
    by_cases pending : r.next_psn.val < r.pacer.total_bytes.val
    · obtain ⟨tick, ht, vt⟩ := widen_product r.controller.current_rate_bps r.pacer.pacing_interval_ns
      obtain ⟨k, hk, vk⟩ := PfcControl.Grid.armed_status_refines g r pending maximum
      simp only [lift, bind_ok, ht, hk, rejectL, credit_fit, vt, vk,
        senderState, senderConfig, tickCredit, armed, pacerFor, ite_true, and_assoc]
      simp [pending, Nat.not_le.mpr pending]
      grind
    · simp [pending, senderConfig, Nat.le_of_not_lt pending]

theorem timeout_inventory {T : Type} (f : core.ops.function.FnOnce T Unit U64)
    (r : RoceGenerator) (high count : U64) (arg : T) (atTime : U64)
    (readAt : f.call_once arg () = ok atTime) (order : r.snd_una.val ≤ high.val) :
    qp.timeout f r high count arg = ok (.Ok ()) ↔
      RoceSpec.timerInventory r.rto_ns.val (high.val - r.snd_una.val) r.rto_deadline_ns.val
        count.val atTime.val = true := by
  simp only [qp.timeout, readAt, bind_ok, UScalar.eq_equiv, RoceSpec.timerInventory,
    bne_iff_ne, show (0#u64).val = 0 by rfl]
  split_ifs <;> simp_all <;> omega

end RoceProof
