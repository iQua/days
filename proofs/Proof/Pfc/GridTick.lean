import Proof.Pfc.GridStatus

namespace PfcControl.Grid

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- A selected PFC-parked pair immediately after controller advancement.
The host establishes membership and priority separately. -/
structure Input (g : FlowGeneratorState) (r : RoceGenerator) (q : Parked) : Prop where
  flow : g.flow.val = q.flow
  token : r.pacing_timer_payload.val = q.token
  anchor : r.pacer.first_pacing_time_ns.val = q.anchor
  interval : r.pacer.pacing_interval_ns.val = q.interval
  positive : 0 < q.interval
  unarmed : r.pacer_armed = false
  noWindow : r.window_parked = false
  unstopped : g.next_emission.status ≠ .Stopped
  pending : r.next_psn.val < r.pacer.total_bytes.val
  unfinished : r.snd_una.val < r.pacer.total_bytes.val
  outstanding : r.snd_una.val ≤ g.bytes_emitted.val
  maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val

variable {g : FlowGeneratorState} {r : RoceGenerator} {q : Parked}

def limit (n : Nat) : Option Nat :=
  if n ≤ maxWord then some n else none

theorem checked_limit (n : Nat) :
    (UScalar.tryMkOpt .U64 n).map UScalar.val = limit n := by
  have h := UScalar.tryMkOpt_eq .U64 n
  cases e : UScalar.tryMkOpt .U64 n with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    rw [limit, ite_eq_right (by unfold maxWord; omega)]
    rfl
  | some w =>
    rw [e] at h
    have hl : n ≤ maxWord := by rw [← h.1]; exact U64.le_max _
    simp [limit, hl, h.1]

/-- The next arithmetic operation cannot shrink the intermediate value.
An earlier overflow therefore means the final value also exceeds u64. -/
private theorem checked_then {C : Type} (inst : core.ops.function.FnOnce C U64 (Option U64))
    (c : C) (f : Nat → Nat)
    (step : ∀ x, inst.call_once c x = ok (UScalar.tryMkOpt .U64 (f x.val)))
    {n : Nat} {v : Option U64} (hv : v.map UScalar.val = limit n) (mono : n ≤ f n) :
    ∃ out, core.option.Option.and_then inst v c = ok out ∧ out.map UScalar.val = limit (f n) := by
  cases v with
  | none =>
    have huge : ¬ n ≤ maxWord := by simpa [limit] using hv
    exact ⟨none, rfl, by simp [limit, show ¬ f n ≤ maxWord from fun h => huge (mono.trans h)]⟩
  | some x =>
    have eq : x.val = n := by
      unfold limit at hv
      split at hv <;> simp_all
    exact ⟨_, step x, by rw [checked_limit, eq]⟩

/-- Before the anchor, restart at the anchor. Otherwise take the first
strictly later grid point. Checked overflow is exactly failure to fit. -/
theorem restart_time_refines (r : RoceGenerator) (now : U64)
    (interval : r.pacer.first_pacing_time_ns.val ≤ now.val → 0 < r.pacer.pacing_interval_ns.val) :
    ∃ t, restart_time_ns r now = ok t ∧
      t.map UScalar.val =
        limit (restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val now.val) := by
  simp only [restart_time_ns, restartTime, senderConfig, UScalar.lt_equiv]
  by_cases early : now.val < r.pacer.first_pacing_time_ns.val
  · have fit : r.pacer.first_pacing_time_ns.val ≤ maxWord := U64.le_max _
    simp [early, limit, fit]
  have hi := interval (Nat.le_of_not_lt early)
  obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := now)
    (y := r.pacer.first_pacing_time_ns) (Nat.le_of_not_lt early))
  obtain ⟨k, hk, vk⟩ := success (U64.div_spec d (y := r.pacer.pacing_interval_ns)
    (Nat.ne_of_gt hi))
  have inc : (U64.checked_add k 1#u64).map UScalar.val = limit (k.val + 1) := by
    change (Option.ofResult (UScalar.tryMk .U64 (k.val + 1))).map UScalar.val = _
    rw [checked_word, checked_limit]
  obtain ⟨offset, mul, value⟩ := checked_then
    restart_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64
    r.pacer.pacing_interval_ns (fun n => n * r.pacer.pacing_interval_ns.val)
    (fun x => congrArg ok (checked_word _)) inc (Nat.le_mul_of_pos_right _ hi)
  obtain ⟨tick, add, eq⟩ := checked_then
    restart_time_ns.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64
    r.pacer.first_pacing_time_ns (fun n => r.pacer.first_pacing_time_ns.val + n)
    (fun x => congrArg ok (checked_word _)) value (Nat.le_add_left _ _)
  refine ⟨tick, ?_, ?_⟩
  · simp only [early, ite_false, hd, hk, lift, bind_ok, mul, add]
  · simpa only [early, ite_false, vk, vd] using eq

private theorem grid_value (now stop : U64) (inp : Input g r q) :
    ∃ t, restart_time_ns r now = ok t ∧
      t.map UScalar.val = limit (q.restart now.val stop.val).tick := by
  rw [restart_time q _ _ (senderConfig r) inp.interval inp.positive, ← inp.anchor]
  exact restart_time_refines r now (fun _ => inp.interval.symm ▸ inp.positive)

/-- The departure field holds the grid tick even when the pacer stops. -/
def timed (g : FlowGeneratorState) (u : U64) (armed : Bool) : FlowGeneratorState :=
  {g with next_emission := {g.next_emission with
    departure_time_ns := u
    status := if armed then g.next_emission.status else .Stopped}}

private theorem apply_restart (now stop : U64) (inp : Input g r q)
    (t : Option U64) (ht : restart_time_ns r now = ok t) :
    scalar.restart_roce_pacer g r now stop false = ok (match t with
    | none => (.Err (.GeneratorTimeOverflow g.flow), g, r)
    | some u =>
      let armed := decide (u.val ≤ stop.val)
      (.Ok (if armed then some u else none), timed g u armed, {r with pacer_armed := armed})) := by
  unfold scalar.restart_roce_pacer
  simp [core.mem.replace, Nat.not_le_of_lt inp.pending, Nat.not_le_of_lt inp.unfinished]
  rw [ite_eq_right (Bool.eq_false_iff.mp inp.unarmed)]
  have same : {r with window_parked := false} = r := by rw [← inp.noWindow]
  conv_lhs => rw [same, ht]
  cases t with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some u =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, timed, ← inp.noWindow]
    split <;> rename_i h
    · rw [decide_eq_true h]
    · rw [decide_eq_false h, ← inp.unarmed]

/-- Overflow is reported before testing the inclusive stop. -/
theorem resume_overflow (now stop : U64) (inp : Input g r q)
    (huge : maxWord < (q.restart now.val stop.val).tick) :
    scalar.restart_roce_pacer g r now stop false =
      ok (.Err (.GeneratorTimeOverflow g.flow), g, r) := by
  obtain ⟨t, he, hv⟩ := grid_value now stop inp
  simp [limit, Nat.not_le_of_lt huge] at hv
  subst t
  exact apply_restart now stop inp none he

/-- A representable tick always sets the departure field. Only an armed
row returns a timer for the host to enqueue. -/
theorem restart_fits (now stop : U64) (inp : Input g r q)
    (fits : (q.restart now.val stop.val).tick ≤ maxWord) :
    let row := q.restart now.val stop.val
    ∃ u : U64, u.val = row.tick ∧ scalar.restart_roce_pacer g r now stop false =
      ok (.Ok (if row.armed then some u else none), timed g u row.armed,
        {r with pacer_armed := row.armed}) := by
  obtain ⟨t, he, hv⟩ := grid_value now stop inp
  cases t with
  | none => simp [limit, fits] at hv
  | some u =>
    have eq : u.val = (q.restart now.val stop.val).tick := by simpa [limit, fits] using hv
    refine ⟨u, eq, ?_⟩
    rw [apply_restart now stop inp (some u) he]
    simp only [eq]
    rfl

end PfcControl.Grid
