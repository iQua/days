import Proof.Pfc.GridTick
import Proof.Words
import Proof.Roce.Spec

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime.validate RustTime.image
open LeanGuard.Days.Roce

def tickCount (start stop interval : Nat) : Nat :=
  if stop < start ∨ interval = 0 then 0 else (stop - start) / interval + 1

theorem count_slots (start stop period : Nat) :
    tickCount start stop period = RoceSpec.slots start stop period := by
  unfold tickCount RoceSpec.slots
  split_ifs <;> omega

/-- Both endpoints are included. Widening before addition is essential
    when the unit grid spans all 2^64 possible timestamps. -/
theorem ticks_from_refines (start stop interval : U64) :
    ∃ n, ticks_from start stop interval = ok n ∧
      n.val = tickCount start.val stop.val interval.val := by
  simp only [ticks_from, tickCount, gt_iff_lt, UScalar.lt_equiv,
    UScalar.eq_equiv, show (0#u64).val = 0 by rfl]
  by_cases empty : stop.val < start.val
  · simp [empty]
  by_cases hz : interval.val = 0
  · simp [hz, empty]
  obtain ⟨diff, hd, vd, _⟩ := success (U64.sub_spec (x := stop) (y := start)
    (Nat.le_of_not_lt empty))
  obtain ⟨q, hq, vq⟩ := success (U64.div_spec diff hz)
  obtain ⟨n, hn, vn⟩ := success (U128.add_spec
    (x := core.convert.num.FromU128U64.from q) (y := 1#u128) (by
      rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      change q.val + 1 ≤ _
      have := U64.le_max q
      omega))
  simp [empty, hz, hd, hq, hn, lift, vn, vq, vd]

/-- Every counted index denotes one grid point and every reference grid
    point through the cut has exactly one counted index. -/
def countsGrid (c : SenderConfig) (start stop n : Nat) : Prop :=
  (∀ i, i < n ↔ start + i * c.pacingIntervalNs ≤ stop) ∧
  (∀ time, time ≤ stop ∧ onGrid c start time = true ↔
    ∃! i, i < n ∧ time = start + i * c.pacingIntervalNs) ∧
  start + n * c.pacingIntervalNs = restartTime c start stop

private theorem counted (c : SenderConfig) (start stop : Nat) (hp : 0 < c.pacingIntervalNs) :
    countsGrid c start stop (tickCount start stop c.pacingIntervalNs) := by
  have idx (i : Nat) : i < tickCount start stop c.pacingIntervalNs ↔
      start + i * c.pacingIntervalNs ≤ stop := by
    by_cases empty : stop < start
    · simp [tickCount, empty]
      omega
    simp only [tickCount, empty, Nat.ne_of_gt hp, or_self, ite_false,
      Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    omega
  refine ⟨idx, ?_, ?_⟩
  · intro time
    simp only [onGrid, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, ha, hm⟩
      let i := (time - start) / c.pacingIntervalNs
      have ti : time = start + i * c.pacingIntervalNs := by
        have := Nat.mod_add_div' (time - start) c.pacingIntervalNs
        unfold i
        omega
      refine ⟨i, ⟨(idx i).mpr (ti ▸ ht), ti⟩, ?_⟩
      rintro j ⟨_, tj⟩
      exact Nat.mul_right_cancel hp (Nat.add_left_cancel (tj.symm.trans ti))
    · rintro ⟨i, ⟨hi, rfl⟩, _⟩
      exact ⟨(idx i).mp hi, Nat.le_add_right _ _, by simp⟩
  · by_cases empty : stop < start <;> simp [tickCount, restartTime, empty, Nat.ne_of_gt hp]

theorem ticks_from_grid (c : SenderConfig) (start stop interval : U64)
    (hi : c.pacingIntervalNs = interval.val) (hp : 0 < interval.val) :
    ∃ n, ticks_from start stop interval = ok n ∧ countsGrid c start.val stop.val n.val := by
  obtain ⟨n, hn, vn⟩ := ticks_from_refines start stop interval
  refine ⟨n, hn, ?_⟩
  rw [vn, ← hi]
  exact counted _ _ _ (hi ▸ hp)

def gridStart (g : FlowGeneratorState) (r : RoceGenerator) : Option U64 :=
  if r.pacer_armed then some g.next_emission.departure_time_ns
  else match g.next_emission.status with
    | .Blocked => some r.pacer.first_pacing_time_ns
    | _ => none

theorem roce_grid_ticks_refines (stop : U64) (g : FlowGeneratorState) (r : RoceGenerator) :
    ∃ n, roce_grid_ticks stop g r = ok n ∧ n.val =
      match gridStart g r with
      | none => 0
      | some start => tickCount start.val stop.val r.pacer.pacing_interval_ns.val := by
  by_cases armed : r.pacer_armed = true
  · simpa [gridStart, roce_grid_ticks, armed] using
      ticks_from_refines g.next_emission.departure_time_ns stop r.pacer.pacing_interval_ns
  have h := ticks_from_refines r.pacer.first_pacing_time_ns stop r.pacer.pacing_interval_ns
  have isBlocked (s : GeneratorStatus) :
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s .Blocked =
        ok (match s with | .Blocked => true | _ => false) := by
    cases s <;> rfl
  cases hg : g.next_emission.status <;>
    simp [gridStart, roce_grid_ticks, armed, hg, isBlocked]
  exact h

theorem roce_grid_counts (stop : U64) (g : FlowGeneratorState) (r : RoceGenerator)
    (c : SenderConfig) (hi : c.pacingIntervalNs = r.pacer.pacing_interval_ns.val)
    (hp : 0 < c.pacingIntervalNs) :
    ∃ n, roce_grid_ticks stop g r = ok n ∧
      match gridStart g r with
      | none => n.val = 0
      | some start => countsGrid c start.val stop.val n.val := by
  obtain ⟨n, hn, vn⟩ := roce_grid_ticks_refines stop g r
  refine ⟨n, hn, ?_⟩
  cases h : gridStart g r <;> rw [h] at vn
  · exact vn
  · rw [vn, ← hi]
    exact counted _ _ _ hp

end RoceProof
