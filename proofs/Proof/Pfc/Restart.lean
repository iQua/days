import Proof.Pfc.Control
import LeanGuard.Days.Roce.Semantics

namespace PfcControl

open LeanGuard.Days

/-- Among grid points, exactly those strictly after the control arrival
are at least as late as the restart. This includes future anchors. -/
theorem restart_le_grid_iff (q : Parked) (now stop k : Nat) (positive : 0 < q.interval) :
    (q.restart now stop).tick ≤ q.anchor + k * q.interval ↔ now < q.anchor + k * q.interval := by
  simp only [Parked.restart]
  rw [Nat.add_le_add_iff_left, Nat.mul_le_mul_right_iff positive, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul positive, Nat.succ_mul]
  omega

theorem restart_later (q : Parked) (now stop : Nat) (positive : 0 < q.interval) :
    now < (q.restart now stop).tick :=
  (restart_le_grid_iff q now stop _ positive).mp (Nat.le_refl _)

/-- The restart is the least tick on the sender's grid strictly after arrival. -/
theorem restart_grid (q : Parked) (now stop : Nat) (config : Roce.SenderConfig)
    (interval : config.pacingIntervalNs = q.interval) (positive : 0 < q.interval) :
    now < (q.restart now stop).tick ∧
    Roce.onGrid config q.anchor (q.restart now stop).tick = true ∧
    ∀ t, Roce.onGrid config q.anchor t = true → now < t → (q.restart now stop).tick ≤ t := by
  refine ⟨restart_later q now stop positive, ?_, ?_⟩
  · simp [Roce.onGrid, Parked.restart, interval]
  · intro t grid later
    simp only [Roce.onGrid, interval, Bool.and_eq_true, decide_eq_true_eq] at grid
    have multiple := Nat.mod_add_div (t - q.anchor) q.interval
    rw [grid.2, Nat.zero_add, Nat.mul_comm] at multiple
    have least := restart_le_grid_iff q now stop ((t - q.anchor) / q.interval) positive
    rw [multiple] at least
    omega

theorem restart_time (q : Parked) (now stop : Nat) (config : Roce.SenderConfig)
    (interval : config.pacingIntervalNs = q.interval) (positive : 0 < q.interval) :
    (q.restart now stop).tick = Roce.restartTime config q.anchor now := by
  simp only [Parked.restart, Roce.restartTime, interval]
  split
  · rw [Nat.sub_eq_zero_of_le (by omega : now + 1 ≤ q.anchor), Nat.zero_add,
      Nat.div_eq_of_lt (by omega : q.interval - 1 < q.interval), Nat.zero_mul, Nat.add_zero]
  · rw [show now + 1 - q.anchor + (q.interval - 1) = now - q.anchor + q.interval by omega,
      Nat.add_div_right _ positive]

/-- The sender's stop query names the tick even if it is beyond the stop.
Only the pacer, next tick and status change. In particular a release
preserves the current grid anchor, credit, deadline and send frontiers. -/
theorem restart_sender (q : Parked) (now stop rate : Nat) (config : Roce.SenderConfig)
    (s : Roce.SenderState) (anchor : s.gridAnchorNs = q.anchor)
    (interval : config.pacingIntervalNs = q.interval) (positive : 0 < q.interval)
    (parked : s.pacer = .parked) (pending : s.nextPsn < config.totalBytes)
    (unfinished : s.sndUna < config.totalBytes) :
    let r := q.restart now stop
    (r.armed = true ↔ r.tick ≤ stop) ∧
    Roce.onResume config rate now r.armed s =
      { state := { s with
          pacer := if r.armed then .armed else .stopped
          nextTickNs := some r.tick
          status := if r.armed then Roce.armedStatus config rate s else .stopped }
        emission := none
        stopQuery := some r.tick } := by
  refine ⟨by simp [Parked.restart], ?_⟩
  have tick : Roce.restartTime config s.gridAnchorNs now = (q.restart now stop).tick := by
    rw [anchor, restart_time q now stop config interval positive]
  cases (q.restart now stop).armed <;>
    simp [Roce.onResume, Roce.restart, Roce.settle, parked, Nat.not_le.mpr pending,
      Nat.not_le.mpr unfinished, tick] <;> rfl

theorem step_switch (p : Port) (f : Frame) :
    (step .switch p f).owner = .switch ∧ (step .switch p f).resumes = [] :=
  ⟨rfl, rfl⟩

/-- The two outputs partition the entire inventory, including multiplicities. -/
theorem step_partition (stop : Nat) (pairs : List Parked) (p : Port) (f : Frame) :
    let s := step (.host stop pairs) p f
    ∃ kept, s.owner = .host stop kept ∧
      (s.resumes.map Restart.pair, kept) =
        pairs.partition (fun q => released p f && q.priority == f.header.priority) := by
  refine ⟨_, rfl, ?_⟩
  simp [step, restartPairs, Function.comp_def, Parked.restart]

theorem step_resume_iff (stop : Nat) (pairs : List Parked) (p : Port) (f : Frame) (r : Restart) :
    r ∈ (step (.host stop pairs) p f).resumes ↔
      r.pair ∈ pairs ∧ released p f ∧ r.pair.priority = f.header.priority ∧
      r = r.pair.restart f.now stop := by
  simp only [step, restartPairs, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, ⟨mem, release, priority⟩, rfl⟩
    exact ⟨mem, release, priority, rfl⟩
  · rintro ⟨mem, release, priority, eq⟩
    exact ⟨r.pair, ⟨mem, release, priority⟩, eq.symm⟩

/-- Both the remaining inventory and the sender rows stay in strict flow
order. Restricting those rows to armed timers preserves that order too. -/
theorem step_order (owner : Owner) (p : Port) (f : Frame)
    (sorted : ∀ stop pairs, owner = .host stop pairs → pairs.Pairwise (fun x y => x.flow < y.flow)) :
    let s := step owner p f
    (∀ stop pairs, s.owner = .host stop pairs → pairs.Pairwise (fun x y => x.flow < y.flow)) ∧
    s.resumes.Pairwise (fun x y => x.pair.flow < y.pair.flow) ∧
    (s.resumes.filter Restart.armed).Pairwise (fun x y => x.pair.flow < y.pair.flow) := by
  cases owner with
  | switch => simp [step, restartPairs]
  | host stop pairs =>
    have ordered := sorted stop pairs rfl
    have rows : (step (.host stop pairs) p f).resumes.Pairwise
        (fun x y => x.pair.flow < y.pair.flow) := by
      simp only [step, restartPairs, List.pairwise_map]
      exact ordered.filter _
    refine ⟨?_, rows, rows.filter _⟩
    intro next kept eq
    simp only [step, restartPairs, Owner.host.injEq] at eq
    rw [← eq.2]
    exact ordered.filter _

end PfcControl
