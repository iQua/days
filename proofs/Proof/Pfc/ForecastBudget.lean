import Proof.Pfc.ForecastHistory
import Proof.Pfc.ForecastWork

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.image RustTime.validate RustTime.validate.pfc.forecast

/-- Number of remaining attempts of priority `p` in an ordinary route
inventory. Every arrival or retry may spend one such occurrence. -/
def occasions : List Traffic → Nat → Nat
  | [], _ => 0
  | e :: tail, p => (if e.priority = p then e.packets else 0) + occasions tail p

theorem touches_iff (rows : List Traffic) (p : Nat) :
    touches rows p ↔ occasions rows p ≠ 0 := by
  induction rows with
  | nil => simp [occasions]
  | cons e tail ih =>
    rw [← List.singleton_append, touches_append, ih, List.singleton_append]
    by_cases same : e.priority = p <;> simp [touches, occasions, same]
    omega

private theorem split_sum (ps : List Nat) (f g : Nat → Nat) :
    (ps.map (fun p => f p + g p)).sum = (ps.map f).sum + (ps.map g).sum := by
  induction ps <;> simp [*]
  omega

private theorem single (k n : Nat) (ps : List Nat) (unique : ps.Nodup) :
    (ps.map (fun p => if k = p then n else 0)).sum ≤ n := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp unique
    by_cases same : k = p
    · subst p
      have zero : tail.map (fun q => if k = q then n else 0) = tail.map (fun _ => 0) := by
        apply List.map_congr_left
        intro q member
        exact ite_eq_right (fun same : k = q => absent (same.symm ▸ member))
      simp [zero]
    · simpa [same] using ih rest

private def admitted (x : Admission.Counters) (rows : List Traffic) (p : Nat) : Nat :=
  if enabled x p then occasions rows p else 0

private theorem aggregate (x : Admission.Counters) (rows : List Traffic) (ps : List Nat)
    (unique : ps.Nodup) : (ps.map (admitted x rows)).sum ≤ charge x rows := by
  induction rows with
  | nil =>
    have empty : admitted x [] = fun _ => 0 := by funext p; simp [admitted, occasions]
    simp [empty]
  | cons e tail ih =>
    have step : admitted x (e :: tail) = fun p =>
        (if e.priority = p then e.monitored (enabled x) else 0) + admitted x tail p := by
      funext p
      by_cases same : e.priority = p
      · subst p
        cases on : enabled x e.priority <;> simp [admitted, occasions, on, Traffic.monitored]
      · simp [admitted, occasions, same]
    rw [step, split_sum, charge_cons]
    exact Nat.add_le_add (single _ _ ps unique) ih

private theorem sum_edges {m : PfcIngressState} {rows : List Traffic} {signals : Nat → Nat}
    {ps : List Nat}
    (cost : ∀ p ∈ ps, signals p ≤ 2 * admitted m.xoff_threshold_bytes rows p +
      (if carried m p then 1 else 0)) :
    (ps.map signals).sum ≤ 2 * (ps.map (admitted m.xoff_threshold_bytes rows)).sum +
      (ps.filter (carried m)).length := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    have rest := ih (fun q mem => cost _ (.tail _ mem))
    have first := cost p (.head _)
    cases state : carried m p <;> simp [state] at first ⊢ <;> omega

/-- Histories of actual successful threshold operations. The only
traffic premise is an ordinary count bound per priority. It need not
predict drops, interleaving, service order or control requests. -/
structure Executions (m : PfcIngressState) (rows : List Traffic) where
  arrivals : Nat → Nat
  signals : Nat → Nat
  steps : ∀ p, p < 8 → History (Admission.monitors m p) (arrivals p) (signals p)
  covered : ∀ p, p < 8 → arrivals p ≤ occasions rows p

variable {m : PfcIngressState} {traffic : List Traffic}

private theorem class_cost (h : Executions m traffic) (p : Nat) (hp : p < 8)
    (valid : Threshold.Valid (Admission.monitors m p)) :
    h.signals p ≤ 2 * admitted m.xoff_threshold_bytes traffic p +
      (if carried m p then 1 else 0) := by
  have cost := (h.steps p hp).spent valid
  change h.signals p ≤ if Admission.word m.xoff_threshold_bytes p = 0 then 0 else
    2 * h.arrivals p + (flag m.pause_asserted p).toNat at cost
  have limit := h.covered p hp
  by_cases off : Admission.word m.xoff_threshold_bytes p = 0
  · simpa [admitted, carried, enabled, off] using cost
  · cases held : flag m.pause_asserted p <;>
      simp [admitted, carried, enabled, off, held] at cost ⊢ <;> omega

theorem inactive_quiet (h : Executions m traffic) (p : Nat) (hp : p < 8)
    (valid : Threshold.Valid (Admission.monitors m p))
    (off : active (enabled m.xoff_threshold_bytes) (flag m.pause_asserted) traffic p = false) :
    h.signals p = 0 := by
  have idle := mt (active_iff m traffic p).mpr (Bool.eq_false_iff.mp off)
  rw [touches_iff] at idle
  have none := (not_or.mp idle).1
  have cost := class_cost h p hp valid
  rw [ite_eq_right none, Nat.add_zero] at cost
  by_cases on : enabled m.xoff_threshold_bytes p
  · have empty := not_ne_iff.mp (fun neq => idle (.inr ⟨on, neq⟩))
    simp [admitted, empty] at cost
    exact cost
  · simpa [admitted, on] using cost

theorem within_budget (h : Executions m traffic)
    (valid : ∀ p, p < 8 → Threshold.Valid (Admission.monitors m p)) :
    ((List.range 8).map h.signals).sum ≤ required m traffic := by
  have all := sum_edges (m := m) (rows := traffic) (signals := h.signals) (ps := List.range 8)
    (fun p mem => class_cost h p (List.mem_range.mp mem) (valid p (List.mem_range.mp mem)))
  have bound := aggregate m.xoff_threshold_bytes traffic (List.range 8) (List.nodup_range)
  rw [required_eq]
  omega

/-- Combine the shipped `future_work` pass and every finite execution.
An inactive bit suffices to skip imported-order testing for that class,
even in the presence of arbitrary drains and imported assignments. -/
theorem work_sound {R F G S : Type} {next : Packets R} {row : Flows F} {group : Groups G R}
    {index : Positions S} {flows : F} {groups : G} {ctx : S} {v : Motion}
    {data replies : Slice Usize} {owner ownerOut : U64} {lane out : ControlWork}
    (reads : Reads next row group index flows groups ctx v)
    (run : work next row group index m owner lane (data, replies) flows groups ctx =
      ok (.Ok (), ownerOut, out))
    (valid : ∀ p, p < 8 → Threshold.Valid (Admission.monitors m p))
    (h : Executions m (v.traffic m.controlled_link data.val replies.val)) :
    let total := ((List.range 8).map h.signals).sum
    owner.val + total ≤ ownerOut.val ∧ lane.frames.val + total ≤ out.frames.val ∧
      ∀ p, p < 8 → (flag out.active p = false → h.signals p = 0) := by
  obtain ⟨byNode, byLane, flags⟩ := work_exact reads run
  have bound := within_budget h valid
  refine ⟨by rw [byNode]; omega, by rw [byLane]; omega, ?_⟩
  intro p hp clear
  exact inactive_quiet h p hp (valid p hp)
    (Bool.eq_false_iff.mpr (fun on => Bool.eq_false_iff.mp clear ((flags p hp).mpr (.inr on))))

end PfcControl.Validated.Forecast
