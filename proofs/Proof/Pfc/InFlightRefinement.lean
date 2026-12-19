import Proof.Pfc.InFlightOrder
import Proof.Pfc.ThresholdView
import Proof.Time.Channel

namespace PfcControl.InFlight

open Aeneas Aeneas.Std Result RustTime.validate.control
open DaysExecutor TimeProof
open LeanGuard.Days.LinkReplay (Monitor)

private theorem difference (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  have := U64.le_max a
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The maximum whole bytes available by t and the time to serialize
the remaining bytes give the same bound. -/
private theorem enough (lane : Lane) (t n : Nat) (positive : 0 < n)
    (rate : 0 < lane.controlled.rateBps) :
    n ≤ lineBytes lane t ↔ linkArrivalTimeNs lane.controlled lane.portFree n ≤ t := by
  have lower : 0 < serializationTimeNs n lane.controlled.rateBps := by
    have h := (ceil_le (8 * n * 1000000000) _ 0 rate).not
    simp only [Nat.zero_mul, not_le] at h
    exact h.mpr (by omega)
  simp only [lineBytes, Nat.le_div_iff_mul_le (show 0 < 8000000000 by decide)]
  rw [Nat.mul_comm lane.controlled.rateBps,
    show n * 8000000000 = 8 * n * 1000000000 by rw [Nat.mul_comm 8, Nat.mul_assoc],
    ← ceil_le _ _ _ rate]
  unfold linkArrivalTimeNs linkDelayNs
  unfold serializationTimeNs at *
  omega

private theorem fill (deadline n : U64) (link : RustTime.image.LinkDescriptor)
    (down up : U64) (lane : Lane) (wire : lane.controlled = TimeProof.link link)
    (start : lane.portFree = up.val) (rate : 0 < link.rate_bps.val) (live : 0 < deadline.val) :
    Window.ordered ⟨deadline, some n⟩ link down up =
      ok (decide (lineBytes lane (deadline.val - 1) < n.val)) := by
  simp only [Window.ordered, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  split
  · rename_i zero
    simp [zero]
  rename_i nz
  have h := (enough lane (deadline.val - 1) n.val (Nat.pos_of_ne_zero nz)
    (by rw [wire]; exact rate)).not
  rw [wire, start] at h
  simp only [not_le] at h
  have bound := U64.le_max deadline
  have run := arrival_time_ns_refines link up n
  unfold Refines at run
  rw [ite_eq_right (show (TimeProof.link link).rateBps ≠ 0 from Nat.ne_of_gt rate)] at run
  split at run
  · simp only [run, bind_ok, ok.injEq]
    rw [eq_comm, decide_eq_true_eq, h]
    simp only [U64.max_eq] at *
    unfold linkArrivalTimeNs linkDelayNs
    omega
  split at run
  · simp only [run, bind_ok, ok.injEq]
    rw [eq_comm, decide_eq_true_eq, h]
    simp only [U64.max_eq] at *
    omega
  obtain ⟨time, run, time_eq⟩ := run
  simp only [run, bind_ok, ok.injEq, UScalar.le_equiv, decide_eq_decide, h]
  omega

def wireView (xs : List (U64 × U64)) : Wire := xs.map (fun p => (p.1.val, p.2.val))

/-- Fold the actual validator updates for one (controller, link, class).
No order restriction is needed on the corresponding wire packets. -/
private theorem pass (xs : List (U64 × U64)) (w : Window) (live : 0 < w.before_ns.val) :
    ∃ v, xs.foldlM (fun s p => Window.arrival s p.1 p.2) w = ok v ∧
      v.before_ns = w.before_ns ∧
      v.missing.map UScalar.val = w.missing.map
        (fun n => n.val - arrivingBy (wireView xs) (w.before_ns.val - 1)) := by
  induction xs generalizing w with
  | nil =>
    exact ⟨w, rfl, rfl, by simp [wireView, arrivingBy]⟩
  | cons x xs ih =>
    have bytes : arrivingBy (wireView (x :: xs)) (w.before_ns.val - 1) =
        (if x.1.val < w.before_ns.val then x.2.val else 0) +
          arrivingBy (wireView xs) (w.before_ns.val - 1) := by
      by_cases early : x.1.val < w.before_ns.val
      · simp [wireView, arrivingBy, early, show x.1.val ≤ w.before_ns.val - 1 by omega]
      · simp [wireView, arrivingBy, early, show ¬x.1.val ≤ w.before_ns.val - 1 by omega]
    rw [bytes, List.foldlM_cons, Window.arrival]
    cases pending : w.missing with
    | none =>
      obtain ⟨v, run, time, missing⟩ := ih w live
      simp only [pending, bind_tc_ok, run, Option.map_none] at missing ⊢
      exact ⟨v, rfl, time, missing⟩
    | some n =>
      simp only [UScalar.lt_equiv, Option.map_some]
      split
      · let v := { w with missing := some (core.num.U64.saturating_sub n x.2) }
        obtain ⟨after, run, time, missing⟩ := ih v live
        refine ⟨after, ?_, time, ?_⟩
        · simpa only [v, lift, bind_ok, bind_tc_ok] using run
        · simpa only [v, difference, Option.map_some, Nat.sub_sub] using missing
      · obtain ⟨v, run, time, missing⟩ := ih w live
        refine ⟨v, ?_, time, ?_⟩
        · simpa only [bind_tc_ok] using run
        · simpa only [pending, Option.map_some, Nat.zero_add] using missing

/-- One active priority of one lane. The owner provides the busy times
at the cut and all of the routed arrivals of this class on this ingress. -/
def checked (first last delay : U64) (asserted : Bool) (xoff occupancy : U64)
    (controlled : RustTime.image.LinkDescriptor) (down up : U64)
    (xs : List (U64 × U64)) : Result Bool := do
  let initial ← Window.new first last delay asserted xoff occupancy
  match initial with
  | none => ok true
  | some w =>
    let v ← xs.foldlM (fun s p => Window.arrival s p.1 p.2) w
    Window.ordered v controlled down up

def laneView (first last delay : U64) (asserted : Bool)
    (controlled : RustTime.image.LinkDescriptor) (down up : U64) : Lane :=
  ⟨TimeProof.link controlled, delay.val, last.val, first.val,
    if asserted then down.val else up.val⟩

/-- The extracted window makes the exact natural-number decision. This
also covers empty, zero-byte and overflowing serialization calculations. -/
theorem checked_refines (first last delay xoff occupancy : U64)
    (controlled : RustTime.image.LinkDescriptor) (down up : U64)
    (xs : List (U64 × U64)) (m : Monitor)
    (x : m.xoff = xoff.val) (o : m.occupancy = occupancy.val)
    (rate : 0 < controlled.rate_bps.val) :
    checked first last delay m.asserted xoff occupancy controlled down up xs =
      ok (accepts (laneView first last delay m.asserted controlled down up) m (wireView xs)) := by
  simp only [checked, Window.new, lift, bind_ok, UScalar.le_equiv, difference]
  split
  · rename_i short
    by_cases h : last.val ≤ delay.val
    · simp [accepts, laneView, h]
    have late : ¬ first.val ≤ last.val - delay.val - 1 := by omega
    simp [accepts, possible, laneView, late]
  rename_i long
  let d := core.num.U64.saturating_sub last delay
  have cutoff : d.val = last.val - delay.val := difference last delay
  have live : 0 < d.val := by omega
  have early : first.val ≤ last.val - delay.val - 1 := by omega
  have strict : ¬ last.val ≤ delay.val := by omega
  cases h : m.asserted with
  | true =>
    obtain ⟨⟨u, missing⟩, run, time, rem⟩ := pass xs ⟨d, none⟩ live
    change u = d at time
    subst u
    cases missing with
    | some => simp at rem
    | none =>
      unfold d at run
      simp [run, Window.ordered, difference, accepts, possible, laneView, strict, early, h]
      omega
  | false =>
    let n := core.num.U64.saturating_sub xoff occupancy
    obtain ⟨⟨u, missing⟩, run, time, rem⟩ := pass xs ⟨d, some n⟩ live
    change u = d at time
    subst u
    cases missing with
    | none => simp at rem
    | some k =>
      let lane := laneView first last delay false controlled down up
      have finish := fill d k controlled down up lane rfl rfl rate live
      simp only [n, Option.map_some, Option.some.injEq, difference, cutoff] at rem
      unfold n d at run
      unfold d at finish
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, run, finish, ok.injEq]
      simp [lane, accepts, possible, laneView, strict, early, h, difference]
      omega

/-- Apply the check to the very class read at ingress admission and at
both threshold transitions. -/
def checkClass (first last delay : U64) (i : RustTime.image.PfcIngressState)
    (p : Usize) (bound : p.val < 8) (controlled : RustTime.image.LinkDescriptor)
    (down up : U64) (xs : List (U64 × U64)) : Result Bool :=
  checked first last delay (i.pause_asserted.val[p.val]'(by simpa using bound))
    (i.xoff_threshold_bytes.val[p.val]'(by simpa using bound))
    (i.occupancy_bytes.val[p.val]'(by simpa using bound)) controlled down up xs

theorem checkClass_iff (first last delay : U64) (i : RustTime.image.PfcIngressState)
    (p : Usize) (bound : p.val < 8) (controlled : RustTime.image.LinkDescriptor)
    (down up : U64) (xs : List (U64 × U64)) (rate : 0 < controlled.rate_bps.val) :
    let m := Threshold.monitor i p bound
    checkClass first last delay i p bound controlled down up xs = ok true ↔
      Ordered (laneView first last delay m.asserted controlled down up) m (wireView xs) := by
  intro m
  have run := checked_refines first last delay
    (i.xoff_threshold_bytes.val[p.val]'(by simpa using bound))
    (i.occupancy_bytes.val[p.val]'(by simpa using bound)) controlled down up xs m rfl rfl rate
  unfold checkClass
  change checked _ _ _ m.asserted _ _ _ _ _ _ = ok true ↔ _
  rw [run, ok.injEq, accepts_iff_ordered]

end PfcControl.InFlight
