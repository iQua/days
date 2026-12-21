import Proof.Roce.Window
import Proof.Dcqcn.Bridge

namespace RoceProof

open PfcControl.Grid (senderConfig pacer machineWindow window_all limit)

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
open LeanGuard.Days LeanGuard.Days.Roce

private theorem sat_sub (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

theorem rate_floor_refines (c : dcqcn.DcqcnControllerConfig) :
    ∃ f, dcqcn.dcqcn_rate_floor_bps c.minimum_rate_bps = ok f ∧
      f.val = Dcqcn.rateFloor (DcqcnProof.cfg c) := by
  let x := core.num.U64.saturating_sub c.minimum_rate_bps 1#u64
  have hx : x.val = c.minimum_rate_bps.val - 1 := sat_sub _ _
  obtain ⟨n, hn, vn⟩ := success (U64.div_spec x (y := 2#u64) (by decide))
  change n.val = x.val / 2 at vn
  obtain ⟨f, he, ve⟩ := success (U64.mul_spec (x := 2#u64) (y := n) (by
    have := U64.le_max x
    rw [U64.max_eq]
    change 2 * n.val ≤ _
    omega))
  refine ⟨f, ?_, ?_⟩
  · simp only [dcqcn.dcqcn_rate_floor_bps, lift, bind_ok, hn, he, x]
  · rw [ve, vn, hx]; rfl

/-- Capacity is counted at packet starts. The last packet may cross the window. -/
def groupFits (mtu count : Nat) (limit : Option Nat) : Bool :=
  limit.all (fun w => count ≤ w ⌈/⌉ mtu)

theorem group_fits_iff (c : SenderConfig) (rate count : Nat) (s : SenderState)
    (hm : 0 < c.mtuBytes) :
    groupFits c.mtuBytes count (window c rate) = true ↔
      ∀ i < count, windowBound c rate
        {s with nextPsn := s.sndUna + c.mtuBytes * i} = false := by
  unfold groupFits windowBound
  cases window c rate with
  | none => simp
  | some w =>
    simp only [Option.all_some, Option.any_some, decide_eq_true_eq, decide_eq_false_iff_not,
      Nat.add_sub_cancel_left, ge_iff_le, ← ceilDiv_le_iff_le_mul hm]
    constructor
    · intro h i hi
      omega
    · intro h
      by_contra hn
      exact h _ (Nat.lt_of_not_ge hn) (Nat.le_refl _)

/-- Natural-number formulation of the static admission test. LeanGuard has
    the window and rate-floor definitions, but no stand-alone cadence validator. -/
def cadenceCheck (c : SenderConfig) (cadence : Nat) (initial floor : Option Nat) : Bool :=
  if cadence = 1 then true
  else if c.rtoNs ≠ 0 then true
  else match initial with
  | none => true
  | some w =>
    let packets := c.totalBytes ⌈/⌉ c.mtuBytes
    if w ⌈/⌉ c.mtuBytes < min cadence packets then false
    else if c.variableWindow then
      if packets ≤ cadence then true
      else groupFits c.mtuBytes (min cadence (packets - cadence)) floor
    else true

def cadenceDefined (r : RoceGenerator) (cadence : U64) : Prop :=
  cadence.val ≠ 1 → r.rto_ns.val = 0 → r.window_bytes.val ≠ 0 → r.pacer.mtu_bytes.val ≠ 0

private theorem later_group (mtu cadence packets : U64) (o : Option U64) (hm : mtu.val ≠ 0) :
    core.option.Option.is_none_or can_reach_acks.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      o (mtu, cadence, packets) =
      ok (groupFits mtu.val (min cadence.val (packets.val - cadence.val)) (o.map UScalar.val)) := by
  cases o with
  | none => rfl
  | some w =>
    obtain ⟨size, he, ve⟩ := success (core.num.U64.div_ceil.spec w mtu hm)
    simp [core.option.Option.is_none_or,
      can_reach_acks.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      he, ve, sat_sub, core.cmp.impls.OrdU64.min_val, lift, groupFits]

theorem can_reach_acks_all (r : RoceGenerator) (cadence : U64) (h : cadenceDefined r cadence) :
    can_reach_acks r cadence = ok (cadenceCheck (senderConfig r) cadence.val
      (machineWindow (senderConfig r) r.controller.config.initial_rate_bps.val)
      (machineWindow (senderConfig r) (Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config)))) := by
  obtain ⟨initial, hi, vi⟩ := window_all r r.controller.config.initial_rate_bps
  simp only [can_reach_acks, cadenceCheck, UScalar.eq_equiv, show (1#u64).val = 1 by rfl,
    show (senderConfig r).rtoNs = r.rto_ns.val by rfl, hi, bind_ok, ← vi]
  by_cases one : cadence.val = 1
  · simp [one]
  by_cases rto : r.rto_ns.val = 0
  · simp [one, rto]
    cases initial with
    | none => rfl
    | some w =>
      have enabled : r.window_bytes.val ≠ 0 := by
        intro hz
        simp [machineWindow, senderConfig, hz] at vi
      have hm := h one rto enabled
      obtain ⟨packets, ht, vt⟩ := success
        (core.num.U64.div_ceil.spec r.pacer.total_bytes r.pacer.mtu_bytes hm)
      obtain ⟨size, hs, vs⟩ := success (core.num.U64.div_ceil.spec w r.pacer.mtu_bytes hm)
      obtain ⟨floor, hf, vf⟩ := rate_floor_refines r.controller.config
      obtain ⟨o, ho, vo⟩ := window_all r floor
      rw [vf] at vo
      rw [← vo]
      simp [ht, hs, hf, ho, later_group _ _ packets o hm, lift, branch,
        core.cmp.impls.OrdU64.min_val, vt, vs, senderConfig]
      rfl
  · simp [one, rto]

theorem cadence_division_zero (r : RoceGenerator) (cadence : U64)
    (h : ¬cadenceDefined r cadence) : can_reach_acks r cadence = fail .divisionByZero := by
  have h1 : cadence.val ≠ 1 := fun he => h (fun hn => (hn he).elim)
  have hz : r.rto_ns.val = 0 := by
    by_contra hn
    exact h (fun _ he => (hn he).elim)
  have hw : r.window_bytes.val ≠ 0 := fun he => h (fun _ _ hn => (hn he).elim)
  have hm : r.pacer.mtu_bytes.val = 0 := by
    by_contra hn
    exact h (fun _ _ _ => hn)
  obtain ⟨initial, hi, vi⟩ := window_all r r.controller.config.initial_rate_bps
  have hd : core.num.U64.div_ceil r.pacer.total_bytes r.pacer.mtu_bytes =
      fail .divisionByZero := UScalar.div_ceil_zero _ _ hm
  cases initial with
  | none =>
    by_cases hv : r.variable_window = true <;> simp [machineWindow, senderConfig, hw, hv] at vi
  | some w => simp [can_reach_acks, h1, hz, hi, hd]

theorem can_reach_acks_refines (r : RoceGenerator) (cadence : U64) (h : cadenceDefined r cadence)
    (hi : scales (senderConfig r) r.controller.config.initial_rate_bps.val)
    (hf : scales (senderConfig r) (Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config))) :
    can_reach_acks r cadence = ok (cadenceCheck (senderConfig r) cadence.val
      (window (senderConfig r) r.controller.config.initial_rate_bps.val)
      (window (senderConfig r) (Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config)))) := by
  rw [can_reach_acks_all r cadence h, (window_agrees_iff _ _).mpr hi,
    (window_agrees_iff _ _).mpr hf]

private theorem cadence_groups (c : SenderConfig) (cadence floor : Nat)
    (hc : cadence ≠ 1) (ht : c.rtoNs = 0) :
    let packets := c.totalBytes ⌈/⌉ c.mtuBytes
    cadenceCheck c cadence (window c c.initialRateBps) (window c floor) = true ↔
      groupFits c.mtuBytes (min cadence packets) (window c c.initialRateBps) = true ∧
      groupFits c.mtuBytes (min cadence (packets - cadence)) (window c floor) = true := by
  by_cases disabled : c.windowBytes = 0
  · simp [cadenceCheck, hc, ht, window, disabled, groupFits]
  · by_cases variableWin : c.variableWindow = true <;>
      simp [cadenceCheck, hc, ht, window, disabled, variableWin, groupFits] <;> omega

/-- Without a timeout or the one-packet shortcut, the actual validator accepts
    exactly when all packet starts in the first group and largest subsequent
    group find LeanGuard's window open at the initial and floor rates respectively. -/
theorem can_reach_acks_iff (r : RoceGenerator) (cadence : U64) (s : SenderState)
    (hc : cadence.val ≠ 1) (ht : r.rto_ns.val = 0) (hm : 0 < r.pacer.mtu_bytes.val)
    (hi : scales (senderConfig r) r.controller.config.initial_rate_bps.val)
    (hf : scales (senderConfig r) (Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config))) :
    let c := senderConfig r
    let packets := c.totalBytes ⌈/⌉ c.mtuBytes
    let floor := Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config)
    can_reach_acks r cadence = ok true ↔
      (∀ i < min cadence.val packets, windowBound c c.initialRateBps
        {s with nextPsn := s.sndUna + c.mtuBytes * i} = false) ∧
      (∀ i < min cadence.val (packets - cadence.val), windowBound c floor
        {s with nextPsn := s.sndUna + c.mtuBytes * i} = false) := by
  have hd : cadenceDefined r cadence := fun _ _ _ => Nat.ne_of_gt hm
  dsimp only
  rw [can_reach_acks_refines r cadence hd hi hf,
    ← group_fits_iff _ _ _ _ hm, ← group_fits_iff _ _ _ _ hm]
  simp only [Result.ok.injEq]
  exact cadence_groups (senderConfig r) cadence.val
    (Dcqcn.rateFloor (DcqcnProof.cfg r.controller.config)) hc ht


private theorem cadence_spec (c : SenderConfig) (every minimum : Nat) :
    cadenceCheck c every (window c c.initialRateBps) (window c (2 * ((minimum - 1) / 2))) =
      RoceSpec.cadence c minimum every := by
  by_cases one : every = 1
  · simp [one, cadenceCheck, RoceSpec.cadence]
  by_cases rto : c.rtoNs = 0
  · by_cases off : c.windowBytes = 0
    · simp [one, rto, cadenceCheck, RoceSpec.cadence, window, off, RoceSpec.enough]
    cases variableWin : c.variableWindow <;>
      simp [cadenceCheck, one, rto, RoceSpec.cadence, window, off, variableWin, groupFits,
        RoceSpec.enough, RoceSpec.packets, Nat.ceilDiv_eq_add_pred_div] <;>
      apply Bool.eq_iff_iff.mpr <;> simp
    grind
  · simp [one, rto, cadenceCheck, RoceSpec.cadence]

theorem cadence_refines (r : RoceGenerator) (every : U64)
    (mtu : 0 < r.pacer.mtu_bytes.val)
    (bounds : r.controller.config.minimum_rate_bps.val ≤ r.controller.config.initial_rate_bps.val ∧
      r.controller.config.initial_rate_bps.val ≤ r.controller.config.maximum_rate_bps.val) :
    can_reach_acks r every =
      ok (RoceSpec.cadence (senderConfig r) r.controller.config.minimum_rate_bps.val every.val) := by
  obtain ⟨floor, _, vf⟩ := rate_floor_refines r.controller.config
  have low : floor.val ≤ r.controller.config.maximum_rate_bps.val := by
    rw [vf, Dcqcn.rateFloor, DcqcnProof.cfg]
    dsimp only
    omega
  have hf := scales_of_rate_le r floor low
  rw [vf] at hf
  rw [can_reach_acks_refines r every (fun _ _ _ => Nat.ne_of_gt mtu)
      (scales_of_rate_le r _ bounds.2) hf, ← cadence_spec]
  rfl

end RoceProof
