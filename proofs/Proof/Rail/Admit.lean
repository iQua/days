import Proof.Rail.Fabric
import Mathlib.Algebra.Order.Floor.Div

/-! Rail admission: every configuration is refused for the first failing check, or yields the
specified fabric. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

/-- The specification's view of a configuration. -/
def cfg (c : topos.config.SpectrumXConfig) (token : Bool) : Config :=
  ⟨c.gpus.val, c.gpus_per_server.val, c.nics_per_asw.val, c.psws.val, c.nic_rate_bps.val,
    c.uplink_rate_bps.val, c.nvlink_rate_bps.val, c.link_delay_ns.val, c.nvlink_delay_ns.val,
    token⟩

section
variable (c : topos.config.SpectrumXConfig) (t : Bool)
@[simp] theorem cfg_gpus : (cfg c t).gpus = c.gpus.val := rfl
@[simp] theorem cfg_perServer : (cfg c t).perServer = c.gpus_per_server.val := rfl
@[simp] theorem cfg_nicsPerAsw : (cfg c t).nicsPerAsw = c.nics_per_asw.val := rfl
@[simp] theorem cfg_psws : (cfg c t).psws = c.psws.val := rfl
@[simp] theorem cfg_token : (cfg c t).token = t := rfl
@[simp] theorem fabric_gpus : (cfg c t).fabric.gpus = c.gpus.val := rfl
@[simp] theorem fabric_perServer : (cfg c t).fabric.perServer = c.gpus_per_server.val := rfl
@[simp] theorem fabric_nicsPerAsw : (cfg c t).fabric.nicsPerAsw = c.nics_per_asw.val := rfl
@[simp] theorem fabric_psws : (cfg c t).fabric.psws = c.psws.val := rfl
end

def count : topos.rail.RailCount → Count
  | .Gpus => .gpus
  | .GpusPerServer => .perServer
  | .NicsPerAsw => .nicsPerAsw
  | .Psws => .psws
  | .Segment => .segment
  | .Asws => .asws
  | .Nodes => .nodes
  | .Cables => .cables

def refusal : topos.rail.RailRefusal → Refusal
  | .Zero i => .zero i.val
  | .Token => .token
  | .Servers => .servers
  | .Ragged s => .ragged s.val
  | .Overflow k => .overflow (count k)

/-- The admitted profile is the specified fabric, and it keeps the configured rates and delays. -/
def Built (c : topos.config.SpectrumXConfig) (p : topos.rail.RailProfile) (f : Fabric) : Prop :=
  Admitted p f ∧ p.nic_rate_bps = c.nic_rate_bps ∧ p.uplink_rate_bps = c.uplink_rate_bps ∧
    p.nvlink_rate_bps = c.nvlink_rate_bps ∧ p.link_delay_ns = c.link_delay_ns ∧
    p.nvlink_delay_ns = c.nvlink_delay_ns ∧ p.nvlink_delay_model = c.nvlink_delay_model

/-- The shipped result agrees with the specification's admission. -/
def Agrees (c : topos.config.SpectrumXConfig) (token : Bool)
    (r : core.result.Result topos.rail.RailProfile topos.rail.RailRefusal) : Prop :=
  match (cfg c token).accept, r with
  | .ok f, .Ok p => Built c p f
  | .error e, .Err e' => refusal e' = e
  | _, _ => False

/-- The nine positivity inputs, as the shipped code lays them out. -/
def positive (c : topos.config.SpectrumXConfig) : Array U64 9#usize :=
  Array.make 9#usize [c.gpus, c.gpus_per_server, c.nics_per_asw, c.psws, c.nic_rate_bps,
    c.uplink_rate_bps, c.nvlink_rate_bps, c.link_delay_ns, c.nvlink_delay_ns]

def loop (c : topos.config.SpectrumXConfig) (token : Bool) (k : Usize) :=
  topos.rail.RailProfile.admission_loop c.gpus c.gpus_per_server c.nics_per_asw c.psws
    c.nic_rate_bps c.uplink_rate_bps c.nvlink_rate_bps c.link_delay_ns c.nvlink_delay_ns
    c.nvlink_delay_model token (positive c) k

theorem positive_vals (c : topos.config.SpectrumXConfig) (token : Bool) :
    (positive c).val.map (·.val) = (cfg c token).positive := by
  simp [positive, cfg, Config.positive]

/-- The positivity scan stops at the first zero, or reaches the rest of admission. -/
private theorem scan (c : topos.config.SpectrumXConfig) (token : Bool) (k : Usize)
    (hk : k.val ≤ 9) :
    (∃ j : Usize, k.val ≤ j.val ∧ j.val < 9 ∧ (cfg c token).positive[j.val]! = 0 ∧
        (∀ i, k.val ≤ i → i < j.val → (cfg c token).positive[i]! ≠ 0) ∧
        loop c token k = ok (.Err (.Zero j))) ∨
      ((∀ i, k.val ≤ i → i < 9 → (cfg c token).positive[i]! ≠ 0) ∧
        loop c token k = loop c token 9#usize) := by
  have len : (positive c).val.length = 9 := (positive c).property
  have get : ∀ i (h : i < 9), ((positive c).val[i]'(by omega)).val = (cfg c token).positive[i]! := by
    intro i h
    rw [← positive_vals c token, getElem!_pos _ i (by simp; omega)]
    simp
  by_cases lt : k.val < 9
  · have lt' : k < Slice.len (Array.to_slice (positive c)) := by
      have : (Slice.len (Array.to_slice (positive c))).val = 9 := by
        simp [Slice.len, Array.to_slice, len]
      scalar_tac
    obtain ⟨x, hx, xv⟩ := success (Array.index_usize_spec (positive c) k (by simp; omega))
    have xval : x.val = (cfg c token).positive[k.val]! := by rw [xv]; exact get k.val lt
    by_cases z : x.val = 0
    · have z' : x = 0#u64 := UScalar.eq_of_val_eq (by simp [z])
      left
      refine ⟨k, le_refl _, lt, by rw [← xval, z], fun i h1 h2 => by omega, ?_⟩
      rw [loop, topos.rail.RailProfile.admission_loop.eq_def]
      simp only [lift, bind_ok, lt', ↓reduceIte, hx, z']
    · have nz : ¬ x = 0#u64 := fun e => z (by rw [e]; rfl)
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at k1v
      have dec : 9 - k1.val < 9 - k.val := by omega
      have step : loop c token k = loop c token k1 := by
        conv => lhs; rw [loop, topos.rail.RailProfile.admission_loop.eq_def]
        simp only [lift, bind_ok, lt', ↓reduceIte, hx, nz, hk1]
        rfl
      rcases scan c token k1 (by omega) with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
      · left
        refine ⟨j, by omega, h2, h3, fun i a b => ?_, by rw [step, h5]⟩
        by_cases e : i = k.val
        · rw [e, ← xval]; exact z
        · exact h4 i (by omega) b
      · right
        refine ⟨fun i a b => ?_, by rw [step, h2]⟩
        by_cases e : i = k.val
        · rw [e, ← xval]; exact z
        · exact h1 i (by omega) b
  · right
    have e : k = 9#usize := UScalar.eq_of_val_eq (by simp; omega)
    exact ⟨fun i a b => by omega, by rw [e]⟩
termination_by 9 - k.val
decreasing_by all_goals exact dec

/-- The checks after positivity, as `Config.checks` lists them. -/
def restChecks (c : Config) : List (Bool × Refusal) :=
  let f := c.fabric
  [(c.token, Refusal.token),
   (decide (c.gpus % c.perServer = 0), Refusal.servers),
   (decide (c.gpus < word), Refusal.overflow .gpus),
   (decide (c.perServer < word), Refusal.overflow .perServer),
   (decide (c.nicsPerAsw < word), Refusal.overflow .nicsPerAsw),
   (decide (c.psws < word), Refusal.overflow .psws),
   (decide (f.segment < word), Refusal.overflow .segment),
   (decide (c.gpus % f.segment = 0 ∨ c.gpus ≤ f.segment), Refusal.ragged f.segment),
   (decide (f.asws < word), Refusal.overflow .asws),
   (decide (c.gpus + f.servers + f.asws + c.psws < word), Refusal.overflow .nodes),
   (decide (f.asws * c.psws < word), Refusal.overflow .cables)]

theorem checks_split (c : Config) :
    c.checks = (List.range 9).map (fun i => (decide (c.positive[i]! ≠ 0), Refusal.zero i)) ++
      restChecks c := rfl

private theorem narrow_spec (v : U64) (k : topos.rail.RailCount) :
    topos.rail.narrow v k =
      ok (if v.val < word then .Ok (UScalar.cast .U32 v) else .Err (.Overflow k)) := by
  have m : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by
    simp [core.num.U32.MAX, UScalar.cast_val_eq, U32.rMax]
  by_cases h : v.val < word
  · have : ¬ v > UScalar.cast .U64 core.num.U32.MAX := by
      intro c; have := (UScalar.lt_equiv _ _).mp c; rw [m] at this; rw [word_eq] at h; omega
    simp only [topos.rail.narrow, lift, bind_ok, this, h, ↓reduceIte]
  · have : v > UScalar.cast .U64 core.num.U32.MAX := by
      apply (UScalar.lt_equiv _ _).mpr; rw [m]; rw [word_eq] at h; omega
    simp only [topos.rail.narrow, lift, bind_ok, this, h, ↓reduceIte]

private theorem residual {T : Type} (e : topos.rail.RailRefusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame topos.rail.RailRefusal) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

private theorem max64 : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by
  simp [core.num.U32.MAX, UScalar.cast_val_eq, U32.rMax]

private theorem cast32 (v : U64) (h : v.val < word) : (UScalar.cast .U32 v).val = v.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt h

private theorem cast64 (v : U32) : (UScalar.cast .U64 v).val = v.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  have := u32_lt v; rw [word_eq] at this; omega

theorem accept_rest (c : topos.config.SpectrumXConfig) (token : Bool)
    (pos : ∀ i, i < 9 → (cfg c token).positive[i]! ≠ 0) :
    (cfg c token).accept = match (restChecks (cfg c token)).find? (fun ch => !ch.1) with
      | some (_, r) => .error r
      | none => .ok (cfg c token).fabric := by
  rw [Config.accept, checks_split, List.find?_append, List.find?_map]
  have none : List.find? ((fun ch : Bool × Refusal => !ch.1) ∘
      fun i => (decide ((cfg c token).positive[i]! ≠ 0), Refusal.zero i)) (List.range 9) = none := by
    rw [List.find?_range_eq_none]
    intro i hi
    simp only [Function.comp_apply, Bool.not_not, decide_eq_true_eq]
    exact pos i hi
  rw [none]
  rfl

private theorem u64_mul_lt (a b : U32) : (UScalar.cast .U64 a).val * (UScalar.cast .U64 b).val ≤ U64.max := by
  rw [cast64, cast64, U64.max_eq]
  have ha := u32_lt a; have hb := u32_lt b; rw [word_eq] at ha hb
  have : a.val * b.val ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- After the positivity checks, the rest of admission. -/
theorem tail_agrees (c : topos.config.SpectrumXConfig) (token : Bool)
    (pos : ∀ i, i < 9 → (cfg c token).positive[i]! ≠ 0) :
    ∃ r, loop c token 9#usize = ok r ∧ Agrees c token r := by
  have g0 : c.gpus.val ≠ 0 := by simpa [cfg, Config.positive] using pos 0 (by decide)
  have g1 : c.gpus_per_server.val ≠ 0 := by simpa [cfg, Config.positive] using pos 1 (by decide)
  have g2 : c.nics_per_asw.val ≠ 0 := by simpa [cfg, Config.positive] using pos 2 (by decide)
  have g3 : c.psws.val ≠ 0 := by simpa [cfg, Config.positive] using pos 3 (by decide)
  have stop : ¬ (9#usize < Slice.len (Array.to_slice (positive c))) := by
    have : (Slice.len (Array.to_slice (positive c))).val = 9 := by
      simp [Slice.len, Array.to_slice, (positive c).property]
    scalar_tac
  rw [loop, topos.rail.RailProfile.admission_loop.eq_def]
  simp only [lift, bind_ok, stop, ↓reduceIte]
  simp only [Agrees, accept_rest c token pos]
  cases token with
  | false => exact ⟨_, rfl, by simp [restChecks, refusal]⟩
  | true =>
  simp only [↓reduceIte, core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  by_cases sv : c.gpus.val % c.gpus_per_server.val = 0
  swap
  · refine ⟨.Err .Servers, by simp [sv], ?_⟩
    simp [restChecks, refusal, sv]
  simp only [sv, beq_self_eq_true, ↓reduceIte, narrow_spec]
  by_cases w0 : c.gpus.val < word
  swap
  · refine ⟨.Err (.Overflow .Gpus), by simp [w0, branch_err, residual], ?_⟩
    simp [restChecks, refusal, count, sv, w0]
  by_cases w1 : c.gpus_per_server.val < word
  swap
  · refine ⟨.Err (.Overflow .GpusPerServer), by simp [w0, w1, branch_ok, branch_err, residual], ?_⟩
    simp [restChecks, refusal, count, sv, w0, w1]
  by_cases w2 : c.nics_per_asw.val < word
  swap
  · refine ⟨.Err (.Overflow .NicsPerAsw), by simp [w0, w1, w2, branch_ok, branch_err, residual], ?_⟩
    simp [restChecks, refusal, count, sv, w0, w1, w2]
  by_cases w3 : c.psws.val < word
  swap
  · refine ⟨.Err (.Overflow .Psws), by simp [w0, w1, w2, w3, branch_ok, branch_err, residual], ?_⟩
    simp [restChecks, refusal, count, sv, w0, w1, w2, w3]
  simp only [w0, w1, w2, w3, ↓reduceIte, bind_ok, branch_ok]
  let g := UScalar.cast .U32 c.gpus
  let ps := UScalar.cast .U32 c.gpus_per_server
  let ns := UScalar.cast .U32 c.nics_per_asw
  let qs := UScalar.cast .U32 c.psws
  have gv : g.val = c.gpus.val := cast32 _ w0
  have psv : ps.val = c.gpus_per_server.val := cast32 _ w1
  have nsv : ns.val = c.nics_per_asw.val := cast32 _ w2
  have qsv : qs.val = c.psws.val := cast32 _ w3
  have hm := U32.checked_mul_bv_spec ps ns
  revert hm
  cases hmul : U32.checked_mul ps ns with
  | none =>
    intro hm
    rw [U32.max_eq, psv, nsv] at hm
    refine ⟨.Err (.Overflow .Segment), by simp [ps, ns] at hmul ⊢, ?_⟩
    have ws : ¬ c.gpus_per_server.val * c.nics_per_asw.val < word := by rw [word_eq]; omega
    simp [restChecks, cfg, refusal, count, sv, w0, w1, w2, w3, Config.fabric, Fabric.segment, ws]
  | some seg =>
  intro hm
  obtain ⟨_, segv, _⟩ := hm
  rw [psv, nsv] at segv
  have segp : 0 < seg.val := by rw [segv]; exact Nat.mul_pos (by omega) (by omega)
  have ws : c.gpus_per_server.val * c.nics_per_asw.val < word := by rw [← segv]; exact u32_lt seg
  simp only []
  have gv' : (UScalar.cast .U32 c.gpus).val = c.gpus.val := gv
  have psv' : (UScalar.cast .U32 c.gpus_per_server).val = c.gpus_per_server.val := psv
  have qsv' : (UScalar.cast .U32 c.psws).val = c.psws.val := qsv
  have hsegv : seg.val = (cfg c true).fabric.segment := by
    rw [segv]; rfl
  have rag : (if UScalar.cast .U32 c.gpus > seg then (do
        let b1 ← core.num.U32.is_multiple_of (UScalar.cast .U32 c.gpus) seg
        ok (decide ¬b1 = true)) else ok false) =
      ok (decide ¬ (c.gpus.val % seg.val = 0 ∨ c.gpus.val ≤ seg.val)) := by
    by_cases hg : c.gpus.val > seg.val
    · have : UScalar.cast .U32 c.gpus > seg := (UScalar.lt_equiv _ _).mpr (by rw [gv']; omega)
      simp only [this, ↓reduceIte, core.num.U32.is_multiple_of, UScalar.is_multiple_of, bind_ok, gv']
      by_cases z : c.gpus.val % seg.val = 0 <;> simp [z] <;> omega
    · have : ¬ UScalar.cast .U32 c.gpus > seg := fun h => hg (by
        have := (UScalar.lt_equiv _ _).mp h; rw [gv'] at this; omega)
      simp only [this, ↓reduceIte]
      simp; omega
  simp only [rag, bind_ok]
  by_cases rg : c.gpus.val % seg.val = 0 ∨ c.gpus.val ≤ seg.val
  swap
  · refine ⟨.Err (.Ragged seg), by simp [rg], ?_⟩
    have rg' : ¬ (c.gpus.val % (cfg c true).fabric.segment = 0 ∨
        c.gpus.val ≤ (cfg c true).fabric.segment) := by rw [← hsegv]; exact rg
    have ws' : (cfg c true).fabric.segment < word := by rw [← hsegv]; exact u32_lt seg
    simp [restChecks, refusal, sv, w0, w1, w2, w3, ws', rg', hsegv]
  simp only [rg, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  have ws' : (cfg c true).fabric.segment < word := by rw [← hsegv]; exact u32_lt seg
  have rg' : c.gpus.val % (cfg c true).fabric.segment = 0 ∨
      c.gpus.val ≤ (cfg c true).fabric.segment := by rw [← hsegv]; exact rg
  obtain ⟨sg, hsg, sgv⟩ := success (core.num.U32.div_ceil.spec (UScalar.cast .U32 c.gpus) seg
    (by omega))
  rw [gv'] at sgv
  have segs : sg.val = (cfg c true).fabric.segments := by
    rw [sgv, Nat.ceilDiv_eq_add_pred_div, hsegv]; rfl
  obtain ⟨i12, hi12, i12v⟩ := success (U64.mul_spec (x := UScalar.cast .U64 sg)
    (y := UScalar.cast .U64 (UScalar.cast .U32 c.gpus_per_server)) (u64_mul_lt _ _))
  rw [cast64, cast64, psv', segs] at i12v
  have asw : i12.val = (cfg c true).fabric.asws := by rw [i12v]; rfl
  simp only [hsg, hi12, bind_ok]
  by_cases w4 : i12.val < word
  swap
  · refine ⟨.Err (.Overflow .Asws), by simp [w4, branch_err, residual], ?_⟩
    have w4' : ¬ (cfg c true).fabric.asws < word := by rw [← asw]; exact w4
    simp [restChecks, refusal, count, sv, w0, w1, w2, w3, ws', rg', w4']
  simp only [w4, ↓reduceIte, branch_ok, bind_ok]
  have a4 : (UScalar.cast .U32 i12).val = (cfg c true).fabric.asws := by rw [cast32 _ w4, asw]
  have w4' : (cfg c true).fabric.asws < word := by rw [← asw]; exact w4
  obtain ⟨sv1, hsv1, sv1v⟩ := success (U32.div_spec (UScalar.cast .U32 c.gpus)
    (y := UScalar.cast .U32 c.gpus_per_server) (by rw [psv']; omega))
  rw [gv', psv'] at sv1v
  have srv : sv1.val = (cfg c true).fabric.servers := by rw [sv1v]; rfl
  have big : ∀ x : U32, x.val ≤ 4294967295 := fun x => by have := u32_lt x; rw [word_eq] at this; omega
  obtain ⟨i15, hi15, i15v⟩ := success (U64.add_spec (x := UScalar.cast .U64 (UScalar.cast .U32 c.gpus))
    (y := UScalar.cast .U64 sv1) (by rw [cast64, cast64, U64.max_eq]; have := big sv1; have := big (UScalar.cast .U32 c.gpus); omega))
  obtain ⟨i17, hi17, i17v⟩ := success (U64.add_spec (x := i15) (y := UScalar.cast .U64 (UScalar.cast .U32 i12))
    (by rw [i15v, cast64, cast64, cast64, U64.max_eq]; have := big sv1; have := big (UScalar.cast .U32 c.gpus); have := big (UScalar.cast .U32 i12); omega))
  obtain ⟨nd, hnd, ndv⟩ := success (U64.add_spec (x := i17) (y := UScalar.cast .U64 (UScalar.cast .U32 c.psws))
    (by rw [i17v, i15v, cast64, cast64, cast64, cast64, U64.max_eq]; have := big sv1; have := big (UScalar.cast .U32 c.gpus); have := big (UScalar.cast .U32 i12); have := big (UScalar.cast .U32 c.psws); omega))
  have nodes : nd.val = c.gpus.val + (cfg c true).fabric.servers + (cfg c true).fabric.asws + c.psws.val := by
    rw [ndv, i17v, i15v, cast64, cast64, cast64, cast64, gv', ← srv, a4, qsv']
  simp only [hsv1, hi15, hi17, hnd, bind_ok]
  by_cases w5 : nd.val < word
  swap
  · have gt : nd > UScalar.cast .U64 core.num.U32.MAX := (UScalar.lt_equiv _ _).mpr (by
      rw [max64]; rw [word_eq] at w5; omega)
    refine ⟨.Err (.Overflow .Nodes), by simp [gt], ?_⟩
    have w5' : ¬ c.gpus.val + (cfg c true).fabric.servers + (cfg c true).fabric.asws + c.psws.val < word := by
      rw [← nodes]; exact w5
    simp [restChecks, refusal, count, sv, w0, w1, w2, w3, ws', rg', w4', w5']
  have ngt : ¬ nd > UScalar.cast .U64 core.num.U32.MAX := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [max64] at this; rw [word_eq] at w5; omega
  have w5' : c.gpus.val + (cfg c true).fabric.servers + (cfg c true).fabric.asws + c.psws.val < word := by
    rw [← nodes]; exact w5
  simp only [ngt, ↓reduceIte]
  obtain ⟨i22, hi22, i22v⟩ := success (U64.mul_spec (x := UScalar.cast .U64 (UScalar.cast .U32 i12))
    (y := UScalar.cast .U64 (UScalar.cast .U32 c.psws)) (u64_mul_lt _ _))
  rw [cast64, cast64, a4, qsv'] at i22v
  simp only [hi22, bind_ok]
  by_cases w6 : i22.val < word
  swap
  · have gt : i22 > UScalar.cast .U64 core.num.U32.MAX := (UScalar.lt_equiv _ _).mpr (by
      rw [max64]; rw [word_eq] at w6; omega)
    refine ⟨.Err (.Overflow .Cables), by simp [gt], ?_⟩
    have w6' : ¬ (cfg c true).fabric.asws * c.psws.val < word := by rw [← i22v]; exact w6
    simp [restChecks, refusal, count, sv, w0, w1, w2, w3, ws', rg', w4', w5', w6']
  have ngt6 : ¬ i22 > UScalar.cast .U64 core.num.U32.MAX := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; rw [max64] at this; rw [word_eq] at w6; omega
  have w6' : (cfg c true).fabric.asws * c.psws.val < word := by rw [← i22v]; exact w6
  simp only [ngt6, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have none : (restChecks (cfg c true)).find? (fun ch => !ch.1) = none := by
    simp [restChecks, sv, w0, w1, w2, w3, ws', rg', w4', w5', w6']
  simp only [none]
  refine ⟨⟨gv', psv', cast32 _ w2, a4, qsv', by simpa using Nat.pos_of_ne_zero g0,
    by simpa using Nat.pos_of_ne_zero g1, by simpa using Nat.pos_of_ne_zero g2,
    by simpa using Nat.pos_of_ne_zero g3, ws', by simpa using w5', by simpa using w6'⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `RailProfile::admission` refuses every configuration for the first check it fails, in the
documented order, and otherwise returns the specified fabric with the configured rates. -/
theorem admission_refines (c : topos.config.SpectrumXConfig) (token : Bool) :
    ∃ r, topos.rail.RailProfile.admission c token = ok r ∧ Agrees c token r := by
  have red : topos.rail.RailProfile.admission c token = loop c token 0#usize := rfl
  rw [red]
  rcases scan c token 0#usize (by simp) with ⟨j, _, hj, z, before, run⟩ | ⟨pos, run⟩
  · refine ⟨_, run, ?_⟩
    have first : List.find? ((fun ch : Bool × Refusal => !ch.1) ∘
        fun i => (decide ((cfg c token).positive[i]! ≠ 0), Refusal.zero i)) (List.range 9) =
        some j.val := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp only [Function.comp_apply, Bool.not_not, decide_eq_false_iff_not, not_not]; simpa using z, by simp; omega, fun i hi => ?_⟩
      simp only [Function.comp_apply, Bool.not_not, decide_eq_true_eq]
      exact before i (by simp) hi
    simp only [Agrees, Config.accept, checks_split, List.find?_append, List.find?_map, first]
    simp [refusal]
  · rw [run]
    exact tail_agrees c token (fun i hi => pos i (by simp) hi)

end RailProof
