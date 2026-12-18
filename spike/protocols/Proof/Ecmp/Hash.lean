import Proof.Ecmp.Traffic

namespace EcmpProof

open Aeneas Aeneas.Std Result Protocols RustEcmp RustEcmp.scenario.compile
open LeanGuard.Days MechanismEventLog.EcmpLog

def tagged (seed : U64) : U64 := seed ^^^ 0x45434d505f484153#u64

def pairing : topos.build.PairingPolicy → Pairing
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

def phase : days_executor.image.CollectivePhase → Nat
  | .ReduceScatter => 0
  | .AllGather => 1
  | .AllToAll => 2
  | .SendRecv => 3

/-- Only the endpoints and key are read here. The remaining manifest fields
    can be arbitrary. -/
def decl (m : FlowDecl) (src dst : U64) (key : FlowKeyInputs) : FlowDecl :=
  { m with srcHost := src.val, dstHost := dst.val, key }

theorem explicit_refines (seed dup : U64) (f : ExplicitFlowKey)
    (cs : Slice CollectiveKey) (ts : Slice ComputeKey) (rs : Slice RoceTrafficKey)
    (m : FlowDecl) (k : TrafficKindInputs) (hk : kind rs f.traffic.kind = some k) :
    ∃ z, generator_seed (tagged seed) (.Explicit f dup) cs ts rs = ok z ∧
      fatTreeFlowHash seed.val (decl m f.source f.target (.explicit f.priority.val dup.val))
        (traffic f.traffic k) = .ok z.val := by
  choose out run val using (fun s => traffic_refines s f.traffic rs k hk)
  by_cases zero : f.priority.val = 0 <;>
    simp only [generator_seed, lift, bind_ok, run_mix, run,
      U64.Insts.CoreOpsBitBitXorShared0U64U64.bitxor, bne_iff_ne, ne_eq, UScalar.eq_equiv,
      show (0#u8).val = 0 from rfl, zero, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [word_val, UScalar.val_xor, tagged, val, core.convert.num.FromU64U8.from_val_eq,
      fatTreeFlowHash, decl, bne_iff_ne, ne_eq, zero, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false]
    rfl

theorem member_refines (seed dup member src dst : U64) (f : FlowSetKey)
    (cs : Slice CollectiveKey) (ts : Slice ComputeKey) (rs : Slice RoceTrafficKey)
    (m : FlowDecl) (k : TrafficKindInputs) (hk : kind rs f.traffic.kind = some k) :
    ∃ z, generator_seed (tagged seed) (.SetMember f dup member src dst) cs ts rs = ok z ∧
      fatTreeFlowHash seed.val (decl m src dst (.setMember f.flow_count.val f.priority.val
        (pairing f.pairing) dup.val member.val)) (traffic f.traffic k) = .ok z.val := by
  choose out run val using (fun s => traffic_refines s f.traffic rs k hk)
  cases pair : f.pairing <;> by_cases zero : f.priority.val = 0 <;>
    simp only [generator_seed, lift, bind_ok, run_mix, run, pair,
      U64.Insts.CoreOpsBitBitXorShared0U64U64.bitxor, bne_iff_ne, ne_eq, UScalar.eq_equiv,
      show (0#u8).val = 0 from rfl, zero, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [word_val, UScalar.val_xor, tagged, val, core.convert.num.FromU64U8.from_val_eq,
      fatTreeFlowHash, decl, pairing, bne_iff_ne, ne_eq, zero, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false]
    rfl

theorem channel_shift (x : U32) :
    ∃ z, (core.convert.num.FromU64U32.from x <<< 32#i32) = ok z ∧
      z.val = x.val <<< 32 := by
  obtain ⟨z, hz, zv, _⟩ := success
    (U64.ShiftLeft_IScalar_spec (core.convert.num.FromU64U32.from x) 32#i32
      (by decide) (by decide))
  rw [core.convert.num.FromU64U32.from_val_eq] at zv
  change z.val = (x.val <<< 32) % U64.size at zv
  refine ⟨z, hz, zv.trans (Nat.mod_eq_of_lt ?_)⟩
  have hx := U32.le_max x
  rw [Nat.shiftLeft_eq, U64.size_eq]
  omega

theorem collective_refines (seed i dup : U64) (stage : CollectiveStagePosition)
    (cs : Slice CollectiveKey) (ts : Slice ComputeKey) (rs : Slice RoceTrafficKey)
    (m : FlowDecl) (c : CollectiveKey) (hc : cs.val[i.val]? = some c)
    (k : TrafficKindInputs) (hk : kind rs c.traffic.kind = some k) :
    ∃ z, generator_seed (tagged seed) (.CollectiveStage i dup stage) cs ts rs = ok z ∧
      fatTreeFlowHash seed.val { m with
        key := .collectiveStage c.flow_count.val dup.val (phase stage.phase)
          stage.channel.val stage.rank.val stage.step.val }
        (traffic c.traffic k) = .ok z.val := by
  choose out run val using (fun s => traffic_refines s c.traffic rs k hk)
  have hi : i.val < cs.val.length := List.getElem?_eq_some_iff.mp hc |>.choose
  have bound := hi.trans_le cs.length_ineq
  have ix := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by
    rw [Usize.max, Usize.numBits] at bound
    omega)
  have lookup : cs.index_usize (UScalar.cast .Usize i) = ok c := by
    simp [Slice.index_usize, ix, hc]
  obtain ⟨sh, runSh, valueSh⟩ := channel_shift stage.channel
  by_cases zero : stage.channel.val = 0 <;>
    simp only [generator_seed, lift, bind_ok, run_mix, run, runSh, lookup,
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.result.Result.expect,
      U64.Insts.CoreOpsBitBitXorShared0U64U64.bitxor, bne_iff_ne, ne_eq, UScalar.eq_equiv,
      show (0#u32).val = 0 from rfl, zero, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [val, word_val, UScalar.val_xor, tagged, valueSh,
      core.convert.num.FromU64U32.from_val_eq, fatTreeFlowHash, bne_iff_ne, ne_eq, zero,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    cases stage.phase <;> rfl

end EcmpProof
