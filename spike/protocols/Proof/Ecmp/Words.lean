import Proof.Ecn.Mix
import Proof.Ecmp.Funs
import LeanGuard.Days.EcmpEventLog

namespace EcmpProof

open Aeneas Aeneas.Std Result RustEcmp RustEcmp.scenario.compile
open LeanGuard.Days MechanismEventLog.EcmpLog

/-- The compiler and the executor contain separate copies of SplitMix.
    Their checked translations are definitionally equal. -/
theorem mix_refines (x : U64) :
    mix_seed x = RustEcn.splitmix.mix x ∧
    ∃ r, mix_seed x = ok r ∧ r.val = SplitMix.mix x.val := by
  exact ⟨rfl, EcnProof.mix_refines x⟩

def word (x : U64) : U64 :=
  UScalar.ofNatCore (SplitMix.mix x.val) (by
    obtain ⟨r, _, h⟩ := EcnProof.mix_refines x
    rw [← h]
    exact r.bv.isLt)

theorem word_val (x : U64) : (word x).val = SplitMix.mix x.val :=
  UScalar.ofNatCore_val_eq _

theorem run_mix (x : U64) : mix_seed x = ok (word x) := by
  obtain ⟨r, h, v⟩ := (mix_refines x).2
  exact h.trans (congrArg ok (UScalar.eq_imp _ _ (v.trans (word_val x).symm)))

def fold (s : U64) (xs : List U64) : U64 :=
  xs.foldl (fun acc x => word (acc ^^^ x)) s

theorem fold_refines (s : U64) (xs : List U64) :
    (fold s xs).val = foldWords s.val (xs.map UScalar.val) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (fold (word (s ^^^ x)) xs).val =
      foldWords (mixWord s.val x.val) (xs.map UScalar.val)
    rw [ih, word_val, UScalar.val_xor, mixWord]

/-- One induction for all six compiler loops. The standard-library iterator
    is represented by the remaining array suffix. The loop bodies and their
    recursive calls are the generated functions themselves. -/
private theorem loop {n : Usize}
    (run : core.array.iter.IntoIter U64 n → U64 → Result U64)
    (step : ∀ it s, run it s = (do
      let (item, rest) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it
      match item with
      | none => ok s
      | some x => do
        let i ← lift (s ^^^ x)
        let t ← mix_seed i
        run rest t))
    (it : core.array.iter.IntoIter U64 n) (s : U64) :
    run it s = ok (fold s it.remaining) := by
  rcases it with ⟨xs⟩
  induction xs generalizing s with
  | nil =>
    rw [step]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
    rfl
  | cons x xs ih =>
    rw [step]
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      bind_ok, lift, run_mix]
    exact ih _

theorem loop0 (it : core.array.iter.IntoIter U64 14#usize) (s : U64) :
    mix_traffic_seed_loop0 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop0 mix_traffic_seed_loop0.eq_1 it s

theorem loop1 (it : core.array.iter.IntoIter U64 14#usize) (s : U64) :
    mix_traffic_seed_loop1 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop1 mix_traffic_seed_loop1.eq_1 it s

theorem loop2 (it : core.array.iter.IntoIter U64 5#usize) (s : U64) :
    mix_traffic_seed_loop2 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop2 mix_traffic_seed_loop2.eq_1 it s

theorem loop3 (it : core.array.iter.IntoIter U64 2#usize) (s : U64) :
    mix_traffic_seed_loop3 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop3 mix_traffic_seed_loop3.eq_1 it s

theorem loop4 (it : core.array.iter.IntoIter U64 5#usize) (s : U64) :
    mix_traffic_seed_loop4 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop4 mix_traffic_seed_loop4.eq_1 it s

theorem loop5 (it : core.array.iter.IntoIter U64 2#usize) (s : U64) :
    mix_traffic_seed_loop5 it s = ok (fold s it.remaining) :=
  loop mix_traffic_seed_loop5 mix_traffic_seed_loop5.eq_1 it s


def dcqcn (d : DcqcnTrafficKey) : DcqcnInputs :=
  ⟨d.initial_rate_bps.val, d.minimum_rate_bps.val, d.maximum_rate_bps.val,
   d.additive_rate_bps.val, d.hyper_rate_bps.val, d.g_q63.val,
   d.alpha_interval_ns.val, d.decrease_interval_ns.val, d.increase_interval_ns.val,
   d.fast_recovery_steps.val, d.clamp_target_rate.toNat, d.cnp_interval_ns.val,
   d.pacing_interval_ns.val, d.cnp_priority.val⟩

theorem seed_words_refines (d : DcqcnTrafficKey) :
    ∃ a, d.seed_words = ok a ∧ a.val.map UScalar.val = (dcqcn d).seedWords := by
  simp only [DcqcnTrafficKey.seed_words, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Aeneas.Std.Array.make_val]
  simp only [dcqcn, DcqcnInputs.seedWords, List.map_cons, List.map_nil,
    UScalar.cast_fromBool_val_eq,
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 d.fast_recovery_steps (by decide),
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 d.cnp_priority (by decide)]

end EcmpProof
