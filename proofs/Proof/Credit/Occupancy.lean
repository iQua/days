import Proof.Credit.Units
import Proof.Pfc.ValidatedTable

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate.credit
open PfcControl.Validated (Enumerates)
open CreditSpec

abbrev Waiting := Option LinkId × U64

def sizes (l : LinkId) (xs : List Waiting) : List Nat :=
  (xs.filter fun p => p.1 == some l).map fun p => p.2.val

private def Checked (i : CreditIngressState) (n : Nat) : Prop :=
  i.occupancy_units.val = n ∧ i.pending_return_units.val < i.coalesce_units.val ∧
    (n = 0 → i.pending_return_units.val = 0)

private theorem count_loop {T : Type} (read : core.ops.function.FnMut T Unit (Option Waiting))
    (i : CreditIngressState) (q : 0 < i.unit_bytes.val) {xs : List Waiting} {ctx : T}
    (raw : Enumerates read ctx xs) (n : U64) :
    occupancy_loop read i ctx n = ok (.Ok ()) ↔
      Checked i (n.val + ((sizes i.controlled_link xs).map (cost i.unit_bytes.val)).sum) := by
  induction xs generalizing ctx n with
  | nil =>
    obtain ⟨done, hd⟩ := raw
    rw [occupancy_loop, hd]
    simp only [bind_ok, uncurry, bne_iff_ne, ne_eq, UScalar.eq_equiv, ge_iff_le,
      UScalar.le_equiv, show (0#u64).val = 0 from rfl, sizes, List.filter_nil, List.map_nil,
      List.sum_nil, Nat.add_zero, Checked]
    split_ifs <;> simp_all
    omega
  | cons item xs ih =>
    obtain ⟨next, step, rest⟩ := raw
    obtain ⟨incoming, bytes⟩ := item
    rw [occupancy_loop, step]
    simp only [bind_ok, uncurry]
    cases incoming with
    | none => simpa [sizes] using ih rest n
    | some link =>
      by_cases eq : link = i.controlled_link
      · subst link
        obtain ⟨u, hu, uv⟩ := ingress_units i bytes q
        simp only [LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_ok, decide_true, ↓reduceIte,
          hu, lift, sizes, List.filter_cons, beq_self_eq_true, List.map_cons, List.sum_cons]
        have spec := U64.checked_add_bv_spec n u
        cases add : U64.checked_add n u with
        | none =>
          rw [add] at spec
          have lim : i.occupancy_units.val ≤ U64.max := by scalar_tac
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Checked]
          omega
        | some z =>
          rw [add] at spec
          have value := spec.2.1
          simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          simpa [sizes, value, uv, Nat.add_assoc] using ih rest z
      · simpa [LinkId.Insts.CoreCmpPartialEqLinkId.eq, eq, sizes] using ih rest n

/-- Arbitrary physical queue, including unrelated incoming links. Acceptance
is equivalent to the per-packet sum and both constraints on unreturned debt. -/
theorem occupancy_iff {T : Type} (read : core.ops.function.FnMut T Unit (Option Waiting))
    (i : CreditIngressState) (q : 0 < i.unit_bytes.val) {xs : List Waiting} {ctx : T}
    (raw : Enumerates read ctx xs) :
    occupancy read i ctx = ok (.Ok ()) ↔
      (pool i).valid i.unit_bytes.val i.coalesce_units.val (sizes i.controlled_link xs) := by
  rw [occupancy, count_loop read i q raw]
  simp only [Checked, show (0#u64).val = 0 from rfl, Nat.zero_add, Pool.valid, pool]
  omega

end CreditProof
