import Proof.Nvlink.Funs
import LeanGuard.Days.CollectiveWitness
import Batteries.Tactic.OpenPrivate

namespace NvlinkProof

open Aeneas Aeneas.Std Result
open RustNvlink.topos.rail
open private Rail Rail.mk Rail.gpusPerServer sameServer from LeanGuard.Days.CollectiveWitness

def rail (s : ServerLocality) : Rail :=
  Rail.mk s.profile.gpus_per_server.val s.profile.nvlink_rate_bps.val
    s.profile.nvlink_delay_ns.val
    (match s.profile.nvlink_delay_model with | .Load => true | .Port => false)

private theorem server_exact (s : ServerLocality) (host : U64)
    (hw : s.profile.gpus_per_server.val ≠ 0) :
    ∃ q, q.val = host.val / Rail.gpusPerServer (rail s) ∧
      s.server_of host = ok (if host.val < s.profile.gpus.val then some q else none) := by
  have hwidth : (core.convert.num.FromU64U32.from s.profile.gpus_per_server).val ≠ 0 := by
    rw [core.convert.num.FromU64U32.from_val_eq]
    exact hw
  obtain ⟨q, eq, vq⟩ := UScalar.div_spec host hwidth
  refine ⟨q, ?_, ?_⟩
  · rw [vq, core.convert.num.FromU64U32.from_val_eq]
    rfl
  · simp only [ServerLocality.server_of, lift, bind_ok, core.bool.Bool.then, decide_eq_true_eq,
      UScalar.lt_equiv, core.convert.num.FromU64U32.from_val_eq]
    split
    · have hcall :
          ServerLocality.server_of.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
            (host, s) () = ok q := by
        change Aeneas.Std.bind (lift (core.convert.num.FromU64U32.from s.profile.gpus_per_server)) _ = _
        simp only [lift, bind_ok, eq]
      simp [hcall]
    · rfl

theorem server_of_refines (s : ServerLocality) (host : U64)
    (hw : s.profile.gpus_per_server.val ≠ 0) :
    ∃ o, s.server_of host = ok o ∧
      o.map UScalar.val = if host.val < s.profile.gpus.val
        then some (host.val / Rail.gpusPerServer (rail s)) else none := by
  obtain ⟨q, vq, eq⟩ := server_exact s host hw
  rw [eq]
  split <;> simp [vq]

/-- The witness compares valid GPU host IDs. Rust additionally guards IDs
    outside the fabric on either side of the comparison. -/
theorem same_server_refines (s : ServerLocality) (a b : U64)
    (hw : s.profile.gpus_per_server.val ≠ 0) :
    s.same_server a b =
      ok (decide (a.val < s.profile.gpus.val) && decide (b.val < s.profile.gpus.val) &&
        sameServer (rail s) a.val b.val) := by
  obtain ⟨qa, vqa, eqa⟩ := server_exact s a hw
  obtain ⟨qb, vqb, eqb⟩ := server_exact s b hw
  by_cases ha : a.val < s.profile.gpus.val <;> by_cases hb : b.val < s.profile.gpus.val <;>
    by_cases he : a.val = b.val <;>
    simp [ServerLocality.same_server, bne_iff_ne, UScalar.eq_equiv, sameServer, eqa, eqb,
      ha, hb, he, core.option.Option.is_some,
      RustNvlink.core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
      core.cmp.impls.PartialEqU64.eq, vqa, vqb]
  apply Bool.eq_iff_iff.mpr
  simp [he]

end NvlinkProof
