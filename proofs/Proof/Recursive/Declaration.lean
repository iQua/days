import Proof.Recursive.Expand
import Proof.Recursive.Admission
import Proof.Recursive.Completion
import Proof.Collective.Sources

/-! Admission on the source-only declaration path, the rank layout it
installs, and the exact checked reservation before expanding any group. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open RecursiveProof (Slots SlotsOk algorithm depth_refines slots_refines depth_bound widen)

variable {p : Profile} {key : Key} {k : U32} {v : Slots} {S : U64} {stamp : Stamp}

theorem rank_limit (hf : p.fits = true) : p.ranks ≤ 2^31 := by
  rw [ranks_eq hf]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (depth_bound hf))

theorem narrow (hf : p.fits = true) (hn : key.flow_count.val = p.ranks) :
    (UScalar.cast .U32 key.flow_count).val = p.ranks := by
  have := rank_limit hf
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hn]

theorem source_only (op : Op) : (algOf (algorithm op)).standard = false := by
  cases op <;> rfl

/-- Check both explicit and default sources against the independent
profile. The parser gives the operation, a byte key and no extra options. -/
theorem declaration_iff {T : Type} {TI : scenario.compile.admission.Tools T} {t : T}
    {H : List Nat} (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (key : Key) (op : Op) (S : U64) (src snk : Option (Slice U64))
    (sources : ulist key.sources.val = (listOf src).getD [])
    (sinks : ulist key.sinks.val = (listOf snk).getD []) :
    let hosts := (listOf src).getD H
    let p : Profile := ⟨op, key.flow_count.val, S.val⟩
    ((∃ k, RustRecursive.recursive.depth key.flow_count S (op == .allReduce) = ok (some k)) ∧
      scenario.compile.admission.endpoints (algorithm op) key.flow_count src snk false = ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI key t = ok (.Ok (), x) ∧
        ulist x.sources.val = hosts) ↔
    listOf snk = none ∧ hosts ⊆ H ∧ profile op hosts S.val = some p := by
  intro hosts p
  obtain ⟨out, call, spec⟩ := depth_refines op key.flow_count S
  have depth : (∃ k, RustRecursive.recursive.depth key.flow_count S (op == .allReduce) =
      ok (some k)) ↔ p.fits = true := by
    rw [call]
    change out.map _ = if p.fits then _ else _ at spec
    cases out <;> split at spec <;> simp_all
  have right : profile op hosts S.val = some p ↔
      hosts.Nodup ∧ hosts.length = key.flow_count.val ∧ p.fits = true := by
    change profile op hosts S.val = some ⟨op,key.flow_count.val,S.val⟩ ↔ _
    unfold profile
    simp only
    split
    · rename_i h
      simp only [Option.some.injEq, Profile.mk.injEq, true_and, and_true]
      constructor
      · intro len
        exact ⟨h.1, len, by simpa [p, len] using h.2⟩
      · exact fun h => h.2.1
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      exact fun ⟨nd, len, hf⟩ => h ⟨nd, by simpa [p, len] using hf⟩
  rw [depth, right]
  by_cases hf : p.fits = true
  · have count := ((fits_iff p).mp hf).1
    have bound := rank_limit hf
    rw [Sources.participants_iff sound complete key (source_only op) count bound src snk sources sinks]
    unfold Sources.Legal
    dsimp [hosts] at *
    tauto
  · tauto

/-- A filled slot vector is uniquely determined by the profile. -/
theorem slots_unique {u : Slots} (hv : SlotsOk p v) (hu : SlotsOk p u) : v = u := by
  apply alloc.vec.Vec.ext
  apply List.ext_getElem
  · rw [hv.size, hu.size]
  · intro i hi hj
    have hr : i < p.ranks := by rwa [hv.size] at hi
    obtain ⟨a, ha, av⟩ := hv.atRank i hr
    obtain ⟨b, hb, bv⟩ := hu.atRank i hr
    rw [List.getElem?_eq_getElem hi] at ha
    rw [List.getElem?_eq_getElem hj] at hb
    rw [Option.some.inj ha, Option.some.inj hb]
    exact UScalar.eq_of_val_eq (av.trans bv.symm)

theorem Shape.calls (h : Shape p key k v) (ht : S.val = p.total) :
    RustRecursive.recursive.depth key.flow_count S (p.op == .allReduce) = ok (some k) ∧
    RustRecursive.recursive.slots (UScalar.cast .U32 key.flow_count) = ok v := by
  obtain ⟨out, call, spec⟩ := depth_refines p.op key.flow_count S
  rw [h.ranks, ht, show (⟨p.op,p.ranks,p.total⟩ : Profile) = p by rfl, h.fits, ite_eq_left rfl] at spec
  obtain ⟨xs, fill, ok⟩ := slots_refines h.fits _ (narrow h.fits h.ranks)
  refine ⟨?_, fill.trans (congrArg Result.ok (slots_unique ok h.slots))⟩
  cases out with
  | none => contradiction
  | some d =>
    have de : d = k := UScalar.eq_of_val_eq ((Option.some.inj spec).trans h.depth.symm)
    rwa [de] at call

theorem Shape.admitted (h : Shape p key k v) (hs : key.traffic.termination = .Bytes S)
    (sources : key.sources.length = p.ranks) (square : p.ranks * p.ranks ≤ Usize.max) :
    Admitted key S := by
  have ha := h.alg
  refine ⟨hs, h.ranks.le.trans (rank_limit h.fits), sources.trans h.ranks.symm,
    ?_, ?_, ?_, ?_, ?_, by rw [h.ranks]; exact square⟩
  · simp [channelsOf, h.layout]
  · simp [channelsOf, h.layout]
  · simp [channelsOf, h.layout]
  · simp [ha, CollectiveSpec.Algorithm.standard]
  · intro send
    rw [send] at ha; contradiction

/-- The semantic ordinal, duplicate ordinal and label survive expansion. -/
def stampOf (key : Key) (o d i : U64) : Stamp :=
  ⟨o, d, i, UScalar.cast .U32 key.flow_count⟩

theorem setup (h : Shape p key k v) (ad : Admitted key S)
    (total : S.val = p.total) (chunk : key.chunk = .EqualRemainderLast) (o d i : U64) :
    Setup p key k v (stampOf key o d i) S :=
  ⟨h, narrow h.fits h.ranks, ad.sources.trans h.ranks, ad.bytes, total, chunk⟩

/-- No phase is charged for a singleton. The normal reservation is the
number of ranks times the depth times the number of phases. -/
theorem count_refines (h : Setup p key k v stamp S) (layout : Layout) :
    ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 := by
  obtain ⟨pos,_,_,nonzero,_,_,bound⟩ := (fits_iff p).mp h.fits
  have hn := h.ranks
  have ht := h.total
  by_cases small : key.flow_count ≤ 1#u64
  · have single : p.ranks = 1 := by scalar_tac
    exact ⟨0#u64, by simp only [scenario.compile.stages.collective_stage_count,
        total_bytes_eq key S h.bytes, bind_ok, small, ↓reduceIte],
      by rw [(singleton single).2.1]; rfl, by decide⟩
  have nz : S ≠ 0#u64 := by scalar_tac
  have limit : p.ranks * p.depth ≤ p.count := by
    rw [Profile.count, Nat.mul_assoc]
    apply Nat.le_mul_of_pos_left
    cases p.op <;> decide
  obtain ⟨x, mul, val⟩ := success (U64.mul_spec
    (x := key.flow_count) (y := UScalar.cast .U64 k)
    (by rw [widen, hn, h.depth, U64.max_eq]; omega))
  rw [widen, hn, h.depth] at val
  have eq : x.val * p.op.phases.length = p.count := by
    rw [val, Nat.mul_comm, Profile.count, Nat.mul_assoc]
  let n := if p.op == .allReduce then 2#u64 else 1#u64
  have phases : n.val = p.op.phases.length := by unfold n; cases p.op <;> rfl
  obtain ⟨y, times, yv⟩ := success (U64.mul_spec (x := x) (y := n)
    (by rw [phases, eq, U64.max_eq]; omega))
  rw [phases, eq] at yv
  refine ⟨y, ?_, yv.trans (edges_length p).symm, yv ▸ bound⟩
  unfold n at times
  cases op : p.op <;>
    simp only [scenario.compile.stages.collective_stage_count, total_bytes_eq key S h.bytes,
      small, nz, bind_ok, ↓reduceIte, h.op, op, algorithm, scenario.compile.recursive.count,
      h.plan, uncurry_apply_pair, lift, mul, Bool.false_eq_true] <;> rw [op] at times <;> exact times

end RecursiveCompiler
