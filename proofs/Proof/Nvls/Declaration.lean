import Proof.Nvls.Completion
import Proof.Collective.Lowering

/-! Connect the placed stripe table to the collective compiler's admission,
group lookup and completion contracts. The image group ID in the stamp
selects the timer namespace independently of the duplicate ordinal. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

variable {p : Profile} {a : Rail} {key : Key} {S : U64}

theorem Shape.admitted (h : Shape p a key) (hs : key.traffic.termination = .Bytes S)
    (sources : key.sources.length = p.ranks) (small : p.ranks ≤ 2^31)
    (square : p.ranks * p.ranks ≤ Usize.max) : Admitted key S := by
  refine ⟨hs,h.ranks.le.trans small,sources.trans h.ranks.symm,
    ?_,?_,?_,?_,?_,by rw [h.ranks]; exact square⟩
  · simp [h.empty]
  · simp [h.empty]
  · simp [h.empty]
  · simp [h.alg, CollectiveSpec.Algorithm.standard]
  · simp [h.op]

theorem setup (h : Shape p a key) (ad : Admitted key S)
    (total : S.val = p.total) (chunk : key.chunk = .EqualRemainderLast)
    (o d i : U64) (gid : i.val < 2^30) :
    Setup p a key (stampOf key o d i) S := by
  refine ⟨h,?_,ad.sources.trans h.ranks,ad.bytes,total,chunk,gid⟩
  have hi := rank_bound h.valid
  have n := h.ranks
  simp only [stampOf]
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), n]

open DependencySpec (Group)

variable {stamp : Stamp} {q : Group} {layout : Layout}

theorem collective_ok (h : Setup p a key stamp S) (ad : Admitted key S)
    (hosts : ulist key.sources.val = q.hosts) (after : afterNamesOf key.after = q.after)
    (rings : layout.rings.val = []) (positions : layout.positions.val = []) :
    CollOk q (specOf key S.val (parameters p a)) key layout S := by
  have ha : (specOf key S.val (parameters p a)).algorithm = .nvls := h.alg
  refine ⟨ad,rfl,identity_agrees _ _ _ h.empty _ rings positions,hosts,after,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · exact fun _ => completion_spec h.toShape ha h.bytes h.ranks h.total h.profile_eq

end NvlsCompiler
