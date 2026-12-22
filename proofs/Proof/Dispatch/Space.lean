import Proof.Dispatch.Sorted

/-! # The post-retirement word bound on physical containers

`StorageOK.fits` quantifies over every logical layout of the residual
queue. Every such layout holds exactly the drained physical records, so
the bound is the same statement about the heap, timer map, occupied bins
and child vector alone. It is not derived from anything weaker: the
remaining premise is that these live 56-byte records, held in disjoint
allocations, number at most `usize::MAX`. -/

namespace DispatchProof

open Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X : Type} {c : Containers H M A}

theorem fits_iff_resident {q : Queue H M} {children : Children} {layout : Layout}
    (view : c.store.view c.marks q layout) :
    layout.contents.length + children.val.length ≤ Usize.max ↔ Resident c q children := by
  rw [Resident, (drained_perm view).length_eq]

/-- `StorageOK` from the pull wrapper contract and the physical bound. -/
theorem storage_of_resident {visit : Visit H M X}
    (pull : Configured c visit.queue) (resident : Resident c visit.residual visit.children) :
    StorageOK c visit :=
  ⟨pull, fun _ view => (fits_iff_resident view).mpr resident⟩

end DispatchProof
