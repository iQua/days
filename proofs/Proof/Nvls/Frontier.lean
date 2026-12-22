import Proof.Nvls.Clock

/-! A cut may retain a transport ACK or byte frontier without its
timestamp. All entries at the same rank share those external waits.
The known part of a reduction additionally includes its own incoming
contributions. The same hidden instant must work for every entry,
regardless of the order in which the importer checks them. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls

abbrev Span := U64 × U64
def Inside (s : Span) (t : U64) := s.1.val ≤ t.val ∧ t.val ≤ s.2.val

structure Reading where
  deadline : U64
  delay : U64
  latest : U64

def Reading.Agrees (r : Reading) (t : U64) :=
  max r.latest.val t.val + r.delay.val = r.deadline.val

def Compatible (s : Span) : List Reading → Prop
  | [] => s.1.val ≤ s.2.val
  | r :: rest =>
    validate.nvls.clock r.deadline r.delay r.latest false = ok true ∧
    ∃ start next, r.deadline - r.delay = ok start ∧
      validate.nvls.shared s start r.latest = ok (true,next) ∧ Compatible next rest

theorem shared_refines (s : Span) (start latest : U64) (after : latest.val ≤ start.val) :
    ∃ verdict next, validate.nvls.shared s start latest = ok (verdict,next) ∧
      (verdict = true ↔ next.1.val ≤ next.2.val) ∧
      ∀ t, Inside next t ↔ Inside s t ∧ max latest.val t.val = start.val := by
  rcases s with ⟨lo,hi⟩
  rw [validate.nvls.shared]
  split <;> simp only [lift,bind_ok] <;>
    refine ⟨_,_,rfl,by simp [UScalar.le_equiv],?_⟩ <;>
    intro t <;> simp only [Inside,core.cmp.impls.OrdU64.min_val,core.cmp.impls.OrdU64.max_val] <;>
    scalar_tac

theorem compatible_iff (s : Span) (readings : List Reading) :
    Compatible s readings ↔
      ∃ t : U64, Inside s t ∧ ∀ r ∈ readings, r.Agrees t := by
  induction readings generalizing s with
  | nil =>
    simp [Compatible]
    constructor
    · exact fun h => ⟨s.1,Nat.le_refl _,h⟩
    · rintro ⟨t,lo,hi⟩
      exact lo.trans hi
  | cons r rest ih =>
    rw [Compatible,clock_iff]
    by_cases fits : r.latest.val + r.delay.val ≤ r.deadline.val
    · obtain ⟨start,sub,value,_⟩ := success (U64.sub_spec (x := r.deadline) (y := r.delay) (by omega))
      obtain ⟨b,next,shared,status,seen⟩ := shared_refines s start r.latest (by omega)
      constructor
      · rintro ⟨_,first,span,op,run,more⟩
        rw [sub,Result.ok.injEq] at op
        subst first
        rw [shared,Result.ok.injEq,Prod.mk.injEq] at run
        obtain ⟨_,rfl⟩ := run
        obtain ⟨t,bound,all⟩ := (ih _).mp more
        obtain ⟨prior,eq⟩ := (seen _).mp bound
        refine ⟨t,prior,?_⟩
        rw [List.forall_mem_cons]
        exact ⟨by unfold Reading.Agrees;omega,all⟩
      · rintro ⟨t,prior,all⟩
        rw [List.forall_mem_cons] at all
        have eq := all.1
        unfold Reading.Agrees at eq
        have bound := (seen t).mpr ⟨prior,by omega⟩
        have accepted := status.mpr (bound.1.trans bound.2)
        rw [accepted] at shared
        exact ⟨⟨fits,by simp⟩,start,next,sub,shared,(ih next).mpr ⟨t,bound,all.2⟩⟩
    · constructor
      · exact fun h => (fits h.1.1).elim
      · rintro ⟨t,_,all⟩
        have eq := all r List.mem_cons_self
        unfold Reading.Agrees at eq
        omega

theorem common_frontier (readings : List Reading) :
    Compatible (0#u64,core.num.U64.MAX) readings ↔
      ∃ t : U64, ∀ r ∈ readings, r.Agrees t := by
  rw [compatible_iff]
  constructor
  · exact fun ⟨t,_,all⟩ => ⟨t,all⟩
  · rintro ⟨t,all⟩
    exact ⟨t,⟨Nat.zero_le _,show t.val ≤ 2^64-1 by scalar_tac⟩,all⟩

theorem sibling_starts {readings : List Reading} {x y : Reading}
    (ok : Compatible (0#u64,core.num.U64.MAX) readings)
    (hx : x ∈ readings) (hy : y ∈ readings) (same : x.latest = y.latest) :
    x.deadline.val - x.delay.val = y.deadline.val - y.delay.val := by
  obtain ⟨t,all⟩ := (common_frontier _).mp ok
  have first := all x hx
  have second := all y hy
  rw [Reading.Agrees,same] at first
  unfold Reading.Agrees at second
  omega

end NvlsProof
