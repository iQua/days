import Proof.Nvls.Permutation
import Proof.Nvls.Validate

/-! Recovering the ordered active heads from the first return source
of each stripe. Only the first repetition of the initial head can end
the scan before all stripes have been read. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

structure Period (heads : List Nat) (m : Nat) : Prop where
  pos : 0 < m
  bound : m ≤ heads.length
  initial : ∀ i, 0 < i → i < m → heads[i]! ≠ heads[0]!
  stop : m < heads.length → heads[m]! = heads[0]!

theorem Period.unique {heads : List Nat} {m n : Nat} (x : Period heads m) (y : Period heads n) :
    m = n := by
  rcases Nat.lt_trichotomy m n with lt | eq | gt
  · exact (y.initial _ x.pos lt (x.stop (Nat.lt_of_lt_of_le lt y.bound))).elim
  · exact eq
  · exact (x.initial _ y.pos gt (y.stop (Nat.lt_of_lt_of_le gt x.bound))).elim

private theorem read_rank (heads : Slice U32) (i : Usize) (hi : i.val < heads.length) :
    ∃ r, Slice.index_usize heads i = ok r ∧ r.val = (heads.val.map (·.val))[i.val]! := by
  obtain ⟨r,run,val⟩ := success (Slice.index_usize_spec heads i hi)
  exact ⟨r,run,by simp [val,hi]⟩

private theorem scan (heads : Slice U32) (i : Usize) (pos : 0 < i.val) (hi : i.val ≤ heads.length)
    (clear : ∀ j, 0 < j → j < i.val →
      (heads.val.map (·.val))[j]! ≠ (heads.val.map (·.val))[0]!) :
    ∃ m, validate.nvls.period_loop heads i = ok m ∧ Period (heads.val.map (·.val)) m.val := by
  have len : (heads.val.map (·.val)).length = heads.length := List.length_map _
  rw [validate.nvls.period_loop.eq_def]
  by_cases next : i < heads.len
  · have inside : i.val < heads.length := next
    obtain ⟨x,read,xv⟩ := read_rank heads i inside
    obtain ⟨first,start,fv⟩ := read_rank heads 0#usize (show 0 < heads.length by omega)
    change first.val = (heads.val.map (·.val))[0]! at fv
    simp only [next,↓reduceIte,read,start,bind_ok,UScalar.eq_equiv,xv,fv]
    split
    · next eq => exact ⟨i,rfl,pos,by omega,clear,fun _ => eq⟩
    · next ne =>
      obtain ⟨j,add,jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at jv
      have no : ∀ k, 0 < k → k < j.val →
          (heads.val.map (·.val))[k]! ≠ (heads.val.map (·.val))[0]! := by
        intro k hk lo
        by_cases same : k = i.val
        · exact same.symm ▸ ne
        · exact clear k hk (by omega)
      simp only [add,bind_ok]
      exact scan heads j (by omega) (by omega) no
  · have stop : heads.length ≤ i.val := Nat.le_of_not_lt next
    exact ⟨i,by rw [ite_eq_right next],pos,by omega,clear,fun _ => by omega⟩
termination_by heads.length - i.val
decreasing_by omega

theorem period_refines (heads : Slice U32) (nonempty : 0 < heads.length) :
    ∃ m, validate.nvls.period heads = ok m ∧ Period (heads.val.map (·.val)) m.val :=
  scan heads 1#usize Nat.zero_lt_one nonempty (by change ∀ k, 0 < k → k < 1 → _; omega)

def published (p : Profile) := (List.range p.stripes).map p.head

variable {p : Profile} {j : Nat}

theorem published_length (p : Profile) : (published p).length = p.stripes := by
  rw [published,List.length_map,List.length_range]

theorem published_at (hj : j < p.stripes) : (published p)[j]! = p.head j := by
  simp [published,hj]

theorem period_canonical (h : p.valid = true) :
    Period (published p) p.canonical.heads.length := by
  have pos := stripes_pos h
  have many := heads_pos h
  have len := active_heads p
  refine ⟨by omega,by rw [published_length]; omega,?_,?_⟩
  · intro i hi lt
    have inRange : i < p.stripes := by omega
    rw [published_at inRange,published_at pos,Ne,head_eq_iff h,
      Nat.mod_eq_of_lt (show i < p.heads.length by omega),Nat.zero_mod]
    omega
  · rw [published_length]
    intro rep
    rw [published_at rep,published_at pos,head_eq_iff h,
      show p.canonical.heads.length = p.heads.length by omega,Nat.mod_self,Nat.zero_mod]

theorem take_canonical (p : Profile) :
    (published p).take p.canonical.heads.length = p.canonical.heads := by
  have len := active_heads p
  apply List.ext_getElem
  · rw [List.length_take,published_length]
    omega
  · intro i _ hi
    have bound : i < p.heads.length := by omega
    simp only [published,List.getElem_take,List.getElem_map,List.getElem_range,Profile.head,
      Nat.mod_eq_of_lt bound,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some,
      Profile.canonical]

theorem period_from_broadcasts (h : p.valid = true) (heads : Slice U32)
    (order : heads.val.map (·.val) = published p) :
    ∃ m, validate.nvls.period heads = ok m ∧
      m.val = p.canonical.heads.length ∧ (heads.val.map (·.val)).take m.val = p.canonical.heads := by
  have size : heads.length = p.stripes := by rw [← published_length p,← order,List.length_map]
  obtain ⟨m,run,first⟩ := period_refines heads (by rw [size];exact stripes_pos h)
  rw [order] at first
  have eq := first.unique (period_canonical h)
  exact ⟨m,run,eq,by rw [order,eq,take_canonical p]⟩

end NvlsProof
