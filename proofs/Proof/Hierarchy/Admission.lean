import Proof.Hierarchy.Funs
import Proof.Hierarchy.Placement
import Proof.Words

/-! Word-level admission and the packed channel. These predicates
also run on partially populated, externally supplied images. -/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

theorem cell_refines (stride : U32) (r : Usize) (host previous first column : U64)
    (positive : 0 < stride.val) :
    hierarchy.cell stride r host previous first column =
      ok (cell stride.val r.val host.val previous.val first.val column.val) := by
  have nonzero : (UScalar.cast .U64 stride).val ≠ 0 := by rw [widen]; omega
  obtain ⟨a,hostDiv,ah⟩ := success (U64.div_spec host nonzero)
  obtain ⟨b,firstDiv,bh⟩ := success (U64.div_spec first nonzero)
  obtain ⟨c,hostMod,ch⟩ := success (U64.rem_spec host nonzero)
  obtain ⟨d,colMod,dh⟩ := success (U64.rem_spec column nonzero)
  have key (a b : Nat) : (a == b) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr; simp
  simp only [hierarchy.cell,lift,bind_ok,hostDiv,firstDiv,hostMod,colMod,
    UScalar.eq_equiv,UScalar.lt_equiv,ah,bh,ch,dh,widen,cell,key]
  simp only [show (0#usize).val = 0 from rfl]
  split <;> split <;> (try split) <;> simp_all

theorem channel_refines (stride g : U32) (physical : stride.val < 65536)
    (logical : g.val < 65536) :
    ∃ c : U32, hierarchy.channel stride g = ok c ∧ c.val = stride.val * 65536 + g.val := by
  obtain ⟨a,mul,eq⟩ := success (U32.mul_spec (x := stride) (y := 65536#u32) (by scalar_tac))
  obtain ⟨b,add,val⟩ := success (U32.add_spec (x := a) (y := g) (by scalar_tac))
  exact ⟨b,by simp only [hierarchy.channel,mul,bind_ok,add],by rw [val,eq]; rfl⟩

private theorem dim_product {x y : U64} (hx : x.val < 2^32) (hy : y.val < 2^32) :
    ∃ z : U64, x * y = ok z ∧ z.val = x.val * y.val := by
  have bound := Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact success (U64.mul_spec (x := x) (y := y) (by scalar_tac))

private theorem equal_rank {g s : Nat} (hg : 0 < g) (hs : 0 < s) :
    g - 1 + (s - 1) ≤ g * s := by
  have eq : (g-1+1) * (s-1+1) = g*s := by rw [Nat.sub_add_cancel hg,Nat.sub_add_cancel hs]
  rw [Nat.succ_mul,Nat.mul_succ] at eq
  omega

/-- This is the extracted admission, including refusal before or after
the product check. The checked stage comparison uses half the word limit
so an invalid request never has to double an oversized count. -/
theorem steps_refines (n : U64) (g s : U32) (total : U64) :
    let p := Profile.mk g.val s.val total.val
    ∃ out, hierarchy.steps n g s total = ok out ∧
      out.map (·.val) = if p.fits = true ∧ n.val = p.ranks then some p.steps else none := by
  have ht : total.val < 2^64 := by scalar_tac
  have hg : g = 0#u32 ↔ g.val = 0 := by scalar_tac
  have hs : s = 0#u32 ↔ s.val = 0 := by scalar_tac
  have hb : n > UScalar.cast .U64 core.num.U32.MAX ↔ ¬n.val < 2^32 := by
    change n.val > (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
    rw [widen,show core.num.U32.MAX.val = 2^32-1 from rfl]; omega
  have hz : total = 0#u64 ↔ total.val = 0 := by scalar_tac
  dsimp only
  simp only [hierarchy.steps,lift,bind_ok,hg,hs,hb,hz,fits_iff,Profile.count,
    Profile.steps,Profile.ranks]
  by_cases gz : g.val = 0
  · simp [gz]
  by_cases sz : s.val = 0
  · simp [sz]
  have gp := Nat.pos_of_ne_zero gz
  have sp := Nat.pos_of_ne_zero sz
  have rank := Nat.mul_pos gp sp
  by_cases small : n.val < 2^32
  · obtain ⟨z,mul,v⟩ := dim_product (x := UScalar.cast .U64 g) (y := UScalar.cast .U64 s)
      (by rw [widen]; scalar_tac) (by rw [widen]; scalar_tac)
    rw [widen,widen] at v
    have size : n = z ↔ n.val = g.val * s.val := by rw [UScalar.eq_equiv,v]
    simp only [gz,sz,small,not_true_eq_false,↓reduceIte,mul,bind_ok,bne_iff_ne,ne_eq,size]
    by_cases eq : n.val = g.val * s.val
    · have valid := equal_rank gp sp
      rw [← eq] at valid rank
      obtain ⟨a,subG,va,_⟩ := success (U32.sub_spec (x := g) (y := 1#u32) (by scalar_tac))
      obtain ⟨b,subS,vb,_⟩ := success (U32.sub_spec (x := s) (y := 1#u32) (by scalar_tac))
      obtain ⟨m,add,vm⟩ := success (U32.add_spec (x := a) (y := b) (by scalar_tac))
      rw [va,vb] at vm
      change m.val = g.val - 1 + (s.val - 1) at vm
      obtain ⟨r,rem,rv⟩ := success (U64.rem_spec total (y := n) (Nat.ne_of_gt rank))
      have div : r = 0#u64 ↔ n.val ∣ total.val := by
        rw [UScalar.eq_equiv,rv,Nat.dvd_iff_mod_eq_zero]; rfl
      obtain ⟨k,product,kv⟩ := dim_product small
        (y := UScalar.cast .U64 m) (by rw [widen]; scalar_tac)
      obtain ⟨q,half,qv⟩ := success (U64.div_spec (UScalar.cast .U64 core.num.U32.MAX)
        (y := 2#u64) (by decide))
      have cmp : k > q ↔ ¬2 * n.val * m.val < 2^32 := by
        change k.val > q.val ↔ _
        rw [kv,widen,qv,widen,show core.num.U32.MAX.val = 2^32-1 from rfl,Nat.mul_assoc]
        change n.val * m.val > (2^32-1)/2 ↔ _
        omega
      simp only [← eq,← vm,not_true_eq_false,↓reduceIte,subG,subS,add,rem,product,
        half,bind_ok,div,gp,sp,small,ht,true_and,and_true,cmp]
      by_cases empty : total.val = 0
      · simp [empty]
      simp only [empty,Nat.pos_of_ne_zero empty,true_and,↓reduceIte]
      by_cases divides : n.val ∣ total.val
      · by_cases fit : 2 * n.val * m.val < 2^32 <;> simp only [divides,fit] <;> simp
      · simp [divides]
    · simp [eq]
  · simp only [gz,sz,small,not_false_eq_true,↓reduceIte]
    by_cases eq : n.val = g.val * s.val
    · have : ¬g.val * s.val < 2^32 := by omega
      simp only [this]; simp
    · simp [eq]

/-- Reconstruct the rectangle from the rank count and channel. A
nonintegral division is caught by the rank equality in `recognizes`. -/
def decoded (n total c : Nat) : Profile :=
  ⟨c % 65536,n / (c % 65536),total⟩

def recognizes (n total c stages : Nat) : Bool :=
  let p := decoded n total c
  p.localRanks ≤ c / 65536 && p.fits && n == p.ranks &&
    0 < p.steps && stages == p.count

theorem recognizes_iff (n total c stages : Nat) :
    recognizes n total c stages = true ↔
    let p := decoded n total c
    p.localRanks ≤ c / 65536 ∧ p.fits = true ∧ n = p.ranks ∧
      0 < p.steps ∧ stages = p.count := by
  simp only [recognizes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

theorem decode_channel {p : Profile} (h : p.fits = true) (stride : Nat) :
    decoded p.ranks p.total (p.channel stride) = p ∧ p.channel stride / 65536 = stride := by
  have pos := ((fits_iff p).mp h).1
  have lt := local_bound h
  simp only [decoded,Profile.channel,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt lt,
    Profile.ranks,Nat.mul_div_cancel_left _ pos]
  rw [Nat.mul_comm stride,Nat.mul_add_div (by decide : 0 < 65536),Nat.div_eq_of_lt lt]
  simp

abbrev Shape := U32 × U32 × U32

def shapeVals (v : Shape) := (v.1.val,v.2.1.val,v.2.2.val)

/-- An imported group has a single well-formed channel, a positive
round count and exactly the number of rows its profile describes. -/
theorem judge_refines (n : U32) (total : U64) (channel : U32) (stages : U64) :
    let p := decoded n.val total.val channel.val
    ∃ out, validate.hierarchy.judge n total channel stages = ok out ∧
      out.map shapeVals = if recognizes n.val total.val channel.val stages.val
        then some (p.localRanks,p.servers,p.steps) else none := by
  intro p
  obtain ⟨g,mod,gv⟩ := success (U32.rem_spec channel (y := 65536#u32) (by decide))
  obtain ⟨stride,div,sv⟩ := success (U32.div_spec channel (y := 65536#u32) (by decide))
  change g.val = p.localRanks at gv
  change stride.val = channel.val / 65536 at sv
  have zero : g = 0#u32 ↔ p.localRanks = 0 := by rw [UScalar.eq_equiv,gv]; rfl
  have over : g > stride ↔ ¬ p.localRanks ≤ channel.val / 65536 := by
    rw [← gv,← sv];scalar_tac
  simp only [validate.hierarchy.judge,mod,bind_ok,zero,div,over,recognizes_iff]
  by_cases hz : p.localRanks = 0
  · have reject : p.fits ≠ true := fun h => by have := ((fits_iff p).mp h).1; omega
    simp [hz,show (decoded n.val total.val channel.val).fits ≠ true from reject]
  by_cases bad : p.localRanks ≤ channel.val / 65536
  · obtain ⟨s,ranks,rv⟩ := success (U32.div_spec n (y := g) (by omega))
    rw [gv] at rv
    change s.val = p.servers at rv
    obtain ⟨answer,steps,spec⟩ := steps_refines (UScalar.cast .U64 n) g s total
    have model : (⟨g.val,s.val,total.val⟩ : Profile) = p := by rw [gv,rv];rfl
    rw [model,widen] at spec
    simp only [hz,bad,not_true_eq_false,↓reduceIte,ranks,bind_ok,lift,steps]
    change ∃ out, (match answer with
        | none => ok none
        | some m => _) = ok out ∧ out.map shapeVals =
      if p.localRanks ≤ channel.val / 65536 ∧ p.fits = true ∧ n.val = p.ranks ∧
          0 < p.steps ∧ stages.val = p.count then some (p.localRanks,p.servers,p.steps) else none
    cases answer with
    | none =>
      have fail : ¬ (p.fits = true ∧ n.val = p.ranks) := by
        intro x; simp [x] at spec
      refine ⟨none,rfl,?_⟩
      split
      · rename_i all; exact False.elim (fail ⟨all.2.1,all.2.2.1⟩)
      · rfl
    | some m =>
      have okShape : p.fits = true ∧ n.val = p.ranks := by
        split at spec
        · assumption
        · contradiction
      have mv : m.val = p.steps := by simpa [okShape] using spec
      have pos : m > 0#u32 ↔ 0 < p.steps := by rw [← mv];scalar_tac
      obtain ⟨x,double,xv⟩ := success (U64.mul_spec (x := 2#u64) (y := UScalar.cast .U64 n)
        (by rw [widen];scalar_tac))
      rw [widen,okShape.2] at xv
      change x.val = 2 * p.ranks at xv
      have small : x.val * (UScalar.cast .U64 m).val ≤ U64.max := by
        rw [xv,widen,mv]
        have count := ((fits_iff p).mp okShape.1).2.2.2.2.2.2
        unfold Profile.count at count
        scalar_tac
      obtain ⟨y,count,yv⟩ := success (U64.mul_spec small)
      have size : stages = y ↔ stages.val = p.count := by
        rw [UScalar.eq_equiv,yv,xv,widen,mv];rfl
      simp only [pos,double,bind_ok,count,size,bad,okShape.1,okShape.2,true_and]
      by_cases positive : 0 < p.steps <;> by_cases eq : stages.val = p.count <;>
        simp [positive,eq,shapeVals,gv,rv,mv]
  · simp only [hz,bad,not_false_eq_true,↓reduceIte]
    have inv : ¬ (decoded n.val total.val channel.val).localRanks ≤ channel.val / 65536 := bad
    simp only [inv,false_and,↓reduceIte]
    exact ⟨_,rfl,rfl⟩

end HierarchyProof
