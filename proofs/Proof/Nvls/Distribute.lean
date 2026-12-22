import Proof.Nvls.Reduction
import Proof.Nvls.Emission
import Proof.Collective.Expand

/-! Only the head's own rank is skipped. Every delivery cites exactly
the same single local timer key, regardless of the recipient. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64} {j : Nat} {s : Slot}

private def suffix (p : Profile) (j r k : Nat) :=
  ((List.range' r k).filter (· != p.head j)).map (Action.deliver j)

theorem distribute_loop (h : Setup p a key stamp S) (ent : Entries) (hs : At p a j s)
    (k : Nat) (r : U32) (len : r.val + k = p.ranks)
    (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (suffix p j r.val k).length ≤ Usize.max) :
    ∃ out, scenario.compile.nvls.distribute_loop flows key stamp s r = ok out ∧
      Emits p a key S stamp ent (suffix p j r.val k) flows.val (.Ok out.val) := by
  have size := h.size
  induction k generalizing r flows with
  | zero =>
    have stop : ¬ r < stamp.group_size := by scalar_tac
    rw [scenario.compile.nvls.distribute_loop.eq_def,ite_eq_right stop]
    exact ⟨flows,rfl,.nil⟩
  | succ k ih =>
    have hr : r.val < p.ranks := by omega
    have live : r < stamp.group_size := by scalar_tac
    obtain ⟨next,add,nv⟩ := next_word hr (rank_bound h.valid)
    rw [scenario.compile.nvls.distribute_loop.eq_def,ite_eq_left live]
    by_cases same : r.val = p.head j
    · have eq : r = s.head := UScalar.eq_of_val_eq (same.trans hs.head.symm)
      have skip : (r != s.head) = false := by simp [eq]
      have rows : suffix p j r.val (k+1) = suffix p j next.val k := by
        simp [suffix,List.range'_succ,nv,same]
      rw [rows] at room ⊢
      obtain ⟨out,call,run⟩ := ih next (by omega) flows room
      exact ⟨out,by simp only [skip,Bool.false_eq_true,↓reduceIte,bind_ok,add,call,
        uncurry_apply_pair],run⟩
    · have ne : (r != s.head) = true := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,hs.head];exact same
      have rows : suffix p j r.val (k+1) = .deliver j r.val :: suffix p j next.val k := by
        simp [suffix,List.range'_succ,nv,same]
      rw [rows,List.length_cons] at room
      rw [rows]
      obtain ⟨root,read,_,localEq⟩ := local_key hs stamp
      obtain ⟨i,pos,step,send,props⟩ := deliver_refines hs r
      have get := source_read h (r := r) rfl hr
      obtain ⟨f,stage,ok⟩ := encode_wire (e := .deliver j r.val) (ent := ent)
        (w := (.One (stageKey p a stamp (.reduce j)),.None,0#u64)) h rfl props
        (head_lt h.valid j) hs rfl
      simp only [Action.target] at stage
      obtain ⟨more,push,value⟩ := push_spec flows f (by omega)
      obtain ⟨out,call,run⟩ := ih next (by omega) more
        (by rw [value,List.length_append,List.length_singleton];omega)
      rw [value] at run
      exact ⟨out,by simp only [ne,↓reduceIte,read,localEq,bind_ok,step,send,lift,get,stage,
        push,uncurry_apply_pair,add,call],.push ok run⟩

theorem distribute (h : Setup p a key stamp S) (ent : Entries) (hs : At p a j s)
    (flows : alloc.vec.Vec Flow) (room : flows.val.length + (p.returns j).length ≤ Usize.max) :
    ∃ out, scenario.compile.nvls.distribute flows key stamp s = ok out ∧
      Emits p a key S stamp ent (p.returns j) flows.val (.Ok out.val) := by
  rw [Profile.returns,peers,List.range_eq_range'] at room ⊢
  exact distribute_loop h ent hs p.ranks 0#u32 (Nat.zero_add _) flows room

end NvlsCompiler
