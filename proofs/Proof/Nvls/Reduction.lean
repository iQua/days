import Proof.Nvls.Waits
import Proof.Collective.Admission

/-! The timer joins every contribution to this stripe. It has one
local compute identity, never a self-addressed collective notification.
An overflowing product or sum must reject that precise entry. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (nvlsPosition)

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64} {ent : Entries}
    {j : U32} {s : Slot} {w : Waits}

private theorem join_bytes (b bytes : U64) (n : U32) :
    let x := UScalar.cast .U64 n
    let y := b.val + n.val * bytes.val
    match (U64.checked_mul bytes x).bind (U64.checked_add b) with
    | none => U64.max < y
    | some t => t.val = y := by
  dsimp only
  have hm := U64.checked_mul_bv_spec bytes (UScalar.cast .U64 n)
  have mul : bytes.val * (UScalar.cast .U64 n).val = n.val * bytes.val := by
    rw [NvlsProof.widen,Nat.mul_comm]
  cases h : U64.checked_mul bytes (UScalar.cast .U64 n) with
  | none =>
    simp only [h] at hm
    simp only [Option.bind_none]
    scalar_tac
  | some x =>
    simp only [h] at hm
    have val : x.val = n.val * bytes.val := hm.2.1.trans mul
    simp only [Option.bind_some]
    have ha := U64.checked_add_bv_spec b x
    cases add : U64.checked_add b x with
    | none => simp only [add] at ha; scalar_tac
    | some y => simp only [add] at ha; rw [← val]; exact ha.2.1

theorem reduction_refines (h : Setup p a key stamp S) (hs : At p a j.val s)
    (entry : ent (p.head j.val) = .Ok w) (room : (keysOf w.2.1).length + p.ranks < Usize.max) :
    ∃ ans, scenario.compile.nvls.reduction stamp s j key.sources.val[p.head j.val]! w = ok ans ∧
      match ans with
      | none => U64.max < w.2.2.val + payload p (p.inputs j.val)
      | some f => Emitted p a key S stamp ent (.reduce j.val) f := by
  obtain ⟨l,i,b⟩ := w
  have two := ranks_two h.valid
  have size := h.size
  obtain ⟨others,sub,ov,_⟩ := success (U32.sub_spec (x := stamp.group_size) (y := 1#u32)
    (by scalar_tac))
  change others.val = stamp.group_size.val - 1 at ov
  rw [size] at ov
  obtain ⟨inb,call,keys⟩ := inputs_refines h.valid hs h.size i room
  obtain ⟨pos,read,props,_⟩ := local_key hs stamp
  have service := hs.duration
  have part : s.chunk.2.val = (p.range j.val).2 := congrArg Prod.snd hs.part
  have added := join_bytes b s.chunk.2 others
  have sum : b.val + others.val * s.chunk.2.val = b.val + payload p (p.inputs j.val) := by
    rw [ov,part,input_payload h.valid]
  simp only [sum] at added
  rw [scenario.compile.nvls.reduction.eq_def, show s.chunk = (s.chunk.1,s.chunk.2) from rfl]
  simp only [uncurry_apply_pair,sub,lift,bind_ok]
  cases mul : U64.checked_mul s.chunk.2 (UScalar.cast .U64 others) with
  | none =>
    simp only [mul,Option.bind_none] at added
    exact ⟨none,rfl,added⟩
  | some x =>
    simp only [mul,Option.bind_some] at added
    cases add : U64.checked_add b x with
    | none =>
      rw [add] at added
      exact ⟨none,by simp [add],added⟩
    | some t =>
      simp only [add] at added
      obtain ⟨id,run,iv⟩ := NvlsProof.timer_id_refines stamp.collective_id j h.gid
      unfold RustNvls.nvls.timer_id at run
      obtain ⟨tag,tagEq,run⟩ := bind_eq_ok run
      obtain ⟨stride,strideEq,run⟩ := bind_eq_ok run
      obtain ⟨group,m,run⟩ := bind_eq_ok run
      obtain ⟨base,baseEq,run⟩ := bind_eq_ok run
      simp only [lift,bind_ok] at run
      simp only [add,read,tagEq,strideEq,m,baseEq,run,call,bind_ok,scenario.compile.entries.timer,uncurry_apply_pair]
      refine ⟨some _,rfl,(l,inb,t),?_,?_⟩
      · exact ⟨(l,i,b),entry,rfl,keys,added⟩
      · exact ⟨pos,id,s.duration,props,iv,service,rfl⟩

theorem source_read (h : Setup p a key stamp S) {r : U32} {u : Nat}
    (rank : r.val = u) (lt : u < p.ranks) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
      (UScalar.cast .Usize r) = ok key.sources.val[u]! := by
  rw [vec_index_u64 _ _ (by rw [U32.cast_Usize_val_eq,rank,h.sources];exact lt),
    U32.cast_Usize_val_eq,rank]

theorem encode_wire (h : Setup p a key stamp S) {e : Action} (wire : e.isTimer = false)
    {pos : scenario.compile.CollectiveStagePosition} (hp : PosIs pos (nvlsPosition p a.width e))
    (src : e.source p < p.ranks) (hs : At p a e.index s)
    (wait : WaitsFor p a stamp ent e w) :
    ∃ f, scenario.compile.stages.stage key stamp pos key.sources.val[e.target p]! s.chunk w = ok f ∧
      Emitted p a key S stamp ent e f := by
  have source : (nvlsPosition p a.width e).rank = e.source p := by cases e <;> rfl
  obtain ⟨f,run,enc⟩ := stage_spec key S h.bytes (parameters p a) stamp (stage p a e) pos
    key.sources.val[e.target p]! s.chunk.1 s.chunk.2 w hp
    (congrArg Prod.fst hs.part) (congrArg Prod.snd hs.part) rfl (by
      change (nvlsPosition p a.width e).rank < _
      rw [source,h.sources];exact src)
  exact ⟨f,run,w,wait,by rw [wire];exact enc⟩

end NvlsCompiler
