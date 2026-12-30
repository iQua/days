import Proof.Broadcast.Geometry

/-! The root reads the group's entry at its own rank. Every other
sender waits for exactly one receipt on the same channel. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (broadcastPosition)

variable {p : Profile} {key : Key} {stamp : Stamp} {e : Edge} {k r j : U32} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

theorem stripe_refines (total : U64) (channels k : U32) (hk : k.val < channels.val) :
    ∃ pos bytes : U64, scenario.compile.stages.collective_chunk_bounds total
        (UScalar.cast .U64 channels) (UScalar.cast .U64 k) = ok (pos,bytes) ∧
      (pos.val,bytes.val) = stripe total.val channels.val k.val := by
  obtain ⟨off,b,run,val⟩ := chunk_bounds_spec total (UScalar.cast .U64 channels)
    (UScalar.cast .U64 k) (by rw [widen]; omega) (by rw [widen,widen]; exact hk)
  rw [widen,widen] at val
  exact ⟨off,b,run,val⟩

def stage (p : Profile) (e : Edge) : CollectiveSpec.Stage :=
  ⟨broadcastPosition e, e.target p, (e.chunk p).1, (e.chunk p).2,
    match e.wait p with
    | none => .entry
    | some a => .receipt (broadcastPosition a) (a.chunk p).2⟩

theorem position_refines (e : Edge) (hk : k.val = e.channel) (hr : r.val = e.rank)
    (hj : j.val = e.step) :
    ∃ pos, scenario.compile.broadcast.position k r j = ok pos ∧
      PosIs pos (broadcastPosition e) := by
  exact ⟨_,rfl,rfl,hk,hr,hj⟩

theorem key_refines (stamp : Stamp) (e : Edge)
    (hk : k.val = e.channel) (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ key, scenario.compile.broadcast.key stamp k r j = ok key ∧
      KeyIs stamp key (broadcastPosition e) := by
  obtain ⟨pos,call,spec⟩ := position_refines e hk hr hj
  exact ⟨_,by simp only [scenario.compile.broadcast.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key,call,bind_ok],pos,rfl,spec⟩

abbrev Roots (ops : scenario.compile.stages.Entries T E) (entries : T)
    (p : Profile) (ent : Nat → core.result.Result Waits E) :=
  ∀ r : U32, r.val < p.ranks → ops.entry entries r = ok (ent r.val)

theorem emit (h : Setup p key stamp S) (he : e ∈ edges p) {t : U32}
    (hk : k.val = e.channel) (hr : r.val = e.rank) (hj : j.val = e.step) (ht : t.val = e.target p)
    {off b : U64} (ho : off.val = (e.chunk p).1) (hb : b.val = (e.chunk p).2) (w : Waits)
    {flows : alloc.vec.Vec Flow} (room : flows.val.length < Usize.max) :
    ∃ pos target f out, scenario.compile.broadcast.position k r j = ok pos ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
        (UScalar.cast .Usize t) = ok target ∧
      scenario.compile.stages.stage key stamp pos target (off, b) w = ok f ∧
      alloc.vec.Vec.push flows f = ok out ∧ out.val = flows.val ++ [f] ∧
      Encodes key S (specOf key S.val (parameters p)) stamp (stage p e) w f := by
  obtain ⟨pos,hp,spec⟩ := position_refines e hk hr hj
  have idx : (UScalar.cast .Usize t).val = e.target p := by rw [U32.cast_Usize_val_eq,ht]
  have hi := vec_index_u64 key.sources (UScalar.cast .Usize t)
    (by rw [idx,h.sources]; exact target_lt h.valid he)
  rw [idx] at hi
  obtain ⟨f,hf,enc⟩ := stage_spec key S h.bytes (parameters p) stamp (stage p e) pos
    key.sources.val[e.target p]! off b w spec ho hb rfl
    (by rw [h.sources]; exact (mem_edges.mp he).2.1)
  obtain ⟨out,push,val⟩ := push_spec flows f room
  exact ⟨pos,_,f,out,hp,hi,hf,push,val,enc⟩

theorem relay (stamp : Stamp) {k prev dist : U32}
    (hk : k.val = e.channel) (later : e.rank ≠ p.root)
    (hp : prev.val = predecessor (p.ring e.channel) p.ranks e.rank)
    (hd : dist.val = distance (p.ring e.channel) p.ranks p.root e.rank)
    {b : U64} (hb : b.val = (e.chunk p).2) :
    ∃ x, scenario.compile.broadcast.key stamp k prev dist = ok x ∧
      WaitsAre stamp ent (stage p e) (.None,.One x,b) := by
  let a : Edge := ⟨e.channel,prev.val,dist.val⟩
  have hw : e.wait p = some a := by simp [Edge.wait,received,later,a,hp,hd]
  obtain ⟨x,run,matchKey⟩ := key_refines stamp a hk (r := prev) rfl (j := dist) rfl
  refine ⟨x,run,?_⟩
  simp only [WaitsAre,stage,hw]
  exact ⟨x,trivial,rfl,matchKey,hb⟩

/-- Every scalar update in the sender loop is a successor of a
bounded rank or a bounded hop. -/
theorem next_word {x : U32} {bound : Nat} (lo : x.val < bound) (hi : bound < 2^32) :
    ∃ y : U32, x + 1#u32 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y,call,value⟩ := success (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))
  exact ⟨y,call,value⟩

end BroadcastCompiler
