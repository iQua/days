import Proof.Hierarchy.Geometry
import Proof.Collective.DependencySpec
import Proof.Collective.Expand

/-! The input count is determined by the preceding step's ring. This
also covers each dimension boundary and the turn from scatter to gather. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open DependencySpec (hierarchyPosition)

variable {p : Profile} {e a : Edge} {grid : Grid} {stride r j : U32} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

def stage (p : Profile) (stride : Nat) (e : Edge) : CollectiveSpec.Stage :=
  ⟨hierarchyPosition p stride e, e.target p, (e.chunk p).1, (e.chunk p).2,
    match e.waits p with
    | none => .entry
    | some (a,b) => .previous (hierarchyPosition p stride a)
        (hierarchyPosition p stride b) (b.chunk p).2⟩

theorem position_refines (h : Geometry p grid stride) (e : Edge)
    (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ pos, scenario.compile.hierarchy.position grid e.gather r j = ok pos ∧
      PosIs pos (hierarchyPosition p stride.val e) := by
  cases g : e.gather <;> simp [scenario.compile.hierarchy.position,
    PosIs,hierarchyPosition,g,h.channel,hr,hj,phaseOf]

theorem key_refines (h : Geometry p grid stride) (stamp : Stamp) (e : Edge)
    (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ key, scenario.compile.hierarchy.key stamp grid e.gather r j = ok key ∧
      KeyIs stamp key (hierarchyPosition p stride.val e) := by
  obtain ⟨pos,call,spec⟩ := position_refines h e hr hj
  exact ⟨_,by simp only [scenario.compile.hierarchy.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key,call,bind_ok],pos,rfl,spec⟩

abbrev Roots (ops : scenario.compile.stages.Entries T E) (entries : T)
    (p : Profile) (ent : Nat → core.result.Result Waits E) :=
  ∀ r : U32, r.val < p.ranks → ops.entry entries r = ok (ent r.val)

def WaitResult (stamp : Stamp) (ent : Nat → core.result.Result Waits E)
    (p : Profile) (stride : Nat) (e : Edge) : core.result.Result Waits E → Prop
  | .Ok w => WaitsAre stamp ent (stage p stride e) w
  | .Err err => (stage p stride e).waits = .entry ∧ ent e.rank = .Err err

private theorem internal (h : Geometry p grid stride) (he : e ∈ edges p)
    (hp : e.previous p = some a) (stamp : Stamp) (ht : S.val = p.total)
    (hr : r.val = e.rank) (hj : j.val = a.step) :
    ∃ dst src bytes x y, scenario.compile.hierarchy.on_rail grid a.gather j = ok (a.rail p) ∧
      scenario.compile.hierarchy.ring grid S (a.rail p) r = ok (dst,src,bytes) ∧
      scenario.compile.hierarchy.key stamp grid a.gather r j = ok x ∧
      scenario.compile.hierarchy.key stamp grid a.gather src j = ok y ∧
      WaitResult stamp ent p stride.val e (.Ok (.One x,.One y,bytes)) := by
  obtain ⟨ha,ar,_⟩ := previous_mem he hp
  have hra := hr.trans ar.symm
  obtain ⟨dst,src,bytes,exch,_,source,size⟩ := ring_refines h ha hra ht
  obtain ⟨x,own,hx⟩ := key_refines h stamp a hra hj
  obtain ⟨y,receipt,hy⟩ := key_refines h stamp (a.incoming p) source hj
  refine ⟨_,_,_,x,y,axis_refines h a hj,exch,own,receipt,?_⟩
  simp only [WaitResult,WaitsAre,stage,Edge.waits,hp,Option.map_some]
  exact ⟨x,y,rfl,rfl,hx,hy,by rw [incoming_bytes];exact size⟩

theorem waits_refines (h : Geometry p grid stride) (he : e ∈ edges p)
    (roots : Roots ops entries p ent) (stamp : Stamp) (ht : S.val = p.total)
    (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ res, scenario.compile.hierarchy.waits ops entries stamp (grid,S)
      (e.gather,r,j) = ok res ∧ WaitResult stamp ent p stride.val e res := by
  unfold scenario.compile.hierarchy.waits
  by_cases later : j > 1#u32
  · obtain ⟨prev,sub,val,_⟩ := success (U32.sub_spec (x := j) (y := 1#u32) (by scalar_tac))
    have hi : 1 < e.step := by scalar_tac
    have hp : e.previous p = some { e with step := e.step - 1 } := by simp [Edge.previous, hi]
    obtain ⟨_,_,_,_,_,axis,exch,own,receipt,result⟩ :=
      internal (ent := ent) h he hp stamp ht hr (show prev.val = e.step - 1 by rw [val,hj];rfl)
    refine ⟨_,?_,result⟩
    simp only at axis own receipt
    simp only [later,↓reduceIte,sub,axis,exch,own,receipt,bind_ok,uncurry_apply_pair]
  · have hi : ¬ 1 < e.step := by scalar_tac
    cases g : e.gather
    · have hp : e.previous p = none := by simp [Edge.previous,hi,g]
      have en := roots r (by rw [hr];exact (mem_edges.mp he).1)
      have small : ¬ 1 < j.val := by omega
      refine ⟨ent r.val,by simp [small,en],?_⟩
      rw [hr]
      cases hx : ent e.rank <;>
        simp [WaitResult,WaitsAre,stage,Edge.waits,hp,hierarchyPosition,hx]
    · have hp : e.previous p = some ⟨false,e.rank,p.steps⟩ := by simp [Edge.previous,hi,g]
      obtain ⟨_,_,_,_,_,axis,exch,own,receipt,result⟩ :=
        internal (ent := ent) h he hp stamp ht hr h.steps
      refine ⟨_,?_,result⟩
      simp only at axis own receipt
      simp only [later,↓reduceIte,axis,exch,own,receipt,bind_ok,uncurry_apply_pair]

end HierarchyCompiler
