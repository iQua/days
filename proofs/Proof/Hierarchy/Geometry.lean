import Proof.Words
import Proof.Hierarchy.Volume
import Proof.Endpoints.Funs

/-! The compiler uses two quotient/remainder coordinates. Bound each
intermediate before identifying the two neighbors and the wire interval. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec
private theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

abbrev Grid := scenario.compile.hierarchy.Grid

structure Geometry (p : Profile) (grid : Grid) (stride : U32) : Prop where
  fits : p.fits = true
  lanes : grid.local.val = p.localRanks
  servers : grid.servers.val = p.servers
  steps : grid.steps.val = p.steps
  channel : grid.channel.val = p.channel stride.val

variable {p : Profile} {grid : Grid} {stride r j : U32} {e : Edge} {S : U64}

theorem axis_refines (h : Geometry p grid stride) (e : Edge) (hj : j.val = e.step) :
    scenario.compile.hierarchy.on_rail grid e.gather j = ok (e.rail p) := by
  have ge : j ≥ grid.local ↔ p.localRanks ≤ e.step := by
    rw [← hj, ← h.lanes]; scalar_tac
  cases hg : e.gather <;>
    simp [scenario.compile.hierarchy.on_rail, Edge.rail, hg, ge, UScalar.lt_equiv, hj, h.servers]

private theorem rotate (x w : U32) (lt : x.val < w.val) (small : w.val < 65536) :
    ∃ a n b c prev : U32, x + 1#u32 = ok a ∧ a % w = ok n ∧
      x + w = ok b ∧ b - 1#u32 = ok c ∧ c % w = ok prev ∧
      n.val = (x.val + 1) % w.val ∧ prev.val = (x.val + w.val - 1) % w.val := by
  obtain ⟨a,add,av⟩ := success (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))
  obtain ⟨n,next,nv⟩ := success (U32.rem_spec a (y := w) (by omega))
  obtain ⟨b,sum,bv⟩ := success (U32.add_spec (x := x) (y := w) (by scalar_tac))
  obtain ⟨c,sub,cv,-⟩ := success (U32.sub_spec (x := b) (y := 1#u32) (by scalar_tac))
  obtain ⟨u,prev,uv⟩ := success (U32.rem_spec c (y := w) (by omega))
  exact ⟨a,n,b,c,u,add,next,sum,sub,prev,by rw [nv,av]; rfl,by rw [uv,cv,bv]; rfl⟩

theorem ring_refines (h : Geometry p grid stride) (he : e ∈ edges p)
    (hr : r.val = e.rank) (ht : S.val = p.total) :
    ∃ dst src bytes, scenario.compile.hierarchy.ring grid S (e.rail p) r = ok (dst,src,bytes) ∧
      dst.val = e.target p ∧ src.val = (e.incoming p).rank ∧ bytes.val = (e.chunk p).2 := by
  have hf := h.fits
  have pg := ((fits_iff p).mp hf).1
  have pos := ranks_pos hf
  have small : p.ranks ≤ U32.max := le_trans (rank_limit hf) (by scalar_tac)
  have nz : grid.local.val ≠ 0 := by rw [h.lanes]; omega
  obtain ⟨lane,rem,lv⟩ := success (U32.rem_spec r nz)
  obtain ⟨server,div,sv⟩ := success (U32.div_spec r nz)
  rw [hr,h.lanes] at lv sv
  obtain ⟨hs,hl⟩ := coord_bounds hf (mem_edges.mp he).1
  have dst := target_lt hf he
  have src := (mem_edges.mp (incoming_mem hf he)).1
  cases rail : e.rail p <;> simp only [Edge.target,Edge.incoming,Edge.chunk,Edge.coord,
    Edge.atCoord,Edge.width,rail,Bool.false_eq_true,↓reduceIte] at dst src ⊢
  · obtain ⟨a,n,b,c,u,add,next,sum,sub,prev,nv,uv⟩ := rotate lane grid.local
      (by rw [lv,h.lanes]; exact hl) (by rw [h.lanes]; exact local_bound hf)
    rw [lv,h.lanes] at nv uv
    obtain ⟨base,mul,bv⟩ := success (U32.mul_spec (x := server) (y := grid.local)
      (by rw [sv,h.lanes]; omega))
    rw [sv,h.lanes] at bv
    obtain ⟨x,send,xv⟩ := success (U32.add_spec (x := base) (y := n) (by rw [bv,nv];omega))
    obtain ⟨y,recv,yv⟩ := success (U32.add_spec (x := base) (y := u) (by rw [bv,uv];omega))
    obtain ⟨z,size,zv⟩ := success (U64.div_spec S (y := UScalar.cast .U64 grid.local)
      (by rw [widen];exact nz))
    exact ⟨x,y,z, by simp only [scenario.compile.hierarchy.ring,rem,div,bind_ok,
      Bool.false_eq_true,↓reduceIte,add,next,sum,sub,prev,mul,send,recv,lift,size],
      by rw [xv,bv,nv], by rw [yv,bv,uv], by rw [zv,widen,ht,h.lanes]⟩
  · obtain ⟨a,n,b,c,u,add,next,sum,sub,prev,nv,uv⟩ := rotate server grid.servers
      (by rw [sv,h.servers];exact hs) (by rw [h.servers]; exact server_bound hf)
    rw [sv,h.servers] at nv uv
    obtain ⟨first,mul,fv⟩ := success (U32.mul_spec (x := n) (y := grid.local)
      (by rw [nv,h.lanes]; omega))
    obtain ⟨prior,pmul,pv⟩ := success (U32.mul_spec (x := u) (y := grid.local)
      (by rw [uv,h.lanes]; omega))
    rw [nv,h.lanes] at fv
    rw [uv,h.lanes] at pv
    obtain ⟨x,send,xv⟩ := success (U32.add_spec (x := first) (y := lane) (by rw [fv,lv]; omega))
    obtain ⟨y,recv,yv⟩ := success (U32.add_spec (x := prior) (y := lane) (by rw [pv,lv]; omega))
    obtain ⟨num,prod,numv⟩ := success (U32.mul_spec (x := grid.local) (y := grid.servers)
      (by rw [h.lanes,h.servers,← Profile.ranks]; omega))
    rw [h.lanes,h.servers,← Profile.ranks] at numv
    obtain ⟨z,size,zv⟩ := success (U64.div_spec S (y := UScalar.cast .U64 num)
      (by rw [widen,numv];omega))
    exact ⟨x,y,z, by simp only [scenario.compile.hierarchy.ring,rem,div,bind_ok,
      ↓reduceIte,add,next,sum,sub,prev,mul,pmul,send,recv,prod,lift,size],
      by rw [xv,fv,lv], by rw [yv,pv,lv], by rw [zv,widen,ht,numv]⟩


private theorem turning (h : p.fits = true) (he : e ∈ edges p) (x w i shift : U32)
    (hx : x.val = e.coord p) (hw : w.val = e.width p) (hi : i.val = e.index p)
    (hs : shift.val = if e.gather then 1 else 0) :
    ∃ a b c z : U32, x + w = ok a ∧ a + shift = ok b ∧ b - i = ok c ∧
      c % w = ok z ∧ z.val = e.owner p := by
  have lt := coord_lt h he
  have small : e.width p < 65536 := by
    unfold Edge.width
    split
    · exact server_bound h
    · exact local_bound h
  have sh : shift.val ≤ 1 := by rw [hs]; split <;> decide
  have ix := index_bounds he
  obtain ⟨a,add,av⟩ := success (U32.add_spec (x := x) (y := w) (by scalar_tac))
  obtain ⟨b,sum,bv⟩ := success (U32.add_spec (x := a) (y := shift) (by scalar_tac))
  obtain ⟨c,sub,cv,-⟩ := success (U32.sub_spec (x := b) (y := i) (by omega))
  obtain ⟨z,rem,zv⟩ := success (U32.rem_spec c (y := w) (by omega))
  exact ⟨a,b,c,z,add,sum,sub,rem,by rw [zv,cv,bv,av,hx,hw,hi,hs];rfl⟩

private theorem index_of_step (j d : U32) (later : Bool) (n : Nat)
    (positive : 0 < d.val) (pos : 0 < n)
    (eq : n = if later then j.val - (d.val - 1) else j.val) :
    ∃ i : U32, (if later then (do let m ← d - 1#u32; j - m) else ok j) = ok i ∧ i.val = n := by
  cases later
  · exact ⟨j,rfl,eq.symm⟩
  · change n = j.val - (d.val - 1) at eq
    obtain ⟨m,sub,mv,-⟩ := success (U32.sub_spec (x := d) (y := 1#u32) (by scalar_tac))
    change m.val = d.val - 1 at mv
    obtain ⟨i,idx,iv,-⟩ := success (U32.sub_spec (x := j) (y := m) (by omega))
    exact ⟨i,by simp [sub,idx],by omega⟩

theorem offset_refines (h : Geometry p grid stride) (he : e ∈ edges p)
    (hr : r.val = e.rank) (hj : j.val = e.step) {bytes : U64} (hb : bytes.val = (e.chunk p).2) :
    ∃ v, scenario.compile.hierarchy.offset grid e.gather (e.rail p) r j bytes = ok v ∧
      v.val = (e.chunk p).1 := by
  obtain ⟨pg,ps,_⟩ := (fits_iff p).mp h.fits
  have small : p.ranks ≤ U32.max := le_trans (rank_limit h.fits) (by scalar_tac)
  have lim : (e.chunk p).1 ≤ U64.max := by
    have bound := (chunk_bounds h.fits he).2
    have tot := ((fits_iff p).mp h.fits).2.2.2.2.1
    scalar_tac
  obtain ⟨lane,rem,lv⟩ := success (U32.rem_spec r (y := grid.local) (by rw [h.lanes];omega))
  rw [hr,h.lanes] at lv
  obtain ⟨shift,branch,sv⟩ : ∃ shift : U32,
      (if e.gather then ok 1#u32 else ok 0#u32) = ok shift ∧
      shift.val = (if e.gather then 1 else 0) := by
    cases e.gather <;> exact ⟨_,rfl,rfl⟩
  have mul (x : U32) (eq : x.val * bytes.val = (e.chunk p).1) :
      ∃ v, UScalar.cast .U64 x * bytes = ok v ∧ v.val = (e.chunk p).1 := by
    obtain ⟨v,prod,vv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 x) (y := bytes)
      (by rw [widen,eq]; exact lim))
    exact ⟨v,prod,by rw [vv,widen,eq]⟩
  cases rail : e.rail p
  · obtain ⟨i,idx,iv⟩ := index_of_step j grid.servers e.gather (e.index p)
      (h.servers.symm ▸ ps) (index_bounds he).1 (by simp [Edge.index,rail,hj,h.servers])
    obtain ⟨a,b,c,z,add,sum,sub,modl,zv⟩ := turning h.fits he lane grid.local i shift
      (by simp [Edge.coord,rail,lv]) (by simp [Edge.width,rail,h.lanes]) iv sv
    obtain ⟨v,prod,vv⟩ := mul z (by simp [zv,hb,Edge.chunk,rail])
    exact ⟨v,by simp only [scenario.compile.hierarchy.offset,rem,branch,idx,bind_ok,
      Bool.false_eq_true,↓reduceIte,add,sum,sub,modl,lift,prod],vv⟩
  · obtain ⟨i,idx,iv⟩ := index_of_step j grid.local (!e.gather) (e.index p)
      (h.lanes.symm ▸ pg) (index_bounds he).1 (by cases eg : e.gather <;>
        simp [Edge.index,rail,eg,hj,h.lanes])
    obtain ⟨server,div,tv⟩ := success (U32.div_spec r (y := grid.local) (by rw [h.lanes];omega))
    obtain ⟨a,b,c,z,add,sum,sub,modl,zv⟩ := turning h.fits he server grid.servers i shift
      (by simp [Edge.coord,rail,tv,hr,h.lanes]) (by simp [Edge.width,rail,h.servers]) iv sv
    have own : e.owner p < p.servers := by simpa [Edge.width,rail] using owner_lt he
    have bound := flatten_lt (coord_bounds h.fits (mem_edges.mp he).1).2 own
    unfold Profile.ranks at small
    obtain ⟨base,scale,bv⟩ := success (U32.mul_spec (x := lane) (y := grid.servers)
      (by rw [lv,h.servers];omega))
    obtain ⟨x,plus,xv⟩ := success (U32.add_spec (x := base) (y := z)
      (by rw [bv,lv,h.servers,zv];omega))
    obtain ⟨v,prod,vv⟩ := mul x (by simp [xv,bv,lv,h.servers,zv,hb,Edge.chunk,rail])
    refine ⟨v,?_,vv⟩
    simp only [scenario.compile.hierarchy.offset,rem,branch,bind_ok,↓reduceIte]
    cases eg : e.gather <;> simp only [eg,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] at idx ⊢ <;> simp only [idx,bind_ok,scale,div,add,sum,sub,modl,plus,lift,prod]

end HierarchyCompiler
