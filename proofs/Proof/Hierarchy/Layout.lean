import Proof.Hierarchy.Admission

/-! The two coordinate frames of an imported step. Both use the same
affine conversion back to a rank and an absolute block offset. -/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

variable {p : Profile} {e : Edge} {g s r j : U32} {total : U64}

theorem on_rail_refines (hg : g.val = p.localRanks) (hs : s.val = p.servers)
    (hj : j.val = e.step) :
    validate.hierarchy.on_rail g s e.gather j = ok (e.rail p) := by
  cases h : e.gather <;> simp [validate.hierarchy.on_rail,Edge.rail,h,hg,hs,hj]

structure HopMatches (p : Profile) (e : Edge) (x : validate.hierarchy.Hop) : Prop where
  target : x.target.val = e.target p
  source : x.source.val = (e.incoming p).rank
  offset : x.offset.val = (e.chunk p).1
  bytes : x.bytes.val = (e.chunk p).2
  rail : x.rail = e.rail p

private structure Frame (p : Profile) (e : Edge)
    (coord width first stride base : U32) (bytes : U64) : Prop where
  atRank : ∀ i, i * stride.val + first.val = e.atCoord p i
  pos : coord.val = e.coord p
  dim : width.val = e.width p
  small : base.val + e.owner p < 2^32
  offset : (base.val + e.owner p) * bytes.val = (e.chunk p).1
  size : bytes.val = (e.chunk p).2

private theorem frame (h : p.fits = true) (he : e ∈ edges p)
    (hg : g.val = p.localRanks) (hs : s.val = p.servers)
    (ht : total.val = p.total) (hr : r.val = e.rank) :
    ∃ coord width first stride base bytes,
      (if e.rail p then do
        let i ← r / g
        let j ← r % g
        let a ← j * s
        let n ← g * s
        let b ← total / UScalar.cast .U64 n
        ok (i,s,j,g,a,b)
      else do
        let j ← r % g
        let i ← r / g
        let a ← i * g
        let b ← total / UScalar.cast .U64 g
        ok (j,g,a,1#u32,0#u32,b)) = ok (coord,width,first,stride,base,bytes) ∧
      Frame p e coord width first stride base bytes := by
  have pos := ((fits_iff p).mp h).1
  have fit := ((fits_iff p).mp h).2.2.1
  have own := owner_lt he
  have nz : g.val ≠ 0 := by omega
  obtain ⟨i,d,iv⟩ := success (U32.div_spec r nz)
  obtain ⟨j,m,jv⟩ := success (U32.rem_spec r nz)
  rw [hr,hg] at iv jv
  split
  · rename_i rail
    have product : g.val * s.val = p.ranks := by rw [hg,hs];rfl
    have bound : j.val * s.val + e.owner p < p.ranks := by
      rw [jv,hs]
      exact flatten_lt (Nat.mod_lt _ pos) (by simpa [Edge.width,rail] using own)
    obtain ⟨a,base,av⟩ := success (U32.mul_spec (x := j) (y := s) (by scalar_tac))
    obtain ⟨n,mul,nv⟩ := success (U32.mul_spec (x := g) (y := s) (by scalar_tac))
    have positive := ranks_pos h
    obtain ⟨b,am,bv⟩ := success (U64.div_spec total (y := UScalar.cast .U64 n)
      (by rw [widen,nv,product]; omega))
    rw [ht,widen,nv,product] at bv
    refine ⟨i,s,j,g,a,b,by simp only [d,m,base,mul,am,bind_ok],?_,?_,?_,?_,?_,?_⟩
    · intro x; simp [Edge.atCoord,rail,hg,jv]
    · simpa [Edge.coord,rail] using iv
    · simpa [Edge.width,rail] using hs
    · omega
    · simp [Edge.chunk,rail,bv,av,jv,hs]
    · simp [Edge.chunk,rail,bv]
  · rename_i rail
    have bound : i.val * g.val ≤ e.rank := by rw [iv,hg]; exact Nat.div_mul_le_self _ _
    have lt := (mem_edges.mp he).1
    obtain ⟨a,base,av⟩ := success (U32.mul_spec (x := i) (y := g) (by scalar_tac))
    obtain ⟨b,am,bv⟩ := success (U64.div_spec total (y := UScalar.cast .U64 g)
      (by rw [widen];exact nz))
    rw [ht,widen,hg] at bv
    have bound := local_bound h
    have off : e.owner p < p.localRanks := by simpa [Edge.width,rail] using own
    refine ⟨j,g,a,1#u32,0#u32,b,by simp only [m,d,base,am,bind_ok],?_,?_,?_,?_,?_,?_⟩
    · intro x; simp [Edge.atCoord,rail,av,iv,hg,Nat.add_comm]
    · simpa [Edge.coord,rail] using jv
    · simpa [Edge.width,rail] using hg
    · change 0 + e.owner p < 2^32; omega
    · simp [Edge.chunk,rail,bv]
    · simp [Edge.chunk,rail,bv]


private theorem minus_prior (n q : U32) (pos : 0 < n.val) (valid : n.val ≤ q.val) :
    ∃ x, (do let t ← n - 1#u32; q - t) = ok x ∧ x.val = q.val - (n.val - 1) := by
  obtain ⟨a,dec,av,_⟩ := success (U32.sub_spec (x := n) (y := 1#u32) (by scalar_tac))
  obtain ⟨x,sub,xv,_⟩ := success (U32.sub_spec (x := q) (y := a) (by scalar_tac))
  exact ⟨x,by simp only [dec,bind_ok,sub],by rw [xv,av]; rfl⟩

private theorem index (h : p.fits = true) (hg : g.val = p.localRanks)
    (hs : s.val = p.servers) (hj : j.val = e.step) :
    ∃ i, (if e.gather then
            if e.rail p then
              if e.gather then ok j else
              if e.rail p then (do let t ← g - 1#u32; j - t) else ok j
            else (do let t ← s - 1#u32; j - t)
          else if e.gather then ok j else
          if e.rail p then (do let t ← g - 1#u32; j - t) else ok j) = ok i ∧
      i.val = e.index p := by
  obtain ⟨gp,sp,_⟩ := (fits_iff p).mp h
  cases gt : e.gather <;> cases rail : e.rail p <;>
    simp only [Edge.index,gt,rail,Bool.false_eq_true,↓reduceIte]
  · exact ⟨j,rfl,hj⟩
  · simp [Edge.rail,gt] at rail
    simpa only [hg,hj] using minus_prior g j (by omega) (by omega)
  · simp [Edge.rail,gt] at rail
    simpa only [hs,hj] using minus_prior s j (by omega) (by omega)
  · exact ⟨j,rfl,hj⟩

private theorem from_coord (h : p.fits = true) (he : e ∈ edges p)
    {x stride first : U32} (atRank : ∀ i, i * stride.val + first.val = e.atCoord p i)
    (hx : x.val < e.width p) :
    ∃ a t, x * stride = ok a ∧ a + first = ok t ∧ t.val = e.atCoord p x.val := by
  have lt := atCoord_lt h he hx
  rw [← atRank] at lt
  have fit := ((fits_iff p).mp h).2.2.1
  obtain ⟨a,mul,av⟩ := success (U32.mul_spec (x := x) (y := stride) (by scalar_tac))
  obtain ⟨t,add,tv⟩ := success (U32.add_spec (x := a) (y := first) (by scalar_tac))
  exact ⟨a,t,mul,add,by rw [tv,av,atRank]⟩


/-- For any admitted hop, all unchecked operations succeed. Both the peer
of this send and the peer for an inbound delivery use the same axis. -/
theorem hop_refines (h : p.fits = true) (he : e ∈ edges p)
    (hg : g.val = p.localRanks) (hs : s.val = p.servers)
    (ht : total.val = p.total) (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ x, validate.hierarchy.hop g s total e.gather r j = ok x ∧ HopMatches p e x := by
  obtain ⟨c,w,f,t,a,b,fr,ax⟩ := frame h he hg hs ht hr
  obtain ⟨i,idx,iv⟩ := index h hg hs hj
  have shift : ∃ u : U32, (if e.gather then ok 1#u32 else ok 0#u32) = ok u ∧
      u.val = if e.gather then 1 else 0 := by
    split
    · exact ⟨1#u32,rfl,rfl⟩
    · exact ⟨0#u32,rfl,rfl⟩
  obtain ⟨u,sh,uv⟩ := shift
  have cb : c.val < w.val := by rw [ax.pos,ax.dim]; exact coord_lt h he
  have wb : w.val < 65536 := by
    rw [ax.dim,Edge.width]
    split
    · exact server_bound h
    · exact local_bound h
  have ib : i.val < w.val := by rw [iv,ax.dim]; exact (index_bounds he).2
  have ub : u.val ≤ 1 := by rw [uv]; split <;> decide
  have nz : w.val ≠ 0 := by omega
  obtain ⟨k,plus,kv⟩ := success (U32.add_spec (x := c) (y := w) (by scalar_tac))
  obtain ⟨v,add,vv⟩ := success (U32.add_spec (x := k) (y := u) (by scalar_tac))
  obtain ⟨d,sub,dv,_⟩ := success (U32.sub_spec (x := v) (y := i) (by scalar_tac))
  obtain ⟨o,rem,ov⟩ := success (U32.rem_spec d nz)
  rw [dv,vv,kv,uv,iv,ax.pos,ax.dim] at ov
  change o.val = e.owner p at ov
  obtain ⟨succ,inc,sv⟩ := success (U32.add_spec (x := c) (y := 1#u32) (by scalar_tac))
  obtain ⟨y,nxt,yv⟩ := success (U32.rem_spec succ nz)
  obtain ⟨yt,target,ytMul,ytAdd,tv⟩ := from_coord h he ax.atRank
    (x := y) (by rw [← ax.dim,yv]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero nz))
  rw [yv,sv,ax.pos,ax.dim] at tv
  obtain ⟨pred,dec,pv,_⟩ := success (U32.sub_spec (x := k) (y := 1#u32) (by scalar_tac))
  obtain ⟨z,prev,zv⟩ := success (U32.rem_spec pred nz)
  obtain ⟨zt,source,ztMul,ztAdd,src⟩ := from_coord h he ax.atRank
    (x := z) (by rw [← ax.dim,zv]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero nz))
  rw [zv,pv,kv,ax.pos,ax.dim] at src
  have small := ax.small
  obtain ⟨q,base,qv⟩ := success (U32.add_spec (x := a) (y := o) (by scalar_tac))
  rw [ov] at qv
  have off : (UScalar.cast .U64 q).val * b.val = (e.chunk p).1 := by
    rw [widen,qv,ax.offset]
  have inBounds := (chunk_bounds h he).2
  have totalBound := ((fits_iff p).mp h).2.2.2.2.1
  obtain ⟨offset,mul,eq⟩ := success
    (U64.mul_spec (x := UScalar.cast .U64 q) (y := b) (by scalar_tac))
  refine ⟨⟨target,source,offset,b,e.rail p⟩,?_,tv,src,eq.trans off,ax.size,rfl⟩
  simp only [validate.hierarchy.hop,on_rail_refines hg hs hj,lift,bind_ok,fr,idx,sh]
  simp only [uncurry_apply_pair,bind_ok,plus,add,sub,rem,inc,nxt,ytMul,ytAdd,dec,prev,ztMul,ztAdd,base,mul]

end HierarchyProof
