import Proof.Broadcast.Parameters
import Proof.Collective.Layout

/-! A rank reads two positions and two neighbors. With one implicit
channel all four coordinates are the rank indices themselves. Every
intermediate fits in the widened word, including the subtraction at the wrap. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof

abbrev Channel := scenario.compile.broadcast.Channel

structure Lane (p : Profile) (k : Nat) (lane : Channel) : Prop where
  order : lane.order.val.map (·.val) = p.ring k
  size : lane.positions.val.length = p.ranks
  pos : ∀ r < p.ranks, lane.positions.val[r]!.val = (p.ring k).idxOf r

structure Channels (p : Profile) (sl : Slice Channel) : Prop where
  implicit : sl.val = [] → p.rings = [List.range p.ranks]
  explicit : sl.val ≠ [] → sl.val.length = p.rings.length ∧
    ∀ k (hk : k < sl.val.length), Lane p k sl.val[k]

structure Shape (p : Profile) (key : Key) : Prop where
  valid : p.valid = true
  op : key.algorithm = .Broadcast
  ranks : key.flow_count.val = p.ranks
  table : ∃ root lanes, key.shape = some (.Broadcast root lanes) ∧
    root.val = p.root ∧ Channels p (alloc.vec.Vec.deref lanes)

structure Setup (p : Profile) (key : Key) (stamp : Stamp) (S : U64) : Prop
    extends Shape p key where
  size : stamp.group_size.val = p.ranks
  sources : key.sources.length = p.ranks
  bytes : key.traffic.termination = .Bytes S
  total : S.val = p.total
  chunk : key.chunk = .EqualRemainderLast

variable {p : Profile} {key : Key} {lanes : Slice Channel} {k n r root : U32}

theorem Shape.alg (h : Shape p key) : algOf key.algorithm = .broadcast := by
  rw [h.op]; rfl

theorem Shape.empty (h : Shape p key) : channelsOf key = [] := by
  obtain ⟨_,_,table,_,_⟩ := h.table
  simp [channelsOf,table]

theorem Shape.plan (h : Shape p key) :
    ∃ root lanes, scenario.compile.broadcast.plan key = ok (root, lanes) ∧
      root.val = p.root ∧ Channels p lanes := by
  obtain ⟨root,lanes,table,hr,hc⟩ := h.table
  exact ⟨root,_, by simp [scenario.compile.broadcast.plan,table],hr,hc⟩

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

private theorem narrow {x : U64} (small : x.val < 2^32) :
    (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

private theorem rotate (i start n : U32) (hi : i.val < n.val) (hs : start.val < n.val) :
    ∃ a b c d e f g u : U64,
      UScalar.cast .U64 i + 1#u64 = ok a ∧ a % UScalar.cast .U64 n = ok b ∧
      UScalar.cast .U64 n - 1#u64 = ok c ∧ UScalar.cast .U64 i + c = ok d ∧
      d % UScalar.cast .U64 n = ok e ∧ UScalar.cast .U64 i + UScalar.cast .U64 n = ok f ∧
      f - UScalar.cast .U64 start = ok g ∧ g % UScalar.cast .U64 n = ok u ∧
      (UScalar.cast .U32 b).val = (i.val + 1) % n.val ∧
      (UScalar.cast .U32 e).val = (i.val + (n.val-1)) % n.val ∧
      (UScalar.cast .U32 u).val = (i.val + n.val - start.val) % n.val := by
  have nz : (UScalar.cast .U64 n).val ≠ 0 := by rw [widen]; omega
  obtain ⟨a,ha,av⟩ := success (U64.add_spec (x := UScalar.cast .U64 i) (y := 1#u64)
    (by rw [widen]; scalar_tac))
  obtain ⟨b,hb,bv⟩ := success (U64.rem_spec a (y := UScalar.cast .U64 n) nz)
  obtain ⟨c,hc,cv,-⟩ := success (U64.sub_spec (x := UScalar.cast .U64 n) (y := 1#u64)
    (by rw [widen]; scalar_tac))
  rw [widen] at cv
  obtain ⟨d,hd,dv⟩ := success (U64.add_spec (x := UScalar.cast .U64 i) (y := c)
    (by rw [widen,cv]; scalar_tac))
  obtain ⟨e,he,ev⟩ := success (U64.rem_spec d (y := UScalar.cast .U64 n) nz)
  obtain ⟨f,hf,fv⟩ := success (U64.add_spec (x := UScalar.cast .U64 i) (y := UScalar.cast .U64 n)
    (by rw [widen,widen]; scalar_tac))
  rw [widen,widen] at fv
  obtain ⟨g,hg,gv,-⟩ := success (U64.sub_spec (x := f) (y := UScalar.cast .U64 start)
    (by rw [widen,fv]; omega))
  obtain ⟨u,hu,uv⟩ := success (U64.rem_spec g (y := UScalar.cast .U64 n) nz)
  have bound (x : Nat) : x % n.val < 2^32 :=
    lt_trans (Nat.mod_lt x (by omega)) (by scalar_tac)
  refine ⟨a,b,c,d,e,f,g,u,ha,hb,hc,hd,he,hf,hg,hu,?_,?_,?_⟩
  · rw [narrow (by rw [bv,widen]; exact bound _),bv,av,widen,widen]; rfl
  · rw [narrow (by rw [ev,widen]; exact bound _),ev,dv,widen,widen,cv]; rfl
  · rw [narrow (by rw [uv,widen]; exact bound _),uv,gv,fv,widen,widen]

/-- Use the actual successor in each channel. This excludes exactly
the return to the declared root, independent of the source index. -/
theorem forwards_refines (peer root : U32) :
    scenario.compile.broadcast.forwards peer root = ok (decide (peer.val ≠ root.val)) := by
  rw [scenario.compile.broadcast.forwards,Result.ok.injEq,Bool.eq_iff_iff]
  simp only [bne_iff_ne,decide_eq_true_eq,ne_eq,UScalar.eq_equiv]

theorem stop_iff (peer root : U32) (p : Profile) (k r : Nat)
    (hv : peer.val = successor (p.ring k) p.ranks r) (hr : root.val = p.root) :
    scenario.compile.broadcast.forwards peer root = ok false ↔ sent p k r = none := by
  rw [forwards_refines, hv, hr]
  simp [sent]

private theorem read_position {lane : Channel} (h : Lane p k.val lane) (hr : r.val < p.ranks) :
    ∃ i, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
      lane.positions (UScalar.cast .Usize r) = ok i ∧ i.val = (p.ring k.val).idxOf r.val := by
  have ix := vec_index lane.positions (UScalar.cast .Usize r)
    (by rw [U32.cast_Usize_val_eq,h.size]; exact hr)
  rw [U32.cast_Usize_val_eq] at ix
  exact ⟨_,by rw [alloc.vec.Vec.index_slice_index,ix],h.pos _ hr⟩

private theorem read_rank {lane : Channel} (h : Lane p k.val lane)
    (perm : (p.ring k.val).Perm (List.range p.ranks)) (hr : r.val < p.ranks) :
    ∃ i, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
      lane.order (UScalar.cast .Usize r) = ok i ∧ i.val = (p.ring k.val).getD r.val r.val := by
  have len := ring_length perm
  rw [← h.order, List.length_map] at len
  have ix := vec_index lane.order (UScalar.cast .Usize r)
    (by rw [U32.cast_Usize_val_eq,len]; exact hr)
  rw [U32.cast_Usize_val_eq] at ix
  refine ⟨_,by rw [alloc.vec.Vec.index_slice_index,ix],?_⟩
  have bound : r.val < lane.order.val.length := by omega
  simp [← h.order,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem bound]

theorem Channels.identity (h : Channels p lanes) (emp : lanes.val = [])
    (hk : k.val < p.rings.length) : p.ring k.val = List.range p.ranks := by
  have he := h.implicit emp
  rw [he, List.length_singleton] at hk
  simp [Profile.ring, he, show k.val = 0 by omega]

theorem channels_refines (h : p.valid = true) (ch : Channels p lanes) :
    ∃ c, scenario.compile.broadcast.channels lanes = ok c ∧ c.val = p.rings.length := by
  by_cases emp : lanes.val = []
  · exact ⟨1#u32,by simp [scenario.compile.broadcast.channels,Slice.length,emp],
      by rw [ch.implicit emp]; rfl⟩
  have len := (ch.explicit emp).1
  refine ⟨UScalar.cast .U32 (Slice.len lanes),?_,?_⟩
  · simp [scenario.compile.broadcast.channels,Slice.length,emp]
  · have lv : (Slice.len lanes).val = p.rings.length := by simp [Slice.len,len]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [lv]; have := channel_bound h; scalar_tac),lv]

private theorem lane_read (ch : Channels p lanes) (emp : lanes.val ≠ [])
    (hk : k.val < p.rings.length) :
    ∃ lane, Slice.index_usize lanes (UScalar.cast .Usize k) = ok lane ∧ Lane p k.val lane := by
  obtain ⟨len,table⟩ := ch.explicit emp
  obtain ⟨lane,read,h⟩ := success (Slice.index_usize_spec lanes (UScalar.cast .Usize k)
    (by rw [U32.cast_Usize_val_eq,Slice.length,len]; exact hk))
  refine ⟨lane,read,?_⟩
  simp only [h,U32.cast_Usize_val_eq]
  exact table _ _

theorem hop_refines (h : p.valid = true) (ch : Channels p lanes) (hn : n.val = p.ranks)
    (rt : root.val = p.root) (hk : k.val < p.rings.length) (hr : r.val < p.ranks) :
    ∃ peer prev d, scenario.compile.broadcast.hop lanes n root k r = ok (peer,prev,d) ∧
      peer.val = successor (p.ring k.val) p.ranks r.val ∧
      prev.val = predecessor (p.ring k.val) p.ranks r.val ∧
      d.val = distance (p.ring k.val) p.ranks p.root r.val := by
  have perm := ring_perm h hk
  have hr0 := root_lt h
  have pos := ranks_pos h
  by_cases emp : lanes.val = []
  · obtain ⟨a,b,c,d,e,f,g,u,ha,hb,hc,hd,he,hf,hg,hu,bv,ev,uv⟩ :=
      rotate r root n (by omega) (by omega)
    rw [hn] at bv ev uv
    have ix : (List.range p.ranks).idxOf r.val = r.val := posOf_range hr
    have sr : (List.range p.ranks).idxOf p.root = p.root := posOf_range hr0
    refine ⟨UScalar.cast .U32 b,UScalar.cast .U32 e,UScalar.cast .U32 u,?_,?_⟩
    · simp only [scenario.compile.broadcast.hop,core.slice.Slice.is_empty,Slice.length,emp,
        List.length_nil,decide_true,bind_ok,uncurry_apply_pair,↓reduceIte,lift,ha,hb,hc,hd,he,hf,hg,hu]
    · rw [ch.identity emp hk,successor,predecessor,distance]
      rw [ix,sr,bv,ev,uv,rt]
      exact ⟨(rankAt_range (Nat.mod_lt _ pos)).symm,(rankAt_range (Nat.mod_lt _ pos)).symm,rfl⟩
  · obtain ⟨lane,read,hl⟩ := lane_read ch emp hk
    obtain ⟨i,ri,iv⟩ := read_position hl hr
    obtain ⟨start,rs,sv⟩ := read_position (r := root) hl (by omega)
    rw [rt] at sv
    obtain ⟨a,b,c,d,e,f,g,u,ha,hb,hc,hd,he,hf,hg,hu,bv,ev,uv⟩ := rotate i start n
      (by rw [iv,hn]; exact index_lt perm hr) (by rw [sv,hn]; exact index_lt perm hr0)
    rw [hn,iv] at bv ev uv
    obtain ⟨peer,rp,pv⟩ := read_rank (r := UScalar.cast .U32 b) hl perm
      (by rw [bv]; exact Nat.mod_lt _ pos)
    obtain ⟨prev,rq,qv⟩ := read_rank (r := UScalar.cast .U32 e) hl perm
      (by rw [ev]; exact Nat.mod_lt _ pos)
    have ne : core.slice.Slice.is_empty lanes = ok false := by simp [Slice.length,emp]
    refine ⟨peer,prev,UScalar.cast .U32 u,?_,?_,?_,?_⟩
    · simp only [scenario.compile.broadcast.hop,ne,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,lift,
        read,ri,rs,ha,hb,hc,hd,he,hf,hg,hu,rp,rq]
    · rw [pv,bv]; rfl
    · rw [qv,ev]; rfl
    · rw [uv,sv]; rfl

end BroadcastCompiler
