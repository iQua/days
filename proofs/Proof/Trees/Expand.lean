import Proof.Trees.Gates

/-! Refinement through the compiler entry point. The compiler emits each reduction
immediately before the inverse broadcast. Every flow records the spec endpoints,
priority, interval, transport, stage identity, release waits and delivery total. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (treePosition)

/-- The declarations bound to a lowered collective. -/
structure Setup (p : Profile) (key : Key) (c : U32) (bs : alloc.vec.Vec Branch)
    (stamp : Stamp) (S : U64) : Prop extends Shape p key c bs where
  size : stamp.group_size.val = p.ranks
  sources : key.sources.length = p.ranks
  bytes : key.traffic.termination = .Bytes S
  total : S.val = p.total
  chunk : key.chunk = .EqualRemainderLast

/-- The common encoder reads only the position, target and byte interval of the
shared stage structure. The tree-specific waits are specified by WaitsFor. -/
def Message (p : Profile) (key : Key) (S : U64) (stamp : Stamp) (e : Edge)
    (w : Waits) (f : Flow) : Prop :=
  ∀ unused : CollectiveSpec.Waits,
    Encodes key S (specOf key S.val (p.channels :: p.heads)) stamp
      ⟨treePosition p e, e.target p, (e.stripe p).1, (e.stripe p).2, unused⟩ w f

inductive Lowered {E : Type} (p : Profile) (key : Key) (S : U64) (stamp : Stamp)
    (ent : Nat → core.result.Result Waits E) (overflow : E) :
    List Edge → List Flow → core.result.Result (List Flow) E → Prop
  | done (flows : List Flow) : Lowered p key S stamp ent overflow [] flows (.Ok flows)
  | push {e : Edge} {rest : List Edge} {xs : List Flow} {w : Waits} {f : Flow}
      {res : core.result.Result (List Flow) E} :
      WaitsFor stamp p ent overflow e (.Ok w) → Message p key S stamp e w f →
      Lowered p key S stamp ent overflow rest (xs ++ [f]) res →
      Lowered p key S stamp ent overflow (e :: rest) xs res
  | refuse {e : Edge} {rest : List Edge} {xs : List Flow} {err : E} :
      WaitsFor stamp p ent overflow e (.Err err) →
      Lowered p key S stamp ent overflow (e :: rest) xs (.Err err)

variable {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch} {stamp : Stamp}
    {S : U64} {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
    {ent : Nat → core.result.Result Waits E} {overflow : E}

theorem Lowered.length {es : List Edge} {xs ys : List Flow}
    (h : Lowered p key S stamp ent overflow es xs (.Ok ys)) :
    ys.length = xs.length + es.length := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) E) = r at h
  induction h with
  | done => cases hr; simp
  | push _ _ _ ih => have := ih hr; simp at this ⊢; omega
  | refuse => cases hr

theorem Lowered.append {es fs : List Edge} {xs ys : List Flow} {res}
    (h : Lowered p key S stamp ent overflow es xs (.Ok ys))
    (rest : Lowered p key S stamp ent overflow fs ys res) :
    Lowered p key S stamp ent overflow (es ++ fs) xs res := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) E) = r at h
  induction h with
  | done => cases hr; exact rest
  | push hw hm _ ih => exact .push hw hm (ih hr)
  | refuse => cases hr

theorem Lowered.stop {es : List Edge} {xs : List Flow} {err : E}
    (h : Lowered p key S stamp ent overflow es xs (.Err err)) (fs : List Edge) :
    Lowered p key S stamp ent overflow (es ++ fs) xs (.Err err) := by
  generalize hr : (core.result.Result.Err err : core.result.Result (List Flow) E) = r at h
  induction h with
  | done => cases hr
  | push hw hm _ ih => exact .push hw hm (ih hr)
  | refuse hw => cases hr; exact .refuse hw

theorem emit_spec (h : Setup p key c bs stamp S) (k r t : U32)
    (e : Edge) (he : e ∈ edges p) (hk : k.val = e.channel) (hr : r.val = e.source p)
    (ht : t.val = e.target p) (chunk : U64 × U64)
    (hc : (chunk.1.val, chunk.2.val) = e.stripe p) (w : Waits)
    (flows : alloc.vec.Vec Flow) (room : flows.val.length < Usize.max) :
    ∃ pos target f out, scenario.compile.trees.position stamp.group_size k r t e.down = ok pos ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
        (UScalar.cast .Usize t) = ok target ∧
      scenario.compile.stages.stage key stamp pos target chunk w = ok f ∧
      alloc.vec.Vec.push flows f = ok out ∧ out.val = flows.val ++ [f] ∧ Message p key S stamp e w f := by
  obtain ⟨src, dst, _⟩ := endpoints h.valid he
  obtain ⟨pos, hpos, hp⟩ := position_spec stamp.group_size k r t e h.valid he h.size hk hr ht
  have idx : (UScalar.cast .Usize t).val = e.target p := by rw [U32.cast_Usize_val_eq, ht]
  have hi := vec_index_u64 key.sources (UScalar.cast .Usize t) (by rw [idx, h.sources]; exact dst)
  rw [idx] at hi
  obtain ⟨f, hf, enc⟩ := stage_spec key S h.bytes (p.channels :: p.heads) stamp
    ⟨treePosition p e, e.target p, (e.stripe p).1, (e.stripe p).2, .entry⟩ pos
    key.sources.val[e.target p]! chunk.1 chunk.2 w hp (congrArg Prod.fst hc) (congrArg Prod.snd hc)
    rfl (by rw [h.sources]; exact src)
  obtain ⟨out, hpush, ov⟩ := push_spec flows f room
  exact ⟨pos, _, f, out, hpos, hi, hf, hpush, ov, fun _ => enc⟩

def remaining (p : Profile) (k first : Nat) : List Edge :=
  ((List.range' first (p.ranks - first)).filter fun r => r != root p k).flatMap fun r =>
    [⟨false,k,r⟩, ⟨true,k,r⟩]

theorem remaining_next (k r : Nat) (hr : r < p.ranks) :
    remaining p k r =
      if r = root p k then remaining p k (r+1)
      else ⟨false,k,r⟩ :: ⟨true,k,r⟩ :: remaining p k (r+1) := by
  unfold remaining
  rw [show p.ranks - r = p.ranks - (r + 1) + 1 by omega, List.range'_succ]
  by_cases he : r = root p k <;> simp [he]

theorem same_slot (h : Shape p key c bs) (n k r : U32) (hn : n.val = p.ranks)
    (hr : r.val < p.ranks) {m base : U32} (hm : k % 2#u32 = ok m) (hb : m * n = ok base) :
    ∃ i b, base + r = ok i ∧
      Slice.index_usize (alloc.vec.Vec.deref bs) (UScalar.cast .Usize i) = ok b ∧
      Packed b p k.val r.val := by
  obtain ⟨m', base', i, b, hm', hb', hi, read, pack⟩ := branch_at h n k r hn hr
  rw [hm] at hm'
  simp only [Result.ok.injEq] at hm'; subst m'
  rw [hb] at hb'
  simp only [Result.ok.injEq] at hb'; subst base'
  exact ⟨i,b,hi,read,pack⟩


set_option maxHeartbeats 1600000 in
theorem stripe_loop_spec (h : Setup p key c bs stamp S) (hE : EntriesOk ops entries p ent overflow)
    (k : U32) (hk : k.val < p.channels) (m base : U32) (hm : k % 2#u32 = ok m)
    (hb : m * stamp.group_size = ok base) (off bytes : U64)
    (hc : (off.val, bytes.val) = CollectiveSpec.block p.total p.channels k.val) :
    ∀ (r : U32) (flows : alloc.vec.Vec Flow), r.val ≤ p.ranks →
      flows.val.length + (remaining p k.val r.val).length ≤ Usize.max →
      ∃ res, scenario.compile.trees.stripe_loop ops flows entries k (off, bytes) key
          (alloc.vec.Vec.deref bs) stamp.collective stamp.duplicate_ordinal stamp.collective_id
          stamp.group_size stamp.group_size base r = ok res ∧
        Lowered p key S stamp ent overflow (remaining p k.val r.val) flows.val (vals res) := by
  intro r flows hr room
  have hn := h.size
  rw [scenario.compile.trees.stripe_loop.eq_def]
  by_cases lt : r.val < p.ranks
  · have live : r < stamp.group_size := by scalar_tac
    obtain ⟨i,b,hi,read,pack⟩ := same_slot h.toShape stamp.group_size k r hn lt hm hb
    obtain ⟨j,hj,jv⟩ := success (UScalar.add_spec (x := r) (y := 1#u32) (by scalar_tac))
    simp at jv
    rw [remaining_next _ _ lt, ← jv] at room ⊢
    have root_iff : b.parent = r ↔ r.val = root p k.val := by
      rw [UScalar.eq_equiv, pack.1, parent_eq_self h.valid]
    have eta : scenario.compile.stages.Stamp.mk stamp.collective stamp.duplicate_ordinal
        stamp.collective_id stamp.group_size = stamp := rfl
    simp only [live, ↓reduceIte, hi, lift, bind_ok, read, bne_iff_ne, eta]
    by_cases root : r.val = root p k.val
    · have eq := root_iff.mpr root
      rw [ite_eq_left root] at room ⊢
      obtain ⟨res, ho, run⟩ := stripe_loop_spec h hE k hk m base hm hb off bytes hc
        j flows (by omega) room
      exact ⟨res, by simp only [eq, ne_eq, not_true_eq_false, ↓reduceIte, hj, bind_ok, ho], run⟩
    have ne : b.parent ≠ r := mt root_iff.mp root
    rw [ite_eq_right root] at room ⊢
    simp only [List.length_cons] at room
    rw [ite_eq_left ne]
    let up : Edge := ⟨false, k.val, r.val⟩
    let down : Edge := ⟨true, k.val, r.val⟩
    have ue : up ∈ edges p := mem_edges.mpr ⟨hk, lt, root⟩
    have de : down ∈ edges p := mem_edges.mpr ⟨hk, lt, root⟩
    have us : bytes.val = (up.stripe p).2 := congrArg Prod.snd hc
    obtain ⟨u, hu, wu⟩ := waits_spec hn h.valid h.fits hE up ue b pack k r rfl rfl bytes us
    simp only [up] at hu
    cases u with
    | Err err =>
      exact ⟨.Err err, by simp [hu, core.result.Result.Insts.CoreOpsTry.branch, branch_err],
        .refuse wu⟩
    | Ok w =>
      obtain ⟨pos,tgt,f,flows1,hpos,htgt,hf,hpush,pv,enc⟩ :=
        emit_spec h k r b.parent up ue rfl rfl pack.1 (off,bytes) hc w flows (by omega)
      simp only [up] at hpos
      have pl : b.parent.val < p.ranks := by
        rw [pack.1]; exact parent_lt h.valid k.val lt
      obtain ⟨l,head,hl,readp,ph⟩ := same_slot h.toShape stamp.group_size k b.parent hn pl hm hb
      rw [pack.1] at ph
      obtain ⟨d, hd, wd⟩ := waits_spec hn h.valid h.fits hE down de head ph k b.parent
        rfl pack.1 bytes us
      simp only [down] at hd
      cases d with
      | Err err =>
        refine ⟨.Err err, ?_, .push wu enc (.refuse wd)⟩
        simp [hu, core.result.Result.Insts.CoreOpsTry.branch, hpos, htgt, hf, hpush, hl, readp,
          hd, branch_err]
      | Ok w' =>
        obtain ⟨pos',tgt',f',flows2,hpos',htgt',hf',hpush',pv',enc'⟩ :=
          emit_spec h k b.parent r down de rfl pack.1 rfl (off,bytes) hc w' flows1
            (by rw [pv, List.length_append]; simp; omega)
        simp only [down] at hpos'
        obtain ⟨res, ho, run⟩ := stripe_loop_spec h hE k hk m base hm hb off bytes hc
          j flows2 (by omega) (by rw [pv', pv]; simp only [List.length_append, List.length_singleton]; omega)
        refine ⟨res, ?_, .push wu enc (.push wd enc' ?_)⟩
        · simp [hu, core.result.Result.Insts.CoreOpsTry.branch, hpos, htgt, hf, hpush, hl, readp,
            hd, hpos', htgt', hf', hpush', hj, ho]
        · rw [pv', pv] at run; exact run
  · have stop : ¬r < stamp.group_size := by scalar_tac
    refine ⟨.Ok flows, by simp only [stop, ↓reduceIte], ?_⟩
    rw [show remaining p k.val r.val = [] by simp [remaining, show p.ranks - r.val = 0 by omega]]
    exact .done _
termination_by r => p.ranks - r.val
decreasing_by all_goals (simp at jv; omega)


theorem stripe_spec (h : Setup p key c bs stamp S) (hE : EntriesOk ops entries p ent overflow)
    (k : U32) (hk : k.val < p.channels) (off bytes : U64)
    (hc : (off.val, bytes.val) = CollectiveSpec.block p.total p.channels k.val)
    (flows : alloc.vec.Vec Flow) (room : flows.val.length + (remaining p k.val 0).length ≤ Usize.max) :
    ∃ res, scenario.compile.trees.stripe ops flows (key, alloc.vec.Vec.deref bs, stamp)
      entries k (off, bytes) = ok res ∧
      Lowered p key S stamp ent overflow (remaining p k.val 0) flows.val (vals res) := by
  have n := (bounds h.fits).1
  obtain ⟨m,base,_,_,hm,hb,_⟩ := branch_at h.toShape stamp.group_size k 0#u32 h.size (by simp; omega)
  obtain ⟨res, ho, run⟩ := stripe_loop_spec h hE k hk m base hm hb off bytes hc
    0#u32 flows (by simp) room
  exact ⟨res, by simp only [uncurry_apply_pair, scenario.compile.trees.stripe, hm, hb, bind_ok, ho], run⟩

def stripes (p : Profile) (first : Nat) : List Edge :=
  (List.range' first (p.channels - first)).flatMap fun k => remaining p k 0

theorem stripes_zero (p : Profile) : stripes p 0 = edges p := by
  simp [stripes, remaining, edges, List.range_eq_range']

theorem stripes_next {k : Nat} (hk : k < p.channels) :
    stripes p k = remaining p k 0 ++ stripes p (k+1) := by
  unfold stripes
  rw [show p.channels - k = p.channels - (k + 1) + 1 by omega, List.range'_succ,
    List.flatMap_cons]

theorem expand_loop_spec (h : Setup p key c bs stamp S) (hE : EntriesOk ops entries p ent overflow) :
    ∀ (k : U32) (flows : alloc.vec.Vec Flow), k.val ≤ p.channels →
      flows.val.length + (stripes p k.val).length ≤ Usize.max →
      ∃ res, scenario.compile.trees.expand_loop ops flows key stamp entries c
        (alloc.vec.Vec.deref bs) S k = ok res ∧
        Lowered p key S stamp ent overflow (stripes p k.val) flows.val (vals res) := by
  intro k flows hk room
  have cv := h.channels
  rw [scenario.compile.trees.expand_loop.eq_def]
  by_cases live : k.val < p.channels
  · have lt : k < c := by scalar_tac
    have wide : (UScalar.cast .U64 c).val = p.channels := (widen c).trans cv
    obtain ⟨off,b,hchunk,chunk⟩ := chunk_bounds_spec S (UScalar.cast .U64 c) (UScalar.cast .U64 k)
      (by omega) (by rw [widen]; omega)
    rw [wide, widen, h.total] at chunk
    rw [stripes_next live] at room ⊢
    rw [List.length_append] at room
    obtain ⟨out,ho,run⟩ := stripe_spec h hE k live off b chunk flows (by omega)
    cases out with
    | Err err =>
      refine ⟨.Err err, ?_, Lowered.stop run _⟩
      simp [lt, lift, hchunk, ho, core.result.Result.Insts.CoreOpsTry.branch, branch_err]
    | Ok more =>
      obtain ⟨j,hj,jv⟩ := success (UScalar.add_spec (x := k) (y := 1#u32) (by scalar_tac))
      simp at jv
      have len := Lowered.length run
      obtain ⟨res, hres, final⟩ := expand_loop_spec h hE j more (by omega)
        (by rw [len, jv]; omega)
      refine ⟨res, ?_, Lowered.append run ?_⟩
      · simp [lt, lift, hchunk, ho, core.result.Result.Insts.CoreOpsTry.branch, hj, hres]
      · rw [jv] at final; exact final
  · have stop : ¬ k < c := by scalar_tac
    refine ⟨.Ok flows, by simp only [stop, ↓reduceIte], ?_⟩
    rw [show stripes p k.val = [] by simp [stripes, show p.channels - k.val = 0 by omega]]
    exact .done _
termination_by k => p.channels - k.val
decreasing_by simp at jv; omega

theorem Setup.live (h : Setup p key c bs stamp S) :
    ¬ key.flow_count ≤ 1#u64 ∧ S ≠ 0#u64 := by
  obtain ⟨n,k,_,t,_⟩ := bounds h.fits
  have := h.ranks
  have := h.total
  constructor <;> scalar_tac

/-- The checked reservation counts exactly the two directed edges per non-root
and per channel. The bound is independent of the number of roots at each rank. -/
theorem count_refines (h : Setup p key c bs stamp S) (layout : Layout) :
    ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 := by
  obtain ⟨n,_,_,_,_,bound,small,_⟩ := bounds h.fits
  have hv := h.ranks
  obtain ⟨x,hx,xv,_⟩ := success (UScalar.sub_spec (x := key.flow_count) (y := 1#u64)
    (by scalar_tac))
  simp [hv] at xv
  obtain ⟨y,hy,yv⟩ := success (UScalar.mul_spec (x := 2#u64) (y := x) (by scalar_tac))
  simp [xv] at yv
  obtain ⟨z,hz,zv⟩ := success (UScalar.mul_spec (x := y) (y := UScalar.cast .U64 c)
    (by rw [yv, widen, h.channels]; scalar_tac))
  rw [yv, widen, h.channels] at zv
  refine ⟨z, ?_, zv.trans (edges_length h.valid).symm, by omega⟩
  simp only [uncurry_apply_pair, scenario.compile.stages.collective_stage_count, total_bytes_eq key S h.bytes,
    bind_ok, h.live.1, h.live.2, ↓reduceIte, h.algorithm, h.plan, hx, hy, lift, hz]

/-- The public stage dispatch appends the exact ordered tree schedule to any
prefix with room for the reservation, or refuses at the first failed join. -/
theorem expand_refines (h : Setup p key c bs stamp S) (hE : EntriesOk ops entries p ent overflow)
    (layout : Layout) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ res, scenario.compile.stages.expand ops flows (key, layout, stamp) entries = ok res ∧
      Lowered p key S stamp ent overflow (edges p) flows.val (vals res) := by
  have zero : (0#u32 : U32).val = 0 := by simp
  obtain ⟨res, ho, run⟩ := expand_loop_spec h hE 0#u32 flows (by simp)
    (by rw [zero, stripes_zero]; exact room)
  rw [zero, stripes_zero] at run
  refine ⟨res, ?_, run⟩
  simp only [uncurry_apply_pair, scenario.compile.stages.expand, total_bytes_eq key S h.bytes, bind_ok,
    h.live.1, h.live.2, ↓reduceIte, h.algorithm, scenario.compile.trees.expand, h.plan, ho]

end TreeProof
