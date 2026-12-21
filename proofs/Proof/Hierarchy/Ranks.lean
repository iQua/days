import Proof.Hierarchy.Waits
import Proof.Hierarchy.Scan

/-! One source emits its stages in increasing step order. Each successful
iteration adds one ordinary FlowInput. An entry refusal stops the loop. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
/-- These three parameters describe the rank table in the common dependency model. -/
def dimensions (p : Profile) (stride : Nat) := [p.localRanks,p.servers,stride]

structure Shape (p : Profile) (key : Key) (grid : Grid) (stride : U32) : Prop
    extends Geometry p grid stride where
  op : key.algorithm = .HierarchicalAllReduce
  ranks : key.flow_count.val = p.ranks
  layout : key.shape = some (.Hierarchy grid)
  placed : placement stride.val p.localRanks (key.sources.val.map (·.val)) = true

structure Setup (p : Profile) (key : Key) (grid : Grid) (stride : U32)
    (stamp : Stamp) (S : U64) : Prop extends Shape p key grid stride where
  size : stamp.group_size.val = p.ranks
  sources : key.sources.length = p.ranks
  bytes : key.traffic.termination = .Bytes S
  total : S.val = p.total
  chunk : key.chunk = .EqualRemainderLast

variable {p : Profile} {key : Key} {grid : Grid} {stride r : U32} {stamp : Stamp} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

theorem Shape.plan (h : Shape p key grid stride) :
    scenario.compile.hierarchy.plan key = ok grid := by
  simp [scenario.compile.hierarchy.plan, h.layout]

theorem Shape.alg (h : Shape p key grid stride) : algOf key.algorithm = .hierarchy := by
  rw [h.op]; rfl

def remaining (p : Profile) (width : Nat) (g : Bool) (r j : Nat) : List CollectiveSpec.Stage :=
  (List.range' (j-1) (p.steps + 1 - j)).map fun i => stage p width ⟨g, r, i+1⟩

theorem remaining_next {width : Nat} {g : Bool} {r j : Nat} (lo : 1 ≤ j) (hi : j ≤ p.steps) :
    remaining p width g r j = stage p width ⟨g, r, j⟩ :: remaining p width g r (j+1) := by
  unfold remaining
  rw [show p.steps+1-j = p.steps+1-(j+1)+1 by omega, List.range'_succ, List.map_cons,
    Nat.sub_add_cancel lo, Nat.add_sub_cancel]

theorem emit (h : Setup p key grid stride stamp S) {e : Edge} (he : e ∈ edges p)
    {j t : U32} (hr : r.val = e.rank) (hj : j.val = e.step) (ht : t.val = e.target p)
    {off b : U64} (ho : off.val = (e.chunk p).1) (hb : b.val = (e.chunk p).2) (w : Waits)
    {flows : alloc.vec.Vec Flow} (room : flows.val.length < Usize.max) :
    ∃ pos target f out, scenario.compile.hierarchy.position grid e.gather r j = ok pos ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
        (UScalar.cast .Usize t) = ok target ∧
      scenario.compile.stages.stage key stamp pos target (off, b) w = ok f ∧
      alloc.vec.Vec.push flows f = ok out ∧ out.val = flows.val ++ [f] ∧
      Encodes key S (specOf key S.val (dimensions p stride.val)) stamp (stage p stride.val e) w f := by
  obtain ⟨pos, hp, spec⟩ := position_refines h.toGeometry e hr hj
  have idx : (UScalar.cast .Usize t).val = e.target p := by rw [U32.cast_Usize_val_eq, ht]
  have hi := vec_index_u64 key.sources (UScalar.cast .Usize t)
    (by rw [idx, h.sources]; exact target_lt h.fits he)
  rw [idx] at hi
  obtain ⟨f, hf, enc⟩ := stage_spec key S h.bytes (dimensions p stride.val) stamp (stage p stride.val e) pos
    key.sources.val[e.target p]! off b w spec ho hb rfl
    (by rw [h.sources]; exact (mem_edges.mp he).1)
  obtain ⟨out, push, val⟩ := push_spec flows f room
  exact ⟨pos, _, f, out, hp, hi, hf, push, val, enc⟩

theorem residual {α : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem step_loop (h : Setup p key grid stride stamp S) (roots : Roots ops entries p ent)
    {g : Bool} (hr : r.val < p.ranks) :
    ∀ (j : U32) (flows : alloc.vec.Vec Flow), 1 ≤ j.val → j.val ≤ p.steps + 1 →
      flows.val.length + (remaining p stride.val g r.val j.val).length ≤ Usize.max →
      ∃ out, scenario.compile.hierarchy.rank_steps_loop ops flows key stamp entries g r grid S j = ok out ∧
        Runs key S (specOf key S.val (dimensions p stride.val)) stamp ent (remaining p stride.val g r.val j.val) flows.val (vals out) := by
  intro j flows lo hi room
  have hk := h.steps
  have bound := step_bound h.fits
  rw [scenario.compile.hierarchy.rank_steps_loop.eq_def]
  by_cases step : j.val ≤ p.steps
  · have live : j ≤ grid.steps := by scalar_tac
    let e := Edge.mk g r.val j.val
    have he : e ∈ edges p := mem_edges.mpr ⟨hr,lo,step⟩
    have axis := axis_refines h.toGeometry e (j := j) rfl
    obtain ⟨t, _, b, exch, ht, _, hb⟩ := ring_refines h.toGeometry he (r := r) rfl h.total
    obtain ⟨off,hoff,ho⟩ := offset_refines h.toGeometry he (r := r) (j := j) rfl rfl hb
    obtain ⟨w,hw,result⟩ := waits_refines h.toGeometry he roots stamp h.total (r := r) (j := j) rfl rfl
    rw [remaining_next lo step] at room ⊢
    rw [List.length_cons] at room
    simp only [e] at axis exch hoff hw
    cases w with
    | Err err =>
      refine ⟨.Err err, ?_, .refuse _ _ _ err result.1 result.2⟩
      simp [live, axis, exch, hoff, hw, core.result.Result.Insts.CoreOpsTry.branch, residual]
    | Ok w =>
      obtain ⟨pos, target, f, more, hp, idx, hf, push, val, enc⟩ :=
        emit h he (r := r) (j := j) rfl rfl ht ho hb w (flows := flows) (by omega)
      simp only [e] at hp
      obtain ⟨next, add, nv⟩ := success (U32.add_spec (x := j) (y := 1#u32) (by scalar_tac))
      simp at nv
      obtain ⟨out, call, run⟩ := step_loop h roots (g := g) hr next more (by omega) (by omega)
        (by rw [nv, val, List.length_append]; simp only [List.length_singleton]; omega)
      refine ⟨out, ?_, .push _ _ _ w f _ result enc ?_⟩
      · simp only [bind_ok, ↓reduceIte, uncurry_apply_pair, live, axis, exch, hoff, hw,
          core.result.Result.Insts.CoreOpsTry.branch, hp, lift,
          idx, hf, push, add, call]
      · rw [val, nv] at run; exact run
  · have stop : ¬ j ≤ grid.steps := by scalar_tac
    refine ⟨.Ok flows, by simp only [stop, ↓reduceIte], ?_⟩
    rw [show remaining p stride.val g r.val j.val = [] by
      simp [remaining, show p.steps + 1 - j.val = 0 by omega]]
    exact .nil _
termination_by j => p.steps + 1 - j.val
decreasing_by simp at nv; omega

end HierarchyCompiler
