import Proof.Recursive.Waits
import Proof.Recursive.Slots

/-! One source emits its stages in increasing step order. Each successful
iteration adds one ordinary FlowInput. An entry refusal stops the loop. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open RecursiveProof (Slots SlotsOk algorithm depth_bound)

structure Shape (p : Profile) (key : Key) (k : U32) (v : Slots) : Prop where
  fits : p.fits = true
  op : key.algorithm = algorithm p.op
  ranks : key.flow_count.val = p.ranks
  depth : k.val = p.depth
  layout : key.shape = some (.Recursive k v)
  slots : SlotsOk p v

structure Setup (p : Profile) (key : Key) (k : U32) (v : Slots)
    (stamp : Stamp) (S : U64) : Prop extends Shape p key k v where
  size : stamp.group_size.val = p.ranks
  sources : key.sources.length = p.ranks
  bytes : key.traffic.termination = .Bytes S
  total : S.val = p.total
  chunk : key.chunk = .EqualRemainderLast

variable {p : Profile} {key : Key} {k r : U32} {v : Slots} {stamp : Stamp} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

theorem Shape.plan (h : Shape p key k v) :
    scenario.compile.recursive.plan key = ok (k, alloc.vec.Vec.deref v) := by
  simp [scenario.compile.recursive.plan, h.layout]

theorem Shape.read (h : Shape p key k v) (hr : r.val < p.ranks) :
    ∃ slot, Slice.index_usize (alloc.vec.Vec.deref v) (UScalar.cast .Usize r) = ok slot ∧
      slot.val = rev p.depth r.val := by
  obtain ⟨slot, get, val⟩ := h.slots.atRank _ hr
  obtain ⟨lt, he⟩ := List.getElem?_eq_some_iff.mp get
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec (alloc.vec.Vec.deref v)
    (UScalar.cast .Usize r) (by simpa [Slice.length, alloc.vec.Vec.deref] using lt))
  exact ⟨slot, by rw [hx, xv]; apply congrArg ok; simpa [alloc.vec.Vec.deref] using he, val⟩

theorem Shape.alg (h : Shape p key k v) :
    algOf key.algorithm = .recursive p.op := by
  rw [h.op]; cases p.op <;> rfl

def remaining (p : Profile) (g : Bool) (r j : Nat) : List CollectiveSpec.Stage :=
  (List.range' (j-1) (p.depth + 1 - j)).map fun i => stage p ⟨g, r, i+1⟩

theorem remaining_next {g : Bool} {r j : Nat} (lo : 1 ≤ j) (hi : j ≤ p.depth) :
    remaining p g r j = stage p ⟨g, r, j⟩ :: remaining p g r (j+1) := by
  unfold remaining
  rw [show p.depth+1-j = p.depth+1-(j+1)+1 by omega, List.range'_succ, List.map_cons,
    Nat.sub_add_cancel lo, Nat.add_sub_cancel]

theorem emit (h : Setup p key k v stamp S) {e : Edge} (he : e ∈ edges p)
    {j t : U32} (hr : r.val = e.rank) (hj : j.val = e.step) (ht : t.val = e.target p)
    {off b : U64} (ho : off.val = (e.chunk p).1) (hb : b.val = (e.chunk p).2) (w : Waits)
    {flows : alloc.vec.Vec Flow} (room : flows.val.length < Usize.max) :
    ∃ pos target f out, scenario.compile.recursive.position e.gather r j = ok pos ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
        (UScalar.cast .Usize t) = ok target ∧
      scenario.compile.stages.stage key stamp pos target (off, b) w = ok f ∧
      alloc.vec.Vec.push flows f = ok out ∧ out.val = flows.val ++ [f] ∧
      Encodes key S (specOf key S.val []) stamp (stage p e) w f := by
  obtain ⟨pos, hp, spec⟩ := position_refines e hr hj
  have idx : (UScalar.cast .Usize t).val = e.target p := by rw [U32.cast_Usize_val_eq, ht]
  have hi := vec_index_u64 key.sources (UScalar.cast .Usize t)
    (by rw [idx, h.sources]; exact target_lt h.fits he)
  rw [idx] at hi
  obtain ⟨f, hf, enc⟩ := stage_spec key S h.bytes [] stamp (stage p e) pos
    key.sources.val[e.target p]! off b w spec ho hb rfl
    (by rw [h.sources]; exact (mem_edges.mp he).2.1)
  obtain ⟨out, push, val⟩ := push_spec flows f room
  exact ⟨pos, _, f, out, hp, hi, hf, push, val, enc⟩

theorem residual {α : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem step_loop (h : Setup p key k v stamp S) (roots : Roots ops entries p ent)
    {g : Bool} (hg : g ∈ p.op.phases) (hr : r.val < p.ranks)
    {slot : U32} (hs : slot.val = rev p.depth r.val) :
    ∀ (j : U32) (flows : alloc.vec.Vec Flow), 1 ≤ j.val → j.val ≤ p.depth + 1 →
      flows.val.length + (remaining p g r.val j.val).length ≤ Usize.max →
      ∃ out, scenario.compile.recursive.rank_steps_loop ops flows key.issue_order key.algorithm
        key.flow_count key.sources key.sinks key.priority key.traffic key.name key.after key.shape
        key.chunk key.rendezvous stamp entries g r k S (p.op == .allReduce) slot j = ok out ∧
        Runs key S (specOf key S.val []) stamp ent (remaining p g r.val j.val) flows.val (vals out) := by
  intro j flows lo hi room
  have hk := h.depth
  have bound := depth_bound h.fits
  rw [scenario.compile.recursive.rank_steps_loop.eq_def]
  by_cases step : j.val ≤ p.depth
  · have live : j ≤ k := by scalar_tac
    let e := Edge.mk g r.val j.val
    have he : e ∈ edges p := mem_edges.mpr ⟨hg, hr, lo, step⟩
    obtain ⟨t, b, exch, ht, hb⟩ :=
      exchange_refines h.fits he hk h.total (r := r) (j := j) rfl rfl
    obtain ⟨off, hoff, ho⟩ := offset_refines h.fits he hk (j := j) rfl hs hb
    obtain ⟨w, hw, result⟩ := waits_refines h.fits he roots stamp hk h.total (r := r) (j := j) rfl rfl
    rw [remaining_next lo step] at room ⊢
    rw [List.length_cons] at room
    simp only [e] at exch hoff hw
    cases w with
    | Err err =>
      refine ⟨.Err err, ?_, .refuse _ _ _ err result.1 result.2⟩
      simp [live, exch, hoff, hw, core.result.Result.Insts.CoreOpsTry.branch, residual]
    | Ok w =>
      obtain ⟨pos, target, f, more, hp, idx, hf, push, val, enc⟩ :=
        emit h he (r := r) (j := j) rfl rfl ht ho hb w (flows := flows) (by omega)
      simp only [e] at hp
      obtain ⟨next, add, nv⟩ := success (U32.add_spec (x := j) (y := 1#u32) (by scalar_tac))
      simp at nv
      obtain ⟨out, call, run⟩ := step_loop h roots hg hr hs next more (by omega) (by omega)
        (by rw [nv, val, List.length_append]; simp only [List.length_singleton]; omega)
      refine ⟨out, ?_, .push _ _ _ w f _ result enc ?_⟩
      · simp only [bind_ok, ↓reduceIte, uncurry_apply_pair, live, exch, hoff, hw,
          core.result.Result.Insts.CoreOpsTry.branch, hp, lift,
          idx, hf, push, add, call]
      · rw [val, nv] at run; exact run
  · have stop : ¬ j ≤ k := by scalar_tac
    refine ⟨.Ok flows, by simp only [stop, ↓reduceIte], ?_⟩
    rw [show remaining p g r.val j.val = [] by
      simp [remaining, show p.depth + 1 - j.val = 0 by omega]]
    exact .nil _
termination_by j => p.depth + 1 - j.val
decreasing_by simp at nv; omega

end RecursiveCompiler
