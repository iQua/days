import Proof.Hierarchy.Ranks

/-! The compiler emits all ranks of ReduceScatter before it starts AllGather.
Both loops can short-circuit at a refused entry. A singleton bypasses them. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof

variable {p : Profile} {key : Key} {grid : Grid} {stride r : U32} {stamp : Stamp} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

theorem rank_refines (h : Setup p key grid stride stamp S) (roots : Roots ops entries p ent)
    {g : Bool} (hr : r.val < p.ranks)
    (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (remaining p stride.val g r.val 1).length ≤ Usize.max) :
    ∃ out, scenario.compile.hierarchy.rank_steps ops flows key stamp entries g r = ok out ∧
      Runs key S (specOf key S.val (dimensions p stride.val)) stamp ent (remaining p stride.val g r.val 1) flows.val (vals out) := by
  obtain ⟨out, call, run⟩ := step_loop h roots (g := g) hr 1#u32 flows (by decide) (by simp) room
  exact ⟨out, by simp only [scenario.compile.hierarchy.rank_steps, h.plan,
    total_bytes_eq key S h.bytes, bind_ok, call], run⟩

def phaseFrom (p : Profile) (width : Nat) (g : Bool) (r : Nat) : List CollectiveSpec.Stage :=
  (List.range' r (p.ranks - r)).flatMap fun rank => remaining p width g rank 1

theorem phase_next {width : Nat} {g : Bool} {r : Nat} (hr : r < p.ranks) :
    phaseFrom p width g r = remaining p width g r 1 ++ phaseFrom p width g (r+1) := by
  unfold phaseFrom
  rw [show p.ranks-r = p.ranks-(r+1)+1 by omega, List.range'_succ, List.flatMap_cons]

theorem phase_refines (h : Setup p key grid stride stamp S) (roots : Roots ops entries p ent)
    {g : Bool} :
    ∀ (r : U32) (flows : alloc.vec.Vec Flow), r.val ≤ p.ranks →
      flows.val.length + (phaseFrom p stride.val g r.val).length ≤ Usize.max →
      ∃ out, scenario.compile.hierarchy.phase_loop ops flows key stamp entries g r = ok out ∧
        Runs key S (specOf key S.val (dimensions p stride.val)) stamp ent (phaseFrom p stride.val g r.val) flows.val (vals out) := by
  intro r flows hi room
  have size := h.size
  rw [scenario.compile.hierarchy.phase_loop.eq_def]
  by_cases hr : r.val < p.ranks
  · have live : r < stamp.group_size := by scalar_tac
    rw [phase_next hr] at room ⊢
    rw [List.length_append] at room
    obtain ⟨res, call, run⟩ := rank_refines h roots (g := g) hr flows (by omega)
    cases res with
    | Err err =>
      refine ⟨.Err err, ?_, Runs.append_err run⟩
      simp [live, call, core.result.Result.Insts.CoreOpsTry.branch, residual]
    | Ok more =>
      obtain ⟨next, add, nv⟩ := success (U32.add_spec (x := r) (y := 1#u32) (by scalar_tac))
      simp at nv
      have len := Runs.length run
      obtain ⟨out, recur, done⟩ := phase_refines h roots (g := g) next more (by omega)
        (by rw [len, nv]; omega)
      refine ⟨out, ?_, Runs.append_ok run ?_⟩
      · simp [live, call, core.result.Result.Insts.CoreOpsTry.branch, add, recur]
      · rw [nv] at done; exact done
  · have stop : ¬ r < stamp.group_size := by scalar_tac
    refine ⟨.Ok flows, by simp only [stop, ↓reduceIte], ?_⟩
    rw [show phaseFrom p stride.val g r.val = [] by
      simp [phaseFrom, show p.ranks - r.val = 0 by omega]]
    exact .nil _
termination_by r => p.ranks - r.val
decreasing_by simp at nv; omega

theorem order (p : Profile) (width : Nat) :
    (edges p).map (stage p width) = [false,true].flatMap (fun g => phaseFrom p width g 0) := by
  simp only [edges, phaseFrom, remaining, List.map_flatMap, List.map_map,
    Function.comp_def, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, List.range_eq_range']

theorem phases_refine (h : Setup p key grid stride stamp S) (roots : Roots ops entries p ent)
    (flows : alloc.vec.Vec Flow) (room : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ res, scenario.compile.hierarchy.expand ops flows key stamp entries = ok res ∧
      Runs key S (specOf key S.val (dimensions p stride.val)) stamp ent ((edges p).map (stage p stride.val)) flows.val (vals res) := by
  have zero : (0#u32 : U32).val = 0 := rfl
  rw [← List.length_map (f := stage p stride.val), order] at room
  rw [order]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at room ⊢
  obtain ⟨scatter, call, run⟩ := phase_refines h roots (g := false)
    0#u32 flows (by simp) (by rw [zero]; omega)
  cases scatter with
  | Err err =>
    refine ⟨.Err err, ?_, Runs.append_err run⟩
    simp [scenario.compile.hierarchy.expand, scenario.compile.hierarchy.phase,
      call, core.result.Result.Insts.CoreOpsTry.branch, residual]
  | Ok more =>
    have len := Runs.length run
    obtain ⟨out, gather, done⟩ := phase_refines h roots (g := true)
      0#u32 more (by simp) (by rw [len, zero]; omega)
    refine ⟨out, ?_, Runs.append_ok run done⟩
    simp [scenario.compile.hierarchy.expand, scenario.compile.hierarchy.phase,
      call, core.result.Result.Insts.CoreOpsTry.branch, gather]

theorem singleton_steps (hf : p.fits = true) (one : p.ranks = 1) : p.steps = 0 := by
  obtain ⟨g,s,_⟩ := (fits_iff p).mp hf
  have a := Nat.le_mul_of_pos_right p.localRanks s
  have b := Nat.le_mul_of_pos_left p.servers g
  unfold Profile.ranks at one
  exact (singleton hf).mpr (by omega)

theorem expand_refines (h : Setup p key grid stride stamp S) (roots : Roots ops entries p ent)
    (layout : Layout) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ res, scenario.compile.stages.expand ops flows (key, layout, stamp) entries = ok res ∧
      Runs key S (specOf key S.val (dimensions p stride.val)) stamp ent ((edges p).map (stage p stride.val)) flows.val (vals res) := by
  have hn := h.ranks
  have ht := h.total
  have pos := ranks_pos h.fits
  obtain ⟨_, _, _, nonempty, _⟩ := (fits_iff p).mp h.fits
  by_cases small : key.flow_count ≤ 1#u64
  · have single : p.ranks = 1 := by scalar_tac
    refine ⟨.Ok flows, by simp only [uncurry_apply_pair, scenario.compile.stages.expand, small, ↓reduceIte], ?_⟩
    have hz := singleton_steps h.fits single
    rw [(no_sends hz 0).1]; exact .nil _
  obtain ⟨res, call, run⟩ := phases_refine h roots flows room
  have nonzero : S ≠ 0#u64 := by scalar_tac
  refine ⟨res, ?_, run⟩
  simp only [uncurry_apply_pair, scenario.compile.stages.expand, small,
    total_bytes_eq key S h.bytes, nonzero, ↓reduceIte, bind_ok, h.op, call]

end HierarchyCompiler
