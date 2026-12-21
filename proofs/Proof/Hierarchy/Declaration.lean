import Proof.Hierarchy.Expand
import Proof.Hierarchy.Placement
import Proof.Hierarchy.Completion
import Proof.Collective.Sources

/-! Admission on the source-only declaration path, the rank layout it
installs, and the exact checked reservation before expanding any group. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open HierarchyProof (steps_refines placed_refines channel_refines widen)

variable {p : Profile} {key : Key} {grid : Grid} {stride : U32} {S : U64} {stamp : Stamp}

theorem narrow (hf : p.fits = true) (hn : key.flow_count.val = p.ranks) :
    (UScalar.cast .U32 key.flow_count).val = p.ranks := by
  have := rank_limit hf
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hn]

theorem source_only :
    (algOf .HierarchicalAllReduce).standard = false := rfl

theorem distinct {hosts : List Nat} {d g : Nat} (h : Rectangle d g hosts) :
    hosts.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt
  have order := h.ordered i j lt hj
  simp [hostAt,hi,hj] at order
  exact Nat.ne_of_lt order

theorem possible (n : U64) (g s : U32) (total : U64) :
    (∃ k, RustHierarchy.hierarchy.steps n g s total = ok (some k)) ↔
      (Profile.mk g.val s.val total.val).fits = true ∧
        n.val = (Profile.mk g.val s.val total.val).ranks := by
  let p : Profile := ⟨g.val,s.val,total.val⟩
  obtain ⟨out, call, spec⟩ := steps_refines n g s total
  rw [call]
  change out.map _ = if p.fits = true ∧ n.val = p.ranks then some p.steps else none at spec
  cases out <;> split at spec <;> simp_all [p]

/-- The rail descriptor supplies the physical stride. This combines the
actual dimension and placement checks with both source-resolution modes. -/
theorem declaration_iff {T : Type} {TI : scenario.compile.admission.Tools T} {t : T}
    {H : List Nat} (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (key : Key) (g s stride : U32) (S : U64) (src snk : Option (Slice U64))
    (sources : ulist key.sources.val = (listOf src).getD [])
    (sinks : ulist key.sinks.val = (listOf snk).getD []) :
    let hosts := (listOf src).getD H
    let p : Profile := ⟨g.val, s.val, S.val⟩
    ((∃ k, RustHierarchy.hierarchy.steps key.flow_count g s S = ok (some k)) ∧
      scenario.compile.admission.endpoints .HierarchicalAllReduce key.flow_count src snk false =
        ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI key t = ok (.Ok (), x) ∧
        ulist x.sources.val = hosts ∧
        RustHierarchy.hierarchy.placed (alloc.vec.Vec.deref x.sources) g stride = ok true) ↔
    key.flow_count.val = p.ranks ∧ listOf snk = none ∧ hosts ⊆ H ∧
      profile p stride.val hosts = some p := by
  intro hosts p
  rw [possible,profile_iff]
  by_cases valid : p.fits = true ∧ key.flow_count.val = p.ranks
  · have count : 1 ≤ key.flow_count.val := by rw [valid.2]; exact ranks_pos valid.1
    have bound : key.flow_count.val ≤ 2^31 := by rw [valid.2]; exact rank_limit valid.1
    have parts := Sources.participants_iff sound complete key source_only count bound src snk
      sources sinks
    have check (x : Key) (val : ulist x.sources.val = hosts) :
        RustHierarchy.hierarchy.placed (alloc.vec.Vec.deref x.sources) g stride = ok true ↔
          Rectangle stride.val p.localRanks hosts := by
      rw [placed_refines, Result.ok.injEq, deref_val, ← val]
      exact placement_iff
    constructor
    · rintro ⟨_, endpoints, x, call, val, scan⟩
      obtain ⟨empty, len, _, sub⟩ := parts.mp ⟨endpoints,x,call,val⟩
      exact ⟨valid.2,empty,sub,valid.1,len.trans valid.2,(check x val).mp scan⟩
    · rintro ⟨n, empty, sub, fit, len, rect⟩
      obtain ⟨endpoints,x,call,val⟩ :=
        parts.mpr ⟨empty,len.trans n.symm,distinct rect,sub⟩
      exact ⟨valid,endpoints,x,call,val,(check x val).mpr rect⟩
  · exact ⟨fun h => False.elim (valid h.1), fun h => False.elim (valid ⟨h.2.2.2.1,h.1⟩)⟩

def Calls (key : Key) (grid : Grid) (stride : U32) (S : U64) : Prop :=
  RustHierarchy.hierarchy.steps key.flow_count grid.local grid.servers S = ok (some grid.steps) ∧
  RustHierarchy.hierarchy.placed (alloc.vec.Vec.deref key.sources) grid.local stride = ok true ∧
  RustHierarchy.hierarchy.channel stride grid.local = ok grid.channel

theorem Shape.calls (h : Shape p key grid stride) (ht : S.val = p.total) :
    Calls key grid stride S := by
  obtain ⟨out, call, spec⟩ := steps_refines key.flow_count grid.local grid.servers S
  rw [h.lanes, h.servers, ht, show Profile.mk p.localRanks p.servers p.total = p from rfl,
    ite_eq_left (And.intro h.fits h.ranks)] at spec
  have rect := placement_iff.mp h.placed
  obtain ⟨c, write, val⟩ := channel_refines stride grid.local rect.limit
    (by rw [h.lanes]; exact local_bound h.fits)
  refine ⟨?_,?_,?_⟩
  · cases out with
    | none => contradiction
    | some d =>
      have de : d = grid.steps := UScalar.eq_of_val_eq ((Option.some.inj spec).trans h.steps.symm)
      rwa [de] at call
  · rw [placed_refines,deref_val,h.lanes]
    exact congrArg Result.ok h.placed
  · rw [write]
    exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [val,h.lanes,h.channel]; rfl))

theorem Shape.of_calls (op : key.algorithm = .HierarchicalAllReduce)
    (lanes : grid.local.val = p.localRanks) (servers : grid.servers.val = p.servers)
    (total : S.val = p.total) (layout : key.shape = some (.Hierarchy grid))
    (calls : Calls key grid stride S) : Shape p key grid stride := by
  obtain ⟨steps, placed, channel⟩ := calls
  obtain ⟨out, call, spec⟩ := steps_refines key.flow_count grid.local grid.servers S
  rw [steps,Result.ok.injEq] at call
  rw [← call,Option.map_some,lanes,servers,total,
    show Profile.mk p.localRanks p.servers p.total = p from rfl] at spec
  split at spec
  · rename_i valid
    rw [placed_refines,Result.ok.injEq,deref_val,lanes] at placed
    obtain ⟨c, write, val⟩ := channel_refines stride grid.local
      (placement_iff.mp placed).limit (by rw [lanes]; exact local_bound valid.1)
    rw [channel,Result.ok.injEq] at write
    rw [← write,lanes] at val
    exact ⟨⟨valid.1,lanes,servers,Option.some.inj spec,val⟩,op,valid.2,layout,placed⟩
  · contradiction

theorem Shape.admitted (h : Shape p key grid stride) (hs : key.traffic.termination = .Bytes S)
    (sources : key.sources.length = p.ranks) (square : p.ranks * p.ranks ≤ Usize.max) :
    Admitted key S := by
  have ha := h.alg
  refine ⟨hs, h.ranks.le.trans (rank_limit h.fits), sources.trans h.ranks.symm,
    ?_, ?_, ?_, ?_, ?_, by rw [h.ranks]; exact square⟩
  · simp [channelsOf, h.layout]
  · simp [channelsOf, h.layout]
  · simp [channelsOf, h.layout]
  · simp [ha, CollectiveSpec.Algorithm.standard]
  · intro send
    rw [send] at ha; contradiction

/-- The semantic ordinal, duplicate ordinal and label survive expansion. -/
def stampOf (key : Key) (o d i : U64) : Stamp :=
  ⟨o, d, i, UScalar.cast .U32 key.flow_count⟩

theorem setup (h : Shape p key grid stride) (ad : Admitted key S)
    (total : S.val = p.total) (chunk : key.chunk = .EqualRemainderLast) (o d i : U64) :
    Setup p key grid stride (stampOf key o d i) S :=
  ⟨h, narrow h.fits h.ranks, ad.sources.trans h.ranks, ad.bytes, total, chunk⟩

/-- Both traversals of each nontrivial dimension count. -/
theorem count_refines (h : Setup p key grid stride stamp S) (layout : Layout) :
    ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 := by
  obtain ⟨_,_,limit,nonzero,_,_,bound⟩ := (fits_iff p).mp h.fits
  have hn := h.ranks
  have ht := h.total
  have pos := ranks_pos h.fits
  by_cases small : key.flow_count ≤ 1#u64
  · have single : p.ranks = 1 := by scalar_tac
    have hz := singleton_steps h.fits single
    exact ⟨0#u64, by simp only [scenario.compile.stages.collective_stage_count,
        total_bytes_eq key S h.bytes, bind_ok, small, ↓reduceIte],
      by rw [(no_sends hz 0).1]; rfl, by decide⟩
  have nz : S ≠ 0#u64 := by scalar_tac
  obtain ⟨x, mul, val⟩ := success (U64.mul_spec
    (x := 2#u64) (y := key.flow_count) (by scalar_tac))
  change x.val = 2 * key.flow_count.val at val
  rw [hn] at val
  have eq : x.val * (UScalar.cast .U64 grid.steps).val = p.count := by
    rw [val,widen,h.steps]; rfl
  obtain ⟨y, times, yv⟩ := success (U64.mul_spec (x := x) (y := UScalar.cast .U64 grid.steps)
    (by rw [eq,U64.max_eq]; omega))
  rw [eq] at yv
  refine ⟨y, ?_, yv.trans (edges_length p).symm, yv ▸ bound⟩
  simp only [scenario.compile.stages.collective_stage_count, total_bytes_eq key S h.bytes,
    small, nz, bind_ok, ↓reduceIte, h.op, scenario.compile.hierarchy.count,
    h.plan, lift, mul, times]

end HierarchyCompiler
