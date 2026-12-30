import Proof.Hierarchy.Rooted
import Proof.Trees.Activation

/-! The predecessor keys and their deduplicated byte count, including
a change of dimension or phase. Key equality includes the channel word. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open DependencySpec (Group Plan)
open TreeProof (BoundEntry Accounted)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {width : Nat} {stamp : Stamp} {ent : Entries} {e : Edge} {w : Waits}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

theorem stageKey_injective {a b : Edge} (h : p.fits = true)
    (ha : a ∈ edges p) (hb : b ∈ edges p)
    (eq : stageKey p width stamp a = stageKey p width stamp b) : a = b := by
  have n := ((fits_iff p).mp h).2.2.1
  have small : p.steps < 2^32 := by have := step_bound h; omega
  obtain ⟨ar,_,aj⟩ := mem_edges.mp ha
  obtain ⟨br,_,bj⟩ := mem_edges.mp hb
  simp only [stageKey, DependencySpec.hierarchyPosition] at eq
  injection eq with _ _ place
  injection place with pos
  injection pos with ph _ r j
  have rank := congrArg (fun x : U32 => x.val) r
  have step := congrArg (fun x : U32 => x.val) j
  rw [u32_val _ (ar.trans n), u32_val _ (br.trans n)] at rank
  rw [u32_val _ (aj.trans_lt small), u32_val _ (bj.trans_lt small)] at step
  cases a; cases b
  simp only [Edge.mk.injEq]
  exact ⟨by split at ph <;> split at ph <;> simp [phaseOf] at * <;> grind,rank,step⟩

theorem keys_nodup (h : p.fits = true) (stamp : Stamp) :
    ((edges p).map (stageKey p width stamp)).Nodup :=
  List.Nodup.map_on (fun _ a _ b => stageKey_injective h a b) (edges_nodup p)

noncomputable def required (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (width : Nat) (stamp : Stamp) (e : Edge) : List SKey × List SKey :=
  match e.waits p with
  | none =>
    let st := entryModel P depth q q.hosts[e.rank]!
    (st.1.map (toR ord), (st.2.map Prod.fst).map (toR ord))
  | some (a,b) => ([stageKey p width stamp a], [stageKey p width stamp b])

theorem required_keys (hw : Exact P depth ord q p ent) (he : e ∈ edges p)
    (wait : WaitsAre stamp ent (stage p width e) w) :
    keysOf w.1 = (required P depth ord q p width stamp e).1 ∧
    keysOf w.2.1 = (required P depth ord q p width stamp e).2 ∧
    w.2.2.val = demand P depth q p e := by
  have size := waits_bytes hw he wait
  simp only [WaitsAre, stage, DependencySpec.hierarchyPosition] at wait
  unfold required
  cases prev : e.waits p with
  | none =>
    rw [prev] at wait
    rw [demand,prev]
    exact TreeProof.out_ok (wait ▸ (hw.model _ (mem_edges.mp he).1).1 :
      Out ord (entryModel P depth q q.hosts[e.rank]!) (.Ok w))
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [prev] at wait
    obtain ⟨_,_,localEq,inEq,h1,h2,_⟩ := wait
    rw [localEq,inEq,key_eq h1,key_eq h2]
    exact ⟨rfl,rfl,size⟩

structure Covers (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (width : Nat) (stamp : Stamp) (known : SKey → Prop) (limit : Nat) : Prop where
  current : ∀ g ∈ edges p, known (stageKey p width stamp g)
  entry : ∀ r < p.ranks, let st := entryModel P depth q q.hosts[r]!
    st.1.length + st.2.length ≤ limit ∧
    ∀ k ∈ st.1.map (toR ord) ++ (st.2.map Prod.fst).map (toR ord), known k

theorem bound_waits (hf : p.fits = true) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p width stamp known limit)
    (wait : WaitsAre stamp ent (stage p width e) w) : BoundEntry known (max 2 limit) w := by
  obtain ⟨loc,ins,_⟩ := required_keys hw he wait
  have hr := (mem_edges.mp he).1
  cases prev : e.waits p with
  | none =>
    have entry : ent e.rank = .Ok w := by
      simpa only [WaitsAre,stage,prev,DependencySpec.hierarchyPosition] using wait
    simp only [required,prev] at loc ins
    refine ⟨hw.compact _ hr w entry, ?_, ?_⟩
    · rw [loc,ins,List.length_map,List.length_map,List.length_map]
      exact le_max_of_le_right (cover.entry _ hr).1
    · rw [loc,ins]; exact (cover.entry _ hr).2
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,_⟩ := waits_decrease hf he prev
    simp only [required,prev] at loc ins
    constructor
    · simp [TreeProof.CompactEntry,loc,ins]
    · simp [loc,ins,cover.current a ha,cover.current b hb]

structure Sizes (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (width : Nat) (stamp : Stamp) (idf : SKey → Nat) (total : Nat → Nat) : Prop where
  current : ∀ g ∈ edges p, total (idf (stageKey p width stamp g)) = (g.chunk p).2
  entry : ∀ r < p.ranks, ∀ x ∈ (entryModel P depth q q.hosts[r]!).2,
    total (idf (toR ord x.1)) = x.2

theorem accounted {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p width stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (sizes : Sizes P depth ord q p width stamp idf total) (hf : p.fits = true) (he : e ∈ edges p) :
    Accounted idf total (required P depth ord q p width stamp e).2 (demand P depth q p e) := by
  have hr := (mem_edges.mp he).1
  let host := q.hosts[e.rank]!
  let st := entryModel P depth q host
  unfold required demand
  cases prev : e.waits p with
  | none =>
    have ok : StOk P st := mFollow_ok hG hP _ [] q.after false q host ([],[]) (by simp [StOk])
    have waits := (hw.model _ hr).2.waits q rfl
    constructor
    · have key : ∀ k ∈ (st.2.map Prod.fst).map (toR ord), known k :=
        fun k h => (cover.entry _ hr).2 k (List.mem_append_right _ h)
      apply List.Nodup.map_on (fun a ha b hb => unique a b (key a ha) (key b hb))
      exact List.Nodup.map_on (fun a ha b hb =>
        keyOk_inj hG.ordInj hP.unique a b (ok.2 a ha) (ok.2 b hb)) waits.inbound_nodup
    · simp only [List.map_map, Function.comp_def, isum]
      exact congrArg List.sum (List.map_congr_left (sizes.entry _ hr))
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [TreeProof.Accounted, sizes.current b (waits_decrease hf he prev).2.1]

end HierarchyCompiler
