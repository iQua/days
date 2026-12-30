import Proof.Broadcast.Rooted
import Proof.Trees.Activation

/-! The predecessor keys and their deduplicated byte count, with an
inline receipt for each relay and all group waits at the root. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Group Plan)
open TreeProof (BoundEntry Accounted)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge} {w : Waits}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

theorem stageKey_injective {a b : Edge} (h : p.valid = true)
    (ha : a ∈ edges p) (hb : b ∈ edges p)
    (eq : stageKey stamp a = stageKey stamp b) : a = b := by
  obtain ⟨ac,ar,_⟩ := mem_edges.mp ha
  obtain ⟨bc,br,_⟩ := mem_edges.mp hb
  have n := rank_bound h
  have c := channel_bound h
  simp only [stageKey, DependencySpec.broadcastPosition] at eq
  injection eq with _ _ place
  injection place with pos
  injection pos with _ chan r j
  have channel := congrArg (fun x : U32 => x.val) chan
  have rank := congrArg (fun x : U32 => x.val) r
  rw [u32_val _ (ac.trans c), u32_val _ (bc.trans c)] at channel
  rw [u32_val _ (ar.trans n), u32_val _ (br.trans n)] at rank
  exact Option.some.inj ((mem_edges.mp ha).2.2.symm.trans (by
    rw [channel,rank]; exact (mem_edges.mp hb).2.2))

theorem keys_nodup (h : p.valid = true) (stamp : Stamp) :
    ((edges p).map (stageKey stamp)).Nodup :=
  List.Nodup.map_on (fun _ a _ b => stageKey_injective h a b) (edges_nodup h)

noncomputable def required (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (stamp : Stamp) (e : Edge) : List SKey × List SKey :=
  match e.wait p with
  | none =>
    let st := entryModel P depth q q.hosts[e.rank]!
    (st.1.map (toR ord), (st.2.map Prod.fst).map (toR ord))
  | some b => ([], [stageKey stamp b])

theorem required_keys (hw : Exact P depth ord q p ent) (he : e ∈ edges p)
    (wait : WaitsAre stamp ent (stage p e) w) :
    keysOf w.1 = (required P depth ord q p stamp e).1 ∧
    keysOf w.2.1 = (required P depth ord q p stamp e).2 ∧
    w.2.2.val = demand P depth q p e := by
  have size := waits_bytes hw he wait
  simp only [WaitsAre, stage, DependencySpec.broadcastPosition] at wait
  unfold required
  cases prev : e.wait p with
  | none =>
    rw [prev] at wait
    rw [demand,prev]
    exact TreeProof.out_ok (wait ▸ (hw.model _ (mem_edges.mp he).2.1).1 :
      Out ord (entryModel P depth q q.hosts[e.rank]!) (.Ok w))
  | some b =>
    rw [prev] at wait
    obtain ⟨_,localEq,inEq,h2,_⟩ := wait
    rw [localEq,inEq,key_eq h2]
    exact ⟨rfl,rfl,size⟩

structure Covers (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (known : SKey → Prop) (limit : Nat) : Prop where
  current : ∀ g ∈ edges p, known (stageKey stamp g)
  entry : ∀ r < p.ranks, let st := entryModel P depth q q.hosts[r]!
    st.1.length + st.2.length ≤ limit ∧
    ∀ k ∈ st.1.map (toR ord) ++ (st.2.map Prod.fst).map (toR ord), known k

theorem bound_waits (hf : p.valid = true) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p stamp known limit)
    (wait : WaitsAre stamp ent (stage p e) w) : BoundEntry known (max 1 limit) w := by
  obtain ⟨loc,ins,_⟩ := required_keys hw he wait
  have hr := (mem_edges.mp he).2.1
  cases prev : e.wait p with
  | none =>
    have entry : ent e.rank = .Ok w := by
      simpa only [WaitsAre,stage,prev,DependencySpec.broadcastPosition] using wait
    simp only [required,prev] at loc ins
    refine ⟨hw.compact _ hr w entry, ?_, ?_⟩
    · rw [loc,ins,List.length_map,List.length_map,List.length_map]
      exact le_max_of_le_right (cover.entry _ hr).1
    · rw [loc,ins]; exact (cover.entry _ hr).2
  | some b =>
    have hb := (wait_decreases hf he prev).1
    simp only [required,prev] at loc ins
    constructor
    · simp only [WaitsAre,stage,prev] at wait
      obtain ⟨_,empty,_⟩ := wait
      simp [TreeProof.CompactEntry,empty,ins]
    · simp [loc,ins,cover.current b hb]

structure Sizes (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (idf : SKey → Nat) (total : Nat → Nat) : Prop where
  current : ∀ g ∈ edges p, total (idf (stageKey stamp g)) = (g.chunk p).2
  entry : ∀ r < p.ranks, ∀ x ∈ (entryModel P depth q q.hosts[r]!).2,
    total (idf (toR ord x.1)) = x.2

theorem accounted {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (sizes : Sizes P depth ord q p stamp idf total) (hf : p.valid = true) (he : e ∈ edges p) :
    Accounted idf total (required P depth ord q p stamp e).2 (demand P depth q p e) := by
  have hr := (mem_edges.mp he).2.1
  let host := q.hosts[e.rank]!
  let st := entryModel P depth q host
  unfold required demand
  cases prev : e.wait p with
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
  | some b =>
    simp [TreeProof.Accounted, sizes.current b (wait_decreases hf he prev).1]

end BroadcastCompiler
