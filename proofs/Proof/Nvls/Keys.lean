import Proof.Nvls.Waits
import Proof.Trees.Activation

/-! The rank and phase distinguish every local timer from messages.
The typed predecessor lists retain their original order until resolution.
In particular a reduction appends the stripe to the entry's receipts. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group EntryWaits nvlsPosition)
open TreeProof (CompactEntry BoundEntry Accounted)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {ent : Entries} {e : Action} {w : Waits}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

structure Exact (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (ent : Entries) : Prop where
  valid : p.valid = true
  model : ∀ r < p.ranks, Out ord (entryModel P depth q q.hosts[r]!) (ent r) ∧
    EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
      (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)
  compact : ∀ r < p.ranks, ∀ w, ent r = .Ok w → CompactEntry w

noncomputable def required (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (a : Rail) (stamp : Stamp) (e : Action) : List SKey × List SKey :=
  let st := if e.entry then entryModel P depth q q.hosts[e.source p]! else ([],[])
  (st.1.map (toR ord) ++ e.localWaits.map (stageKey p a stamp),
    (st.2.map Prod.fst).map (toR ord) ++ (e.inbound p).map (stageKey p a stamp))

noncomputable def demand (P : Plan) (depth : String → Nat) (q : Group) (p : Profile)
    (e : Action) : Nat :=
  (if e.entry then isum (entryModel P depth q q.hosts[e.source p]!).2 else 0) +
    payload p (e.inbound p)

structure Covers (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (stamp : Stamp) (known : SKey → Prop) (limit : Nat) : Prop where
  current : ∀ g ∈ p.actions, known (stageKey p a stamp g)
  entry : ∀ r < p.ranks, let st := entryModel P depth q q.hosts[r]!
    st.1.length + st.2.length ≤ limit ∧
    ∀ k ∈ st.1.map (toR ord) ++ (st.2.map Prod.fst).map (toR ord), known k
  external : ∀ r < p.ranks, ∀ k ∈ ((entryModel P depth q q.hosts[r]!).2.map Prod.fst).map (toR ord),
    ∀ e ∈ p.actions, k ≠ stageKey p a stamp e

structure Sizes (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (stamp : Stamp) (idf : SKey → Nat) (total : Nat → Nat) : Prop where
  current : ∀ g ∈ p.actions, total (idf (stageKey p a stamp g)) = g.bytes p
  entry : ∀ r < p.ranks, ∀ x ∈ (entryModel P depth q q.hosts[r]!).2,
    total (idf (toR ord x.1)) = x.2

theorem Exact.rel (hw : Exact P depth ord q p ent) {r : Nat} (hr : r < p.ranks)
    (entry : ent r = .Ok w) : Rel ord (entryModel P depth q q.hosts[r]!) w := by
  have out := (hw.model r hr).1
  rw [entry] at out
  by_cases le : isum (entryModel P depth q q.hosts[r]!).2 ≤ U64.max
  · obtain ⟨_,eq,rel⟩ := out.1 le
    cases eq; exact rel
  · cases out.2 (Nat.lt_of_not_ge le)

theorem required_keys (hw : Exact P depth ord q p ent) (he : e ∈ p.actions)
    (wait : WaitsFor p a stamp ent e w) :
    keysOf w.1 = (required P depth ord q p a stamp e).1 ∧
    keysOf w.2.1 = (required P depth ord q p a stamp e).2 ∧
    w.2.2.val = demand P depth q p e := by
  have hr := (action_bounds hw.valid he).1
  cases e with
  | send j r =>
    have rel := hw.rel hr wait
    simpa [required,demand,Action.entry,Action.localWaits,Action.inbound,payload,CollectiveProof.Rel] using rel
  | reduce j =>
    obtain ⟨base,entry,l,i,n⟩ := wait
    have rel := hw.rel hr entry
    simp only [required,demand,Action.entry,Action.localWaits,Action.inbound,↓reduceIte,
      List.map_nil,List.append_nil,l,i,n,rel.1,rel.2.1,rel.2.2,and_self]
  | deliver j r =>
    subst w
    simp [required,demand,Action.entry,Action.localWaits,Action.inbound,keysOf,payload]

theorem bound_waits (he : e ∈ p.actions) (hw : Exact P depth ord q p ent)
    (cover : Covers P depth ord q p a stamp known limit)
    (wait : WaitsFor p a stamp ent e w) : BoundEntry known (limit + p.ranks) w := by
  obtain ⟨loc,ins,_⟩ := required_keys hw he wait
  have hr := (action_bounds hw.valid he).1
  have core := cover.entry _ hr
  have two := ranks_two hw.valid
  have internal : ∀ k ∈ (e.localWaits ++ e.inbound p).map (stageKey p a stamp), known k := by
    intro k hk
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
    exact cover.current g (wait_decreases hw.valid he hg).1
  cases e with
  | send j r =>
    simp only [required,Action.localWaits,Action.inbound,Action.entry,↓reduceIte,
      List.map_nil,List.append_nil] at loc ins
    refine ⟨hw.compact _ hr w wait,?_,?_⟩
    · rw [loc,ins,List.length_map,List.length_map,List.length_map]
      exact core.1.trans (Nat.le_add_right ..)
    · rw [loc,ins]; exact core.2
  | reduce j =>
    obtain ⟨base,entry,left,app,_⟩ := wait
    have nonempty : keysOf w.2.1 ≠ [] := by
      intro eq
      have len := congrArg List.length (app.symm.trans eq)
      rw [List.length_append,List.length_map,input_length hw.valid,List.length_nil] at len
      omega
    simp only [required,Action.localWaits,Action.inbound,Action.entry,↓reduceIte,
      List.map_nil,List.append_nil,List.nil_append] at loc ins internal
    refine ⟨⟨by rw [left];exact (hw.compact _ hr base entry).1,fun z => False.elim (nonempty z)⟩,
      ?_,?_⟩
    · rw [loc,ins,List.length_map,List.length_append,List.length_map,List.length_map,
        List.length_map,input_length hw.valid]
      rw [← Nat.add_assoc]
      exact Nat.add_le_add core.1 (Nat.sub_le ..)
    · rw [loc,ins,← List.append_assoc]
      exact fun k hk => (List.mem_append.mp hk).elim (core.2 k) (internal k)
  | deliver j r =>
    change w = _ at wait
    subst w
    have here := internal _ List.mem_cons_self
    simp [BoundEntry,CompactEntry,keysOf,here]
    omega

end NvlsCompiler
