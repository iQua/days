import Proof.Nvls.Recheck
import Proof.Nvls.Rooted
import Proof.Recursive.Conformance

/-! From checked shape and host placement to the full call of
identities::collective, including rank lookup, exact reservation, failures
and every dependency record. The current group need not have a name. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group Follows)
open RecursiveCompiler (flowKey flowKey_injective)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {ent : Entries}
    {key : Key} {S : U64} {layout : Layout}

theorem compiled_keys {es : List Action} {fs : List Flow}
    (hs : List.Forall₂ (Compiled P depth ord q p a key S stamp ent) es fs) :
    fs.map (·.key) = (es.map (stageKey p a stamp)).map flowKey := by
  induction hs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, List.map_cons, h.2.1.key_eq_flow, ih]

/-- All successful calls preserve the initial vector and append the exact
stripe order, with no repeated canonical key even when every rank has the
same entry. The failure branch identifies the offending gate. -/
def Ordered {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (key : Key) (S : U64) (o d i : U64)
    (ent : Entries) (before : Flows) (count : U64) : Prop :=
  let call := scenario.compile.identities.collective GI groups before key (o,d,i)
  let stamp := stampOf key o d i
  (call = ok (.Err .Join) ∧ FirstRefusal (demand P depth q p) p.actions) ∨
    ((∀ g ∈ p.actions, demand P depth q p g < 2^64) ∧
      ∃ out more, call = ok (.Ok out) ∧ out.val = before.val ++ more ∧
        out.val.length = before.val.length + count.val ∧
        List.Forall₂ (Compiled P depth ord q p a key S stamp ent) p.actions more ∧
        more.map (·.key) = (p.actions.map (stageKey p a stamp)).map flowKey ∧
        (more.map (·.key)).Nodup)

theorem ordered (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hq : Follows P q) (hnd : q.hosts.Nodup)
    (hk : q.kind = .collective (specOf key S.val (parameters p a)))
    (hco : CollOk q (specOf key S.val (parameters p a)) key layout S) {o d i : U64}
    (lookup : GI.collective groups o = ok (key, layout))
    (h : Setup p a key (stampOf key o d i) S)
    (room : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (before : Flows) (cap : before.val.length + p.actions.length ≤ Usize.max) :
    ∃ count R ent, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = p.actions.length ∧ count.val < 2^32 ∧
      scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      Exact P depth ord q p ent ∧ Ordered GI groups P depth ord q p a key S o d i ent before count := by
  obtain ⟨R, rank, _⟩ := after_ranks_spec GI groups (fun nm => ∃ g ∈ P, g.name = nm)
    (hostsOf P) hG.tables afterNamesOf hG.names key.after (by
      rw [hco.after]
      intro nm mem
      obtain ⟨g, hg, _⟩ := hq.known nm mem
      exact ⟨g, find_mem hg⟩) (alloc.vec.Vec.deref key.sources)
  obtain ⟨count,ent,res,call,len,small,hw,run,lower⟩ := rooted hG hP hq hnd hk hco lookup rank h
    (by simpa only [specOf,h.ranks] using room) before cap
  have output := result_spec hw lower
  refine ⟨count,R,ent,call,len,small,rank,hw,?_⟩
  cases res with
  | Err err => cases err; exact .inl ⟨run,output⟩
  | Ok out =>
    obtain ⟨fits,more,eq,emitted⟩ := output
    have compiled := recheck_all hG hP h hw (List.Subset.refl _) emitted
    have keys := compiled_keys compiled
    refine .inr ⟨fits,out,more,run,eq,?_,compiled,keys,?_⟩
    · rw [eq,List.length_append,len]
      exact congrArg (before.val.length + ·) emitted.length_eq.symm
    · rw [keys]
      exact List.Nodup.map flowKey_injective (keys_nodup h.toShape _)

/-- The prefix, ordinal and duplicate ordinal are arbitrary. The collective
ID also indexes the timer namespace so it must fit the reserved bits. -/
theorem conformance (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hq : Follows P q) (hnd : q.hosts.Nodup) (hk : q.kind = .collective (specOf key S.val (parameters p a)))
    (geometry : Shape p a key) (total : S.val = p.total)
    (small : p.ranks ≤ 2^31)
    (bytes : key.traffic.termination = .Bytes S) (sources : key.sources.length = p.ranks)
    (chunk : key.chunk = .EqualRemainderLast) (square : p.ranks * p.ranks ≤ Usize.max)
    (hosts : ulist key.sources.val = q.hosts) (after : afterNamesOf key.after = q.after)
    (rings : layout.rings.val = []) (positions : layout.positions.val = []) (o d i : U64)
    (gid : i.val < 2^30) (lookup : GI.collective groups o = ok (key, layout))
    (room : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (before : Flows) (cap : before.val.length + p.actions.length ≤ Usize.max) :
    Setup p a key (stampOf key o d i) S ∧
    ∃ count R ent, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = p.actions.length ∧ count.val < 2^32 ∧
      scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      Exact P depth ord q p ent ∧ Ordered GI groups P depth ord q p a key S o d i ent before count := by
  have ad := geometry.admitted bytes sources small square
  have h := setup geometry ad total chunk o d i gid
  exact ⟨h,ordered hG hP hq hnd hk (collective_ok h ad hosts after rings positions) lookup h
    room before cap⟩

end NvlsCompiler
