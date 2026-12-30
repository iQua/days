import Proof.Broadcast.Recheck
import Proof.Broadcast.Completion
import Proof.Recursive.Conformance

/-! From checked shape and host placement to the full call of
identities::collective, including rank lookup, exact reservation, failures
and every dependency record. The current group need not have a name. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Plan Group Follows)
open RecursiveCompiler (flowKey flowKey_injective)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge}
    {key : Key} {S : U64} {f : Flow} {layout : Layout}

theorem Emitted.key_eq_flow (h : Emitted p key S stamp ent e f) :
    f.key = flowKey (stageKey stamp e) := by
  obtain ⟨_,_,pos,_,_,hp,_,_,rfl⟩ := h
  have eq := key_eq (stamp := stamp) (e := e)
    (actual := .Collective stamp.collective stamp.duplicate_ordinal (.Message pos)) ⟨pos,rfl,hp⟩
  rw [← eq]; rfl

theorem compiled_keys {es : List Edge} {fs : List Flow}
    (hs : List.Forall₂ (Compiled P depth ord q p key S stamp ent) es fs) :
    fs.map (·.key) = (es.map (stageKey stamp)).map flowKey := by
  induction hs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, List.map_cons, h.2.1.key_eq_flow, ih]

theorem collective_ok (h : Setup p key stamp S) (ad : Admitted key S)
    (hosts : ulist key.sources.val = q.hosts) (after : afterNamesOf key.after = q.after)
    (rings : layout.rings.val = []) (positions : layout.positions.val = []) :
    CollOk q (specOf key S.val (parameters p)) key layout S := by
  have ha : (specOf key S.val (parameters p)).algorithm = .broadcast := h.alg
  refine ⟨ad,rfl,identity_agrees _ _ _ h.empty _ rings positions,hosts,after,
    ?_,?_,?_,?_,?_,?_,by rw [ha]; simp⟩
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · rw [ha]; simp
  · exact fun _ => completion_spec h.toShape ha h.bytes h.ranks h.total h.profile_eq

/-- All successful calls preserve the initial vector and append the exact
edge order, with no repeated canonical key even when every rank has the
same entry. The failure branch identifies the offending gate. -/
def Ordered {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (key : Key) (S : U64) (o d i : U64)
    (ent : Entries) (before : Flows) (count : U64) : Prop :=
  let call := scenario.compile.identities.collective GI groups before key (o,d,i)
  let stamp := stampOf key o d i
  (call = ok (.Err .Join) ∧ FirstRefusal (demand P depth q p) (edges p)) ∨
    ((∀ g ∈ edges p, demand P depth q p g < 2^64) ∧
      ∃ out more, call = ok (.Ok out) ∧ out.val = before.val ++ more ∧
        out.val.length = before.val.length + count.val ∧
        List.Forall₂ (Compiled P depth ord q p key S stamp ent) (edges p) more ∧
        more.map (·.key) = ((edges p).map (stageKey stamp)).map flowKey ∧
        (more.map (·.key)).Nodup)

theorem ordered (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hq : Follows P q) (hnd : q.hosts.Nodup)
    (hk : q.kind = .collective (specOf key S.val (parameters p)))
    (hco : CollOk q (specOf key S.val (parameters p)) key layout S) {o d i : U64}
    (lookup : GI.collective groups o = ok (key, layout))
    (h : Setup p key (stampOf key o d i) S)
    (room : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (before : Flows) (cap : before.val.length + (edges p).length ≤ Usize.max) :
    ∃ count R ent, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 ∧
      scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      Exact P depth ord q p ent ∧ Ordered GI groups P depth ord q p key S o d i ent before count := by
  obtain ⟨R, rank, _⟩ := after_ranks_spec GI groups (fun nm => ∃ g ∈ P, g.name = nm)
    (hostsOf P) hG.tables afterNamesOf hG.names key.after (by
      rw [hco.after]
      intro nm mem
      obtain ⟨g, hg, _⟩ := hq.known nm mem
      exact ⟨g, find_mem hg⟩) (alloc.vec.Vec.deref key.sources)
  obtain ⟨count,ent,res,call,len,small,hw,run,lower⟩ := rooted hG hP hq hnd hk hco lookup rank h
    (by simpa only [specOf,h.ranks] using room) before cap
  have output := result_spec hw (List.Subset.refl _) lower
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
      exact List.Nodup.map flowKey_injective (keys_nodup h.valid _)

/-- The producing calls establish the permutation and the stored positions.
The original prefix, all three ordinals and named or anonymous entry are arbitrary. -/
theorem conformance (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hq : Follows P q) (hnd : q.hosts.Nodup) (hk : q.kind = .collective (specOf key S.val (parameters p)))
    (op : key.algorithm = .Broadcast) (n : key.flow_count.val = p.ranks)
    (total : S.val = p.total) (check : Calls key p S)
    (small : p.ranks ≤ 2^31)
    (bytes : key.traffic.termination = .Bytes S) (sources : key.sources.length = p.ranks)
    (chunk : key.chunk = .EqualRemainderLast) (square : p.ranks * p.ranks ≤ Usize.max)
    (hosts : ulist key.sources.val = q.hosts) (after : afterNamesOf key.after = q.after)
    (rings : layout.rings.val = []) (positions : layout.positions.val = []) (o d i : U64)
    (lookup : GI.collective groups o = ok (key, layout))
    (room : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (before : Flows) (cap : before.val.length + (edges p).length ≤ Usize.max) :
    Setup p key (stampOf key o d i) S ∧
    ∃ count R ent, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 ∧
      scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      Exact P depth ord q p ent ∧ Ordered GI groups P depth ord q p key S o d i ent before count := by
  have geometry := Shape.of_calls op n total check
  have ad := geometry.admitted bytes sources small square
  have h := setup geometry ad total chunk o d i
  exact ⟨h,ordered hG hP hq hnd hk (collective_ok h ad hosts after rings positions) lookup h
    room before cap⟩

end BroadcastCompiler
