import Proof.Recursive.Chain
import Proof.Recursive.Timers

/-! Compose compiler calls on their actual vector prefixes. Entry bytes
and join storage are bounded from the observed table, including the
two local waits for each of the last two groups. -/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof RecursiveCompiler
open DependencySpec (Group Follows)
open CollectiveWitness (w64 w32 usize_ge)
open TreeProof (JoinTable)
open RecursiveWitness (Capture captured flowId globalProfile shardProfile gatherProfile xs ys
  globalEntry shardEntry gatherEntry global_table shard_table gather_table)

variable {q : Group} {p : Profile} {stamp : Stamp} {fabric : Bool} {base : Nat}
    {entry : Nat → RecursiveWitness.Waits} {key : Key} {S : U64}

theorem global_observed : Observed globalGroup globalProfile globalStamp false 0 globalEntry :=
  ⟨by simp [P],rfl,global_known,global_ids,global_entries_known,global_waits,
    by decide +kernel,global_bytes,global_table⟩

theorem shard_observed : Observed shardGroup shardProfile shardStamp true 48 shardEntry :=
  ⟨by simp [P],rfl,shard_known,shard_ids,shard_entries_known,shard_waits,
    by decide +kernel,shard_bytes,shard_table⟩

theorem gather_observed : Observed gatherGroup gatherProfile gatherStamp false 72 gatherEntry :=
  ⟨by simp,rfl,gather_known,gather_ids,gather_entries_known,gather_waits,
    by decide +kernel,gather_bytes,gather_table⟩

theorem no_refusal (a : Observed q p stamp fabric base entry) (hf : p.fits = true) :
    ¬ FirstRefusal (demand P depth q p) (edges p) := by
  rintro ⟨pre,e,post,eq,_,large⟩
  have he : e ∈ edges p := by rw [eq]; simp
  unfold demand at large
  cases prev : e.waits p with
  | none =>
    rw [prev] at large
    have hr := (mem_edges.mp he).2.1
    rw [← a.len] at hr
    have bound := (bounds a.mem _ hr).2.2
    dsimp only at large
    omega
  | some pair =>
    obtain ⟨s,t⟩ := pair
    simp only [prev] at large
    have small := ((fits_iff p).mp hf).2.2.2.2.1
    have bound := (chunk_bounds hf (waits_decrease hf he prev).2.1).2
    omega

def wordsOf (p : Profile) (q : Group) (base : Nat) (entry : Nat → RecursiveWitness.Waits) :=
  (edges p).flatMap (joinWords p q.hosts base entry)

structure Applied (x : Capture) (q : Group) (p : Profile) (key : Key) (S o : U64)
    (fabric : Bool) (base : Nat) (entry : Nat → RecursiveWitness.Waits)
    (before after : Flows) (j out : JoinTable) : Prop where
  initial : before.val.length = base
  declaration : Declared p key (w32 3) slots S
  star : Star q key fabric
  setup : Setup p key (w32 3) slots (stampOf key o (w64 0) o) S
  ranks : Ranked key
  count : ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
    count.val = p.count
  call : scenario.compile.identities.collective table P before key (o,w64 0,o) = ok (.Ok after)
  size : after.val.length = base + p.count
  emitted : ∃ ent more, after.val = before.val ++ more ∧ Exact P depth ordOf q p ent ∧
    List.Forall₂ (Compiled P depth ordOf q p key S (w32 3) slots (stampOf key o (w64 0) o) ent)
      (edges p) more ∧
    more.map (·.key) = ((edges p).map (stageKey (stampOf key o (w64 0) o))).map flowKey ∧
    Chain x p (stampOf key o (w64 0) o) (edges p) more j out
  words : fvals out.val = fvals j.val ++ wordsOf p q base entry

theorem apply_group (o : U64) (a : Observed q p (stampOf key o (w64 0) o) fabric base entry)
    (star : Star q key fabric) (decl : Declared p key (w32 3) slots S)
    (hq : Follows P q) (nd : q.hosts.Nodup) (hk : q.kind = .collective (specOf key S.val []))
    (shape : Shape p key (w32 3) slots) (total : S.val = p.total)
    (bytes : key.traffic.termination = .Bytes S) (chunk : key.chunk = .EqualRemainderLast)
    (n : p.ranks = 8) (after : afterNamesOf key.after = q.after)
    (lookup : table.collective P o = ok (key,layout))
    (before : Flows) (initial : before.val.length = base)
    (cap : base + p.count ≤ 96) (j : JoinTable) (room : j.val.length ≤ 32) :
    ∃ result out, Applied captured q p key S o fabric base entry before result j out := by
  have len : key.sources.length = p.ranks := by
    have sz := a.len
    rw [← star.sources,ulist,List.length_map] at sz
    exact sz
  have u := usize_ge
  have sq : p.ranks * p.ranks ≤ Usize.max := by rw [n]; omega
  have size : before.val.length + (edges p).length ≤ Usize.max := by
    rw [initial,edges_length]; omega
  have roots : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max := by
    intro r hr
    rw [← a.len] at hr
    exact ⟨(bounds a.mem r hr).1,(bounds a.mem r hr).2.1⟩
  obtain ⟨h,count,R,ent,check,number,_,rank,hw,result⟩ := conformance groups_ok plan_ok hq
    nd hk shape.op shape.ranks total shape.layout decl.2.2.1 decl.2.2.2.2 bytes len chunk sq
    star.sources after (layout := layout) rfl rfl o (w64 0) o lookup roots before size
  rcases result with ⟨_,bad⟩ | ⟨_,result,more,run,eq,sz,pairs,keys,_⟩
  · exact False.elim (no_refusal a h.fits bad)
  obtain ⟨out,chain,words⟩ := chained a star h hw pairs j
    (by rw [edges_length,U32.max_eq]; omega)
  rw [edges_length] at number
  exact ⟨result,out,initial,decl,star,h,⟨R,rank⟩,⟨count,check,number⟩,run,
    by rw [sz,initial,number],⟨ent,more,eq,hw,pairs,keys,chain⟩,words⟩

end RecursiveGroups
