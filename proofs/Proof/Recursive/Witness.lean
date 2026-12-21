import Proof.Recursive.Instances

/-! One real image, six declaration groups, 120 rows. Bind the three
recursive compiler results to the same ordered ID and join tables, then
append the actual compute calls. The fixture also checks every declared
message, the checker-side expansion and the observed release stream. -/

namespace RecursiveWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec RecursiveCompiler CollectiveProof
open RecursiveGroups
open CollectiveWitness (w64 vec)
open TreeProof (JoinTable)

def expectedJoins : List Nat :=
  [41,106,26,111,47,104,35,108,29,110,44,105,38,107,32,109,
   50,112,53,113,56,114,59,115,62,116,65,117,68,118,71,119]

theorem global_words : wordsOf globalProfile globalGroup 0 globalEntry = [] := by decide +kernel

theorem shard_words :
    wordsOf shardProfile shardGroup 48 shardEntry = expectedJoins.take 16 := by decide +kernel

theorem gather_words :
    wordsOf gatherProfile gatherGroup 72 gatherEntry = expectedJoins.drop 16 := by decide +kernel

structure Realized (x : Capture) (words : List Nat) : Prop where
  checked : Verified x
  symbolic : Correct x
  plan : PlanOk P depth
  groups : GroupsOk table P P ordOf
  order : canonical.map idFn = List.range 120
  unique : canonical.Nodup
  joinCount : words.length = 32
  calls : ∃ a b c u v w,
    Applied x globalGroup globalProfile globalKey (w64 8000) (w64 0)
      false 0 globalEntry (vec []) a (vec []) u ∧
    Applied x shardGroup shardProfile shardKey (w64 4008) (w64 1)
      true 48 shardEntry a b u v ∧
    Applied x gatherGroup gatherProfile gatherKey (w64 4008) (w64 2)
      false 72 gatherEntry b c v w ∧
    fvals w.val = words ∧ Timed x c

theorem applies : Realized captured expectedJoins := by
  refine ⟨verified,correct,plan_ok,groups_ok,ids_order,RecursiveGroups.keys_nodup,rfl,?_⟩
  obtain ⟨a,u,h1⟩ := apply_group (w64 0) global_observed
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ global_declared global_follows (by decide) rfl
    global_shape rfl rfl rfl rfl rfl global_lookup (vec []) rfl (by decide) (vec []) (by decide)
  have uj : fvals u.val = [] := by rw [h1.words,global_words]; rfl
  have ul : u.val.length ≤ 32 := by
    have z := congrArg List.length uj
    simp only [fvals,List.length_map,List.length_nil] at z
    omega
  obtain ⟨b,v,h2⟩ := apply_group (w64 1) shard_observed
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ shard_declared shard_follows (by decide) rfl
    shard_shape rfl rfl rfl rfl rfl shard_lookup a h1.size (by decide) u ul
  have vj : fvals v.val = expectedJoins.take 16 := by rw [h2.words,uj,shard_words,List.nil_append]
  have vl : v.val.length ≤ 32 := by
    have z := congrArg List.length vj
    simp only [fvals,List.length_map] at z
    rw [z]; decide
  obtain ⟨c,w,h3⟩ := apply_group (w64 2) gather_observed
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ gather_declared gather_follows (by decide) rfl
    gather_shape rfl rfl rfl rfl rfl gather_lookup b h2.size (by decide) v vl
  exact ⟨a,b,c,u,v,w,h1,h2,h3,by rw [h3.words,vj,gather_words,List.take_append_drop],
    timed c h3.size⟩

end RecursiveWitness
