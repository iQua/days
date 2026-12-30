import Proof.Collective.Resolution
import Proof.Collective.Entry

/-! With CTS, even a receiver that sends no data can post a grant. A compute
dependency at that host delays the grant and need not cover the sender. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result RustEndpoints

/-- A rail broadcast supplies its root and the receivers of routed stripes.
Every other CTS group supplies its full source list. -/
theorem rendezvous_hosts (key : scenario.compile.CollectiveKey) (config : scenario.compile.rendezvous.Config)
    (enabled : key.rendezvous = some config) (rail : Option (Slice U64)) :
    scenario.compile.plan.entry_hosts key rail = ok (rail.getD (alloc.vec.Vec.deref key.sources)) := by
  cases rail <;> simp only [scenario.compile.plan.entry_hosts, enabled, core.option.Option.is_some,
    Option.isSome_some, ite_true, Option.getD]

/-- A single known compute group gates a CTS collective exactly when it
meets a starting host. In particular, a receiver may be the only such host,
and a group confined to local broadcast relays is disjoint. -/
theorem receiver_after {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (key : scenario.compile.CollectiveKey) (config : scenario.compile.rendezvous.Config)
    (enabled : key.rendezvous = some config) (rail : Option (Slice U64))
    (pos : 0 < (rail.getD (alloc.vec.Vec.deref key.sources)).val.length)
    (names : Slice String) (nm : String) (sole : names.val = [nm])
    (tasks : Slice U64) (compute : F nm = some (.Compute tasks)) :
    ∃ xs, scenario.compile.plan.entry_hosts key rail = ok xs ∧
      (scenario.compile.groups.check LI lookup xs (some key.algorithm) names true = ok (.Ok ()) ↔
        ∃ host ∈ ulist xs.val, host ∈ ulist tasks.val) := by
  let xs := rail.getD (alloc.vec.Vec.deref key.sources)
  obtain ⟨r, call, rule⟩ := check_spec LI lookup F hL xs (some key.algorithm) names true pos
  refine ⟨xs, rendezvous_hosts key config enabled rail, ?_⟩
  have take : (ulist xs.val).take xs.val.length = ulist xs.val := by
    simp [ulist, ← List.map_take]
  simp only [call, Result.ok.injEq, rule, sole, ite_true, Option.isSome_some, take]
  constructor
  · intro h
    by_cases eq : theirsOf (.Compute tasks) = ulist xs.val
    · change ulist tasks.val = ulist xs.val at eq
      have ne : ulist xs.val ≠ [] := by
        have size : 0 < xs.val.length := pos
        simpa [ulist, List.length_pos_iff] using size
      obtain ⟨host, member⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨host, member, eq.symm ▸ member⟩
    exact h.meets nm (List.mem_singleton_self _) _ compute eq
  · intro meet
    constructor
    · simp
    · intro label h
      rw [List.mem_singleton] at h
      subst label
      exact ⟨_, compute, trivial⟩
    · intro label h f found _
      rw [List.mem_singleton] at h
      subst label
      rw [compute, Option.some.injEq] at found
      subst f
      exact meet
    · intro bad; cases bad
    · exact fun _ _ => ⟨nm, List.mem_singleton_self _, _, compute, rfl⟩

open DependencySpec

/-- The same `entry` implementation supplies the gate of any rank after
the CTS check, even with a single compute on a subset of the hosts. -/
theorem rendezvous_entry {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (g : Group)
    {F : String → Option scenario.compile.groups.Found} (matchesPlan : FMatches F P)
    (starts : List Nat) (rules : GroupRules true F g.after starts starts true)
    (hnd : g.hosts.Nodup) (a : Option scenario.compile.AfterGroups) (ha : afterNamesOf a = g.after)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups (hostsOf P) g.after g.hosts R)
    (rank : U32) (host : U64) (hr : rank.val < g.hosts.length) (hh : g.hosts[rank.val]! = host.val)
    (roomL : (entryModel P depth g host.val).1.length + 2 ^ 31 < Usize.max)
    (roomI : (entryModel P depth g host.val).2.length + 2 ^ 31 < Usize.max) :
    ∃ res, scenario.compile.entries.entry GI groups a R (rank, host) = ok res ∧
      Out ordOf (entryModel P depth g host.val) res ∧
      EntryWaits P g.after host.val (entryModel P depth g host.val).1
        (entryModel P depth g host.val).2 (isum (entryModel P depth g host.val).2) := by
  refine entry_spec hG hP hinj g rules.once ?_ hnd a ha R hR rank host hr hh roomL roomI
  intro nm hm
  obtain ⟨f, hf, staged⟩ := rules.known nm hm
  obtain ⟨q, hq⟩ := find_of_some matchesPlan hf
  obtain ⟨_, _, ranks⟩ := (matchesPlan nm).2 f q hf hq
  exact ⟨q, hq, ranks.mp staged⟩

end CollectiveProof
