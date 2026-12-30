import Proof.Rendezvous.Scenario
import Proof.Collective.DependencyWitness

/-! The two named groups of the ring fixture. The original entry of
`finish` at rank 0 contains a send and a receipt from `ring`. -/

namespace RendezvousScenario

open Aeneas Aeneas.Std Result RustEndpoints RendezvousProof
open RustEndpoints.scenario.compile
open CollectiveProof
open RendezvousWitness (stamp)
open DependencyWitness (groupOf layoutOf ordinal planOf depth)

def fixture : DependencyWitness.Capture := { groups, entries := [] }
def groupTable : entries.Groups (List DependencyWitness.GroupRow) :=
  { DependencyWitness.table with
    collective := fun _ _ => ok (ringKey, layoutOf ringGroup) }

theorem plan_ok : PlanOk (planOf fixture) (depth fixture) :=
  DependencyWitness.planOk_of (by unfold DependencyWitness.Matches; decide)

theorem groups_ok : GroupsOk groupTable groups (planOf fixture) (ordinal groups) := by
  have tables := DependencyWitness.tables_ok groups plan_ok.unique (by decide)
  refine ⟨?_, fun _ _ => ⟨_, rfl, decide_eq_true_eq.to_iff⟩, ⟨tables.hosts, tables.sorted⟩,
    ?_, by decide, ?_⟩
  · intro a
    refine ⟨DependencyWitness.names a, rfl, ?_⟩
    cases a with
    | none => rfl
    | some a => cases a <;> rfl
  · intro q hq
    have hit := find_self plan_ok.unique hq
    change DependencySpec.find (groups.map groupOf) q.name = some q at hit
    simp only [groupTable, DependencyWitness.table, hit]
  · intro q hq C hk
    change q ∈ [groupOf ringGroup, groupOf finishGroup] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · change DependencySpec.Kind.collective collective = .collective C at hk
      cases hk
      refine ⟨ringKey, layoutOf ringGroup, 9000#u64, rfl,
        admitted.1, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact identity_agrees ringKey 9000#u64 [] rfl _ rfl rfl
      all_goals simp [collective, ringGroup, DependencyWitness.collectiveOf, CollectiveWitness.algorithmOf]
    · have eq := List.mem_singleton.1 hq
      rw [eq] at hk
      cases hk

def finishAfter : Option AfterGroups := some (.One "ring")
def message (i : Nat) := address stamp pos (.message i)

/-- One real pair of lists before the two passes over successor keys. -/
def FinishEntry (w : Waits) : Prop :=
  (∃ R, entries.ranks groupTable groups finishAfter (alloc.vec.Vec.deref ringKey.sources) = ok R ∧
    entries.entry groupTable groups finishAfter R (0#u32, 0#u64) = ok (.Ok w)) ∧
  keysOf w.1 = [message 7] ∧ keysOf w.2.1 = [message 11] ∧ w.2.2.val = 3000

theorem finish_entry : ∃ w, FinishEntry w := by
  let g := groupOf finishGroup
  have member : g ∈ planOf fixture := List.mem_cons_of_mem _ List.mem_cons_self
  have known := plan_ok.known g member
  obtain ⟨R, made, ranks⟩ := after_ranks_spec groupTable groups _ _ groups_ok.tables
    afterNamesOf groups_ok.names finishAfter (by
      intro nm hn
      obtain ⟨q, found, -⟩ := known nm hn
      exact ⟨q, find_mem found⟩) (alloc.vec.Vec.deref ringKey.sources)
  have size : (entryModel (planOf fixture) (depth fixture) g 0).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel (planOf fixture) (depth fixture) g 0).2.length + 2 ^ 31 < Usize.max := by
    change 1 + 2 ^ 31 < Usize.max ∧ 1 + 2 ^ 31 < Usize.max
    have := CollectiveWitness.usize_ge
    omega
  obtain ⟨r, call, out, _⟩ := entry_spec groups_ok plan_ok
    (keyOk_inj groups_ok.ordInj plan_ok.unique) g (by decide) known (plan_ok.nodup g member)
    finishAfter rfl R ranks 0#u32 0#u64 (by decide) rfl size.1 size.2
  obtain ⟨w, rfl, sent, received, bytes⟩ := out.1 (by change 3000 ≤ U64.max; scalar_tac)
  exact ⟨w, ⟨R, made, call⟩, sent, received, bytes⟩

/-- The ring itself has no named predecessor, at either endpoint. -/
theorem no_parent (o : RendezvousSpec.Out) (ranks : entries.AfterRanks) :
    entryAt groupTable groups ringKey ranks o = ok (.Ok (.None, .None, 0#u64)) := by
  unfold entryAt
  split
  · have names : groupTable.names groups ringKey.after = ok (DependencyWitness.names none) := rfl
    simp only [entries.entry, entries.follow, names, lift, bind_ok, uncurry_apply_pair]
    rw [entries.follow_loop.eq_def]
    simp [DependencyWitness.names]
  · rfl

end RendezvousScenario
