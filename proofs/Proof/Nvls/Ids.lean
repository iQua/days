import Proof.Nvls.Groups
import Proof.Nvls.Waits
import Proof.Trees.Ids

/-! Each private reduction receives a collective stage key. Its manifest
uses a high compute ID, but the flow occupies its head's canonical slot.
The two ordinary compute groups occupy the final eight positions. -/

namespace NvlsGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec NvlsCompiler CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64)
open NvlsWitness (p a captured hosts enter flowId)

def stamp := stampOf key (w64 0) (w64 0) (w64 0)

private def timerKeys (q : Group) : List SKey :=
  (List.range q.hosts.length).map fun r => .Compute (ordOf q.name) (u32 r)

def canonical := p.actions.map (stageKey p a stamp) ++ timers.flatMap timerKeys

def known (k : SKey) : Prop := k ∈ canonical

def idOf (k : SKey) : U64 := w64 (canonical.idxOf k)

def idFn (k : SKey) := (idOf k).val

def total (n : Nat) := ((captured.rows[n]?).map fun z => z.carrier.getD 1 0).getD 0

theorem key_count : canonical.length = captured.rows.length := by
  rw [NvlsWitness.size]
  decide +kernel

theorem keys_nodup : canonical.Nodup := by decide +kernel

theorem id_index {k : SKey} (h : known k) : idFn k = canonical.idxOf k := by
  have hi := List.idxOf_lt_length_iff.mpr (show k ∈ canonical from h)
  rw [key_count, NvlsWitness.size] at hi
  simp only [idFn, idOf, w64, UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (by omega : canonical.idxOf k < 2^64)]

theorem id_lt {k : SKey} (h : known k) : idFn k < captured.rows.length := by
  rw [id_index h, ← key_count]; exact List.idxOf_lt_length_iff.mpr h

theorem id_inj {a b : SKey} (ha : known a) (hb : known b) (eq : idFn a = idFn b) :
    a = b := by
  rw [id_index ha, id_index hb] at eq
  have ea := List.getElem?_idxOf (show a ∈ canonical from ha)
  rw [eq, List.getElem?_idxOf hb] at ea
  exact (Option.some.inj ea).symm

theorem id_at (i : Nat) (hi : i < canonical.length) : idFn canonical[i] = i := by
  rw [id_index (List.getElem_mem _)]
  exact keys_nodup.idxOf_getElem i hi

theorem ids_order : canonical.map idFn = List.range captured.rows.length := by
  apply List.ext_getElem
  · simp [key_count]
  · intro i hi h
    rw [List.getElem_map, List.getElem_range, id_at]

def ids : scenario.compile.identities.Ids Unit :=
  { TreeGroups.ids with id := fun _ k =>
    if k ∈ canonical then ok (idOf k) else fail .panic }

theorem ids_ok : IdsOk ids () known idFn := by
  refine ⟨?_, TreeGroups.ids_ok.ascending, TreeGroups.ids_ok.append⟩
  intro k hk
  exact ⟨idOf k, by simp [ids, show k ∈ canonical from hk], rfl⟩

private theorem stage_at (e : Action) (he : e ∈ p.actions) :
    known (stageKey p a stamp e) ∧ idFn (stageKey p a stamp e) = flowId p e := by
  have hit : canonical[flowId p e]? = some (stageKey p a stamp e) := by
    have lt := List.idxOf_lt_length_of_mem he
    rw [canonical, flowId, List.getElem?_append_left (by simpa using lt),
      List.getElem?_map, List.getElem?_idxOf he]
    rfl
  obtain ⟨hi, found⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← found]
  exact ⟨List.getElem_mem _, id_at _ hi⟩

theorem known_stage (e : Action) (he : e ∈ p.actions) :
    known (stageKey p a stamp e) := (stage_at e he).1

theorem ids_stage (e : Action) (he : e ∈ p.actions) :
    idFn (stageKey p a stamp e) = flowId p e := (stage_at e he).2

theorem entries_known : ∀ q ∈ group :: timers, ∀ h ∈ q.hosts, ∀ k ∈
    (entryModel P depth q h).1.map (toR ordOf) ++
    ((entryModel P depth q h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem bytes : ∀ q ∈ group :: timers, ∀ h ∈ q.hosts, ∀ kn ∈ (entryModel P depth q h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem inbound_nodup : ∀ q ∈ group :: timers, ∀ h ∈ q.hosts,
    ((((entryModel P depth q h).2.map Prod.fst).map (toR ordOf)).map idFn).Nodup := by
  decide +kernel

def Aligned (q : Group) (entry : Nat → NvlsWitness.Waits) : Prop :=
  ∀ h ∈ q.hosts, let w := entryModel P depth q h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (entry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (entry h).2.1 ∧
    isum w.2 = (entry h).2.2

private theorem resolved (q : Group) (entry : Nat → NvlsWitness.Waits)
    (agree : ∀ h ∈ q.hosts, let w := entryModel P depth q h
      ((w.1.map (toR ordOf)).map idFn,
        ((w.2.map Prod.fst).map (toR ordOf)).map idFn, isum w.2) = entry h ∧
        (entry h).1.Pairwise (· < ·) ∧ (entry h).2.1.Pairwise (· < ·)) :
    Aligned q entry := by
  intro h hh
  obtain ⟨eq,hl,hi⟩ := agree h hh
  refine ⟨⟨hl, ?_⟩, ⟨hi, ?_⟩, ?_⟩
  · simp [← eq]
  · simp [← eq]
  · rw [← eq]

theorem waits : Aligned group enter := resolved _ _ (by decide +kernel)

def beginEntry (_ : Nat) : NvlsWitness.Waits := ([],[],0)
def outEntry := NvlsWitness.finish p hosts

theorem begin_waits : Aligned start beginEntry := resolved _ _ (by decide +kernel)
theorem out_waits : Aligned finish outEntry := resolved _ _ (by decide +kernel)

def TimerIds (q : Group) (base : Nat) : Prop :=
  ∀ r ∈ List.range q.hosts.length, let k : SKey := .Compute (ordOf q.name) (u32 r)
    known k ∧ idFn k = base + r

theorem begin_ids : TimerIds start 28 := by unfold TimerIds known; decide +kernel
theorem out_ids : TimerIds finish 32 := by unfold TimerIds known; decide +kernel

end NvlsGroups
