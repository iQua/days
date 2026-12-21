import Proof.Recursive.Groups
import Proof.Recursive.Rooted
import Proof.Trees.Ids

/-!
The fixture's identity space. The three contiguous exchange blocks are
followed by the three compute blocks. Identity resolution sorts the two
mixed local waits by flow ID, regardless of their order in the TOML.
-/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec RecursiveCompiler CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64)
open RecursiveWitness (globalProfile shardProfile gatherProfile globalEntry shardEntry gatherEntry flowId)

def globalStamp := stampOf globalKey (w64 0) (w64 0) (w64 0)
def shardStamp := stampOf shardKey (w64 1) (w64 0) (w64 1)
def gatherStamp := stampOf gatherKey (w64 2) (w64 0) (w64 2)

private def timers (q : Group) : List SKey :=
  (List.range q.hosts.length).map fun r => .Compute (ordOf q.name) (u32 r)

private def globalKeys := (edges globalProfile).map (stageKey globalStamp)
private def shardKeys := (edges shardProfile).map (stageKey shardStamp)
private def gatherKeys := (edges gatherProfile).map (stageKey gatherStamp)
private def timerKeys := timers beginGroup ++ timers middleGroup ++ timers outGroup

def canonical := globalKeys ++ shardKeys ++ gatherKeys ++ timerKeys

def known (k : SKey) : Prop := k ∈ canonical

def idOf (k : SKey) : U64 := w64 (canonical.idxOf k)

def idFn (k : SKey) := (idOf k).val

theorem key_count : canonical.length = 120 := by
  simp only [canonical, globalKeys, shardKeys, gatherKeys, timerKeys, timers,
    List.length_append, List.length_map, List.length_range, edges_length]
  rfl

theorem keys_nodup : canonical.Nodup := by decide +kernel

theorem id_index {k : SKey} (h : known k) : (idOf k).val = canonical.idxOf k := by
  have hi := List.idxOf_lt_length_iff.mpr (show k ∈ canonical from h)
  rw [key_count] at hi
  simp only [idOf, w64, UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (by omega : canonical.idxOf k < 2^64)]

theorem id_lt {k : SKey} (h : known k) : (idOf k).val < 120 := by
  rw [id_index h, ← key_count]; exact List.idxOf_lt_length_iff.mpr h

theorem id_inj {a b : SKey} (ha : known a) (hb : known b)
    (eq : (idOf a).val = (idOf b).val) : a = b := by
  rw [id_index ha, id_index hb] at eq
  have ea := List.getElem?_idxOf (show a ∈ canonical from ha)
  rw [eq, List.getElem?_idxOf hb] at ea
  exact (Option.some.inj ea).symm

theorem id_at (i : Nat) (hi : i < canonical.length) : (idOf canonical[i]).val = i := by
  rw [id_index (List.getElem_mem _)]
  exact keys_nodup.idxOf_getElem i hi

theorem ids_order : canonical.map idFn = List.range 120 := by
  apply List.ext_getElem
  · simp [key_count]
  · intro i hi h
    rw [List.getElem_map, List.getElem_range, idFn, id_at]

/-- Share the checked ascending-sort and bounded append implementation. -/
def ids : scenario.compile.identities.Ids Unit :=
  { TreeGroups.ids with id := fun _ k => if k ∈ canonical then ok (idOf k) else fail .panic }

theorem ids_ok : IdsOk ids () known idFn := by
  refine ⟨?_, TreeGroups.ids_ok.ascending, TreeGroups.ids_ok.append⟩
  intro k hk
  exact ⟨idOf k, by simp [ids, show k ∈ canonical from hk], rfl⟩

private theorem at_key {p : Profile} {base : Nat} {stamp : Stamp}
    (before after : List SKey) (atBase : before.length = base)
    (eq : canonical = before ++ (edges p).map (stageKey stamp) ++ after)
    (e : Edge) (he : e ∈ edges p) :
    known (stageKey stamp e) ∧ idFn (stageKey stamp e) = flowId p base e := by
  have hit : canonical[flowId p base e]? = some (stageKey stamp e) := by
    have lt := List.idxOf_lt_length_of_mem he
    rw [eq, List.append_assoc, flowId, List.getElem?_append_right (by omega),
      atBase, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using lt),
      List.getElem?_map, List.getElem?_idxOf he]
    rfl
  obtain ⟨hi, found⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← found]
  exact ⟨List.getElem_mem _, id_at _ hi⟩

private theorem global_at (e : Edge) (he : e ∈ edges globalProfile) :
    known (stageKey globalStamp e) ∧ idFn (stageKey globalStamp e) = flowId globalProfile 0 e :=
  at_key [] (shardKeys ++ gatherKeys ++ timerKeys) rfl
    (by simp only [canonical, globalKeys, List.nil_append, List.append_assoc]) e he

private theorem shard_at (e : Edge) (he : e ∈ edges shardProfile) :
    known (stageKey shardStamp e) ∧ idFn (stageKey shardStamp e) = flowId shardProfile 48 e :=
  at_key globalKeys (gatherKeys ++ timerKeys)
    (by rw [globalKeys,List.length_map,edges_length]; rfl)
    (by simp only [canonical, shardKeys, List.append_assoc]) e he

private theorem gather_at (e : Edge) (he : e ∈ edges gatherProfile) :
    known (stageKey gatherStamp e) ∧ idFn (stageKey gatherStamp e) = flowId gatherProfile 72 e :=
  at_key (globalKeys ++ shardKeys) timerKeys
    (by simp only [globalKeys,shardKeys,List.length_map,List.length_append,edges_length]; rfl)
    rfl e he

/-- The local waits are listed timer first in this fixture, so the
compiler sorts a list of one or two distinct IDs. Every inbound list is
already in order. Validate this finite case and expose the shared contract. -/
private theorem resolved (q : Group) (entry : Nat → RecursiveWitness.Waits)
    (agree : ∀ h ∈ q.hosts, let w := entryModel P depth q h
      (((w.1.map (toR ordOf)).map idFn).reverse,
        ((w.2.map Prod.fst).map (toR ordOf)).map idFn, isum w.2) = entry h ∧
        (entry h).1.Pairwise (· < ·) ∧ (entry h).2.1.Pairwise (· < ·)) :
    ∀ h ∈ q.hosts, let w := entryModel P depth q h
      FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (entry h).1 ∧
      FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (entry h).2.1 ∧
      isum w.2 = (entry h).2.2 := by
  intro h hh
  obtain ⟨eq,hl,hi⟩ := agree h hh
  refine ⟨⟨hl, ?_⟩, ⟨hi, ?_⟩, ?_⟩
  · simp [← eq]
  · simp [← eq]
  · rw [← eq]

theorem global_known (e : Edge) (he : e ∈ edges globalProfile) : known (stageKey globalStamp e) :=
  (global_at e he).1

theorem global_ids (e : Edge) (he : e ∈ edges globalProfile) :
    idFn (stageKey globalStamp e) = flowId globalProfile 0 e := (global_at e he).2

theorem global_entries_known : ∀ h ∈ globalGroup.hosts, ∀ k ∈
    (entryModel P depth globalGroup h).1.map (toR ordOf) ++
      ((entryModel P depth globalGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem global_waits : ∀ h ∈ globalGroup.hosts, let w := entryModel P depth globalGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (globalEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (globalEntry h).2.1 ∧
    isum w.2 = (globalEntry h).2.2 :=
  resolved globalGroup globalEntry (by decide +kernel)

theorem shard_known (e : Edge) (he : e ∈ edges shardProfile) : known (stageKey shardStamp e) :=
  (shard_at e he).1

theorem shard_ids (e : Edge) (he : e ∈ edges shardProfile) :
    idFn (stageKey shardStamp e) = flowId shardProfile 48 e := (shard_at e he).2

theorem shard_entries_known : ∀ h ∈ shardGroup.hosts, ∀ k ∈
    (entryModel P depth shardGroup h).1.map (toR ordOf) ++
      ((entryModel P depth shardGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem shard_waits : ∀ h ∈ shardGroup.hosts, let w := entryModel P depth shardGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (shardEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (shardEntry h).2.1 ∧
    isum w.2 = (shardEntry h).2.2 :=
  resolved shardGroup shardEntry (by decide +kernel)

theorem gather_known (e : Edge) (he : e ∈ edges gatherProfile) : known (stageKey gatherStamp e) :=
  (gather_at e he).1

theorem gather_ids (e : Edge) (he : e ∈ edges gatherProfile) :
    idFn (stageKey gatherStamp e) = flowId gatherProfile 72 e := (gather_at e he).2

theorem gather_entries_known : ∀ h ∈ gatherGroup.hosts, ∀ k ∈
    (entryModel P depth gatherGroup h).1.map (toR ordOf) ++
      ((entryModel P depth gatherGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem gather_waits : ∀ h ∈ gatherGroup.hosts, let w := entryModel P depth gatherGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (gatherEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (gatherEntry h).2.1 ∧
    isum w.2 = (gatherEntry h).2.2 :=
  resolved gatherGroup gatherEntry (by decide +kernel)

private theorem timer_at {q : Group} {base : Nat} (before after : List SKey)
    (atBase : before.length = base) (eq : canonical = before ++ timers q ++ after)
    (r : Nat) (hr : r < q.hosts.length) :
    known (.Compute (ordOf q.name) (u32 r)) ∧
    idFn (.Compute (ordOf q.name) (u32 r)) = base + r := by
  have hit : canonical[base + r]? = some (.Compute (ordOf q.name) (u32 r)) := by
    rw [eq, List.append_assoc, List.getElem?_append_right (by omega), atBase,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [timers] using hr),
      timers, List.getElem?_map, List.getElem?_range hr]
    rfl
  obtain ⟨hi, found⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← found]
  exact ⟨List.getElem_mem _, id_at _ hi⟩

private def transfers := globalKeys ++ shardKeys ++ gatherKeys

private theorem size : transfers.length = 96 := by
  simp only [transfers, globalKeys, shardKeys, gatherKeys, List.length_append, List.length_map,
    edges_length]
  rfl

private theorem begin_at (r : Nat) (hr : r < beginGroup.hosts.length) :
    known (.Compute (ordOf beginGroup.name) (u32 r)) ∧
    idFn (.Compute (ordOf beginGroup.name) (u32 r)) = 96 + r :=
  timer_at (q := beginGroup) transfers (timers middleGroup ++ timers outGroup) size
    (by simp only [canonical, timerKeys, transfers, List.append_assoc]) r hr

private theorem middle_at (r : Nat) (hr : r < middleGroup.hosts.length) :
    known (.Compute (ordOf middleGroup.name) (u32 r)) ∧
    idFn (.Compute (ordOf middleGroup.name) (u32 r)) = 104 + r :=
  timer_at (q := middleGroup) (transfers ++ timers beginGroup) (timers outGroup)
    (by rw [List.length_append, size, timers, List.length_map, List.length_range]; rfl)
    (by simp only [canonical, timerKeys, transfers, List.append_assoc]) r hr

private theorem out_at (r : Nat) (hr : r < outGroup.hosts.length) :
    known (.Compute (ordOf outGroup.name) (u32 r)) ∧
    idFn (.Compute (ordOf outGroup.name) (u32 r)) = 112 + r :=
  timer_at (q := outGroup) (transfers ++ timers beginGroup ++ timers middleGroup) []
    (by simp only [List.length_append, size, timers, List.length_map, List.length_range]; rfl)
    (by simp only [canonical, timerKeys, transfers, List.append_assoc, List.append_nil]) r hr

def beginEntry (_ : Nat) : RecursiveWitness.Waits := ([],[],0)
def middleEntry := RecursiveWitness.finish globalProfile 0 RecursiveWitness.xs
def outEntry := RecursiveWitness.finish shardProfile 48 RecursiveWitness.ys

theorem begin_known (r : Nat) (hr : r < beginGroup.hosts.length) :
    known (.Compute (ordOf beginGroup.name) (u32 r)) := (begin_at r hr).1

theorem begin_ids (r : Nat) (hr : r < beginGroup.hosts.length) :
    idFn (.Compute (ordOf beginGroup.name) (u32 r)) = 96 + r := (begin_at r hr).2

theorem begin_entries_known : ∀ h ∈ beginGroup.hosts, ∀ k ∈
    (entryModel P depth beginGroup h).1.map (toR ordOf) ++
      ((entryModel P depth beginGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem begin_waits : ∀ h ∈ beginGroup.hosts, let w := entryModel P depth beginGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (beginEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (beginEntry h).2.1 ∧
    isum w.2 = (beginEntry h).2.2 :=
  resolved beginGroup beginEntry (by decide +kernel)

theorem middle_known (r : Nat) (hr : r < middleGroup.hosts.length) :
    known (.Compute (ordOf middleGroup.name) (u32 r)) := (middle_at r hr).1

theorem middle_ids (r : Nat) (hr : r < middleGroup.hosts.length) :
    idFn (.Compute (ordOf middleGroup.name) (u32 r)) = 104 + r := (middle_at r hr).2

theorem middle_entries_known : ∀ h ∈ middleGroup.hosts, ∀ k ∈
    (entryModel P depth middleGroup h).1.map (toR ordOf) ++
      ((entryModel P depth middleGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem middle_waits : ∀ h ∈ middleGroup.hosts, let w := entryModel P depth middleGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (middleEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (middleEntry h).2.1 ∧
    isum w.2 = (middleEntry h).2.2 :=
  resolved middleGroup middleEntry (by decide +kernel)

theorem out_known (r : Nat) (hr : r < outGroup.hosts.length) :
    known (.Compute (ordOf outGroup.name) (u32 r)) := (out_at r hr).1

theorem out_ids (r : Nat) (hr : r < outGroup.hosts.length) :
    idFn (.Compute (ordOf outGroup.name) (u32 r)) = 112 + r := (out_at r hr).2

theorem out_entries_known : ∀ h ∈ outGroup.hosts, ∀ k ∈
    (entryModel P depth outGroup h).1.map (toR ordOf) ++
      ((entryModel P depth outGroup h).2.map Prod.fst).map (toR ordOf), known k := by
  unfold known
  decide +kernel

theorem out_waits : ∀ h ∈ outGroup.hosts, let w := entryModel P depth outGroup h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (outEntry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (outEntry h).2.1 ∧
    isum w.2 = (outEntry h).2.2 :=
  resolved outGroup outEntry (by decide +kernel)

/-- Byte requirement read back from the observed carrier, indexed by absolute flow ID. -/
def total (n : Nat) : Nat :=
  ((RecursiveWitness.captured.rows[n]?).map fun row => row.carrier.getD 1 0).getD 0

theorem global_bytes : ∀ h ∈ globalGroup.hosts, ∀ kn ∈ (entryModel P depth globalGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem shard_bytes : ∀ h ∈ shardGroup.hosts, ∀ kn ∈ (entryModel P depth shardGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem gather_bytes : ∀ h ∈ gatherGroup.hosts, ∀ kn ∈ (entryModel P depth gatherGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem begin_bytes : ∀ h ∈ beginGroup.hosts, ∀ kn ∈ (entryModel P depth beginGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem middle_bytes : ∀ h ∈ middleGroup.hosts, ∀ kn ∈ (entryModel P depth middleGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

theorem out_bytes : ∀ h ∈ outGroup.hosts, ∀ kn ∈ (entryModel P depth outGroup h).2,
    total (idFn (toR ordOf kn.1)) = kn.2 := by decide +kernel

end RecursiveGroups
