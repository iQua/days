import Proof.Dispatch.Contracts

/-! # The sorted export from the library sort and the occupancy word

D1c states the final export as `Export`: the drained list is strictly
key ordered and holds exactly the physically stored events. This module
derives `Export` from two weaker library facts about `into_sorted_vec`
(`executor/src/fel.rs`, both variants):

* the collected vector is a permutation of the drained containers, where
  the radix drain visits only the bins whose occupancy bit is set
  (`mask.trailing_zeros()` then `mask &= mask - 1`), and
* `sort_unstable_by_key(|event| event.key)` leaves keys nondecreasing.

Strictness is not assumed. It follows from the unique keys of the modeled
pending list, so the adjacent duplicate check never fires on a modeled
queue. Bins whose bit is clear are empty by the cache invariant, so the
mask loop loses no stored event. -/

namespace DispatchProof

open Aeneas.Std Aeneas.Std.Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A : Type} {c : Containers H M A}

private theorem le_ne_lt {a b : EventKey} (le : a ≤ b) (ne : a ≠ b) : a < b := by
  rcases EventKey.lt_trichotomy a b with lt | eq | gt
  · exact lt
  · exact absurd eq ne
  · exact absurd (EventKey.le_antisymm le (EventKey.lt_implies_le gt)) ne

/-- A nondecreasing list with pairwise distinct keys is canonical. -/
theorem canonical_of_sorted {xs : List Event} (le : xs.Pairwise fun a b => a.key ≤ b.key)
    (distinct : (xs.map Event.key).Nodup) : CanonicalPending xs := by
  have ne : xs.Pairwise fun a b => a.key ≠ b.key := List.pairwise_map.mp distinct
  exact (le.and ne).imp fun ⟨l, n⟩ => le_ne_lt l n

private theorem flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ i ∈ l, (f i).Perm (g i)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | i :: l, h => by
    simp only [List.flatMap_cons]
    exact (h i List.mem_cons_self).append (flatMap_congr fun j m => h j (List.mem_cons_of_mem _ m))

private theorem flatMap_filter {α β : Type} {p : α → Bool} {g : α → List β} :
    ∀ {l : List α}, (∀ i ∈ l, p i = false → g i = []) →
      ((l.filter p).flatMap g).Perm (l.flatMap g)
  | [], _ => .nil
  | i :: l, h => by
    have rest := flatMap_filter (p := p) (g := g) fun j m => h j (List.mem_cons_of_mem _ m)
    cases e : p i
    · simp only [List.filter_cons, e, List.flatMap_cons, h i List.mem_cons_self e, List.nil_append]
      exact rest
    · simp only [List.filter_cons, e, ite_true, List.flatMap_cons]
      exact rest.append_left _

private theorem flatMap_insert {α β : Type} [DecidableEq α] {f : α → List β} {a : β} {j : α} :
    ∀ {l : List α}, l.Nodup → j ∈ l →
      (l.flatMap fun i => if i = j then a :: f i else f i).Perm (a :: l.flatMap f)
  | [], _, mem => absurd mem List.not_mem_nil
  | k :: l, nd, mem => by
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons]
    by_cases kj : k = j
    · subst kj
      have same : (l.flatMap fun i => if i = k then a :: f i else f i) = l.flatMap f := by
        apply List.flatMap_congr
        intro i m
        have ne : i ≠ k := fun e => out (e ▸ m)
        simp only [ne, ite_false]
      simp only [ite_true, same]
      exact .refl _
    · simp only [kj, ite_false]
      have tail := flatMap_insert (f := f) (a := a) nd ((List.mem_cons.mp mem).resolve_left
        (fun e => kj e.symm))
      exact (tail.append_left _).trans List.perm_middle

/-- Concatenating the bins over a duplicate-free list of all indices
    recovers every occurrence. -/
private theorem bins_perm {L : List Nat} (nd : L.Nodup) :
    ∀ {xs : Entries}, (∀ x ∈ xs, x.1 ∈ L) → (L.flatMap (bin xs)).Perm (xs.map Prod.snd)
  | [], _ => by
    simp only [List.map_nil]
    apply List.Perm.of_eq
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e mem
    obtain ⟨i, _, hit⟩ := List.mem_flatMap.mp mem
    simp [bin] at hit
  | (j, a) :: xs, inside => by
    have rest := bins_perm nd (xs := xs) fun x m => inside x (List.mem_cons_of_mem _ m)
    have unfolded : L.flatMap (bin ((j, a) :: xs)) =
        L.flatMap fun i => if i = j then a :: bin xs i else bin xs i := by
      apply List.flatMap_congr
      intro i _
      by_cases e : i = j
      · subst e; simp [bin]
      · simp [bin, Ne.symm e, e]
    rw [unfolded, List.map_cons]
    exact (flatMap_insert nd (inside _ List.mem_cons_self)).trans (rest.cons a)

/-- The drained containers are the physical layout, up to order. -/
theorem drained_perm {q : Queue H M} {layout : Layout}
    (view : c.store.view c.marks q layout) :
    (drained c q).Perm layout.contents := by
  cases q with
  | Small s =>
    change layout = c.store.small c.marks s at view
    subst view
    simp [drained, Layout.contents, Store.small]
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    simp only [drained, Layout.contents, Store.radix, List.append_assoc]
    apply List.Perm.append_left
    refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
    have vacant : ∀ i ∈ List.range 64, r.non_empty.bv.getLsbD i = false →
        buffer c.marks r i = [] := by
      intro i _ clear
      have none : bin xs i = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e mem
        have hit : i ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(i, e), (mem_bin ..).mp mem, rfl⟩
        have set := (placed.cached.present i).mpr hit
        simp only [cache] at set
        rw [clear] at set
        exact Bool.false_ne_true set
      exact ((placed.buffer_perm i).trans (by rw [none])).eq_nil
    refine (flatMap_filter vacant).trans ((flatMap_congr fun i _ => placed.buffer_perm i).trans ?_)
    exact bins_perm List.nodup_range fun x m => List.mem_range.mpr (placed.bound m)

/-- Discharge D1c's export contract from the library contract. The
    second conclusion implies that the adjacent duplicate test
    (`windows(2).find`) finds nothing, so the export returns `Ok` on
    every modeled queue. -/
theorem export_of_sort {q : Queue H M} {pending : List Event}
    (model : c.store.models c.marks q pending) {out : List Raw}
    (sort : SortContract c q out) :
    Export c q out ∧ out.Pairwise fun a b => key a.key ≠ key b.key := by
  have mem := contains model
  obtain ⟨layout, view, valid⟩ := model
  have pairs : (out.map (project c.marks)).Perm pending :=
    sort.perm.trans ((drained_perm view).trans valid.perm)
  have distinct : ((out.map (project c.marks)).map Event.key).Nodup := by
    have keys : (pending.map Event.key).Nodup := by
      apply List.pairwise_map.mpr
      have strict : pending.Pairwise fun a b => a.key < b.key := valid.valid
      exact strict.imp fun {a b} (lt : a.key < b.key) (eq : a.key = b.key) =>
        EventKey.lt_irrefl b.key (by rw [eq] at lt; exact lt)
    exact (pairs.map Event.key).nodup_iff.mpr keys
  have le : (out.map (project c.marks)).Pairwise fun a b => a.key ≤ b.key :=
    List.pairwise_map.mpr (by simpa only [project_key] using sort.sorted)
  have canonical := canonical_of_sorted le distinct
  refine ⟨⟨canonical, fun e => pairs.mem_iff.trans (mem e).symm⟩, ?_⟩
  have strict := List.pairwise_map.mp canonical
  exact strict.imp fun {a b} (lt : (project c.marks a).key < (project c.marks b).key)
      (eq : key a.key = key b.key) => by
    simp only [project_key] at lt
    rw [eq] at lt
    exact EventKey.lt_irrefl _ lt

/-- The contract is satisfiable on every modeled queue: the canonical
    pending list itself meets it. -/
theorem sort_of_model {q : Queue H M} {pending : List Event}
    (model : c.store.models c.marks q pending) {out : List Raw}
    (same : out.map (project c.marks) = pending) : SortContract c q out := by
  obtain ⟨layout, view, valid⟩ := model
  refine ⟨same ▸ ((drained_perm view).trans valid.perm).symm, ?_⟩
  have strict : pending.Pairwise fun a b => a.key < b.key := valid.valid
  rw [← same] at strict
  exact (List.pairwise_map.mp strict).imp fun lt => EventKey.lt_implies_le lt

variable {X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)}

/-- The completed execution with the final export discharged by the
    library sort contract on the actual final queue. -/
theorem Execution.sorted
    (execution : Execution c d image body v q before x y last final log frames after)
    (init : InitialMachine image before) {out : List Raw} (sort : SortContract c last out) :
    Completed image (graph body) d.cut before after
      (log.map (Visit.view c)) (out.map (project c.marks)) :=
  execution.completed init (export_of_sort execution.pending.model sort).1

/-- `production` followed by the sorted export: from an admitted image,
    the extracted loader and a successful driver return, the observed
    callback batches and the exported suffix are a canonical completed
    run. The remaining premises are exactly those of `production` and the
    library sort contract. -/
theorem production_sorted (binding : Binding c d image body v)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (cursor : v.cursor x = image.initialNextOriginSeq)
    (valid : v.valid x (prepared image fallback)) (startup : Startup c image q)
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final))
    {out : List Raw} (sort : SortContract c last out) :
    ∃ (log : List (Visit H M X)) (after : MachineState S),
      Completed image (graph body) d.cut (prepared image fallback) after
      (log.map (Visit.view c)) (out.map (project c.marks)) := by
  obtain ⟨log, _, after, init, execution⟩ :=
    production binding static roles fallback arena cursor valid startup memory ran
  exact ⟨log, after, execution.sorted init sort⟩

end DispatchProof
