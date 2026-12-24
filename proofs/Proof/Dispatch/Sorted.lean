import Proof.Dispatch.Contracts
import Proof.Fel.Collect

/-! # The extracted export returns the pending events in key order

`into_sorted` runs the extracted `ScalarFutureEvents::into_sorted_with` on a modeled
queue: the loop over the occupied buckets, the reuse of the largest one, the moves of
the heap and the timers, and the search for a repeated key. The only premise about it
is the library sort, `Sorts`.

Strictness is not assumed. It follows from the unique keys of the modeled pending
list, so the search never finds a repeated key on such a queue. Buckets whose bit is
clear are empty by the cache invariant, so the loop loses no stored event. -/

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

/-- D1c's export contract, and no key twice. -/
theorem export_of_sort {q : Queue H M} {pending : List Event}
    (model : c.store.models c.marks q pending) {out : List Raw}
    (sort : Gathered c q out) :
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

private theorem take_out {α : Type} {f : Nat → List α} {j : Nat} : ∀ {l : List Nat}, l.Nodup → j ∈ l →
    (f j ++ l.flatMap fun i => if i = j then [] else f i).Perm (l.flatMap f)
  | [], _, mem => absurd mem List.not_mem_nil
  | k :: l, nd, mem => by
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons]
    by_cases kj : k = j
    · subst kj
      have same : (l.flatMap fun i => if i = k then [] else f i) = l.flatMap f :=
        List.flatMap_congr fun i m => ite_eq_right (by rintro rfl; exact out m)
      simp [same]
    · rw [ite_eq_right kj]
      have tail := take_out (f := f) nd ((List.mem_cons.mp mem).resolve_left fun e => kj e.symm)
      exact (List.perm_append_comm_assoc ..).trans (tail.append_left _)

private theorem todo (r : Radix H M) : Todo r.non_empty (occupied r) where
  bits i := by
    simp only [occupied, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
    exact BitVec.lt_of_getLsbD
  sorted := List.pairwise_lt_range.filter _

/-- The raw records that the export collects. -/
private def raws (c : Containers H M A) : Queue H M → List Raw
  | .Small s => c.store.hs s.heap ++ c.store.ts s.timers
  | .Radix r => c.store.hs r.current ++ (occupied r).flatMap (records r.buckets) ++ c.store.ts r.timers

private theorem raws_drained (q : Queue H M) : (raws c q).map (project c.marks) = drained c q := by
  cases q with
  | Small => simp [raws, drained]
  | Radix r =>
    have same : (fun i => (records r.buckets i).map (project c.marks)) = buffer c.marks r :=
      funext fun i => (records_buffer c.marks r i).symm
    simp [raws, drained, List.map_flatMap, same]

/-- **The extracted export returns `Ok`, with every pending event once and in key order.** -/
theorem into_sorted {T : Type} {sort : Live.Sorter T} {env : T}
    (order : Sorts sort env) {q : Queue H M} {pending : List Event}
    (model : c.store.models c.marks q pending) (room : pending.length ≤ Usize.max) :
    ∃ out, fel.ScalarFutureEvents.into_sorted_with c.store.heap c.store.map c.storage sort q env =
      ok (.Ok out) ∧ Gathered c q out.val := by
  obtain ⟨layout, view, valid⟩ := model
  have pairs : (drained c q).Perm pending := (drained_perm view).trans valid.perm
  have size : (raws c q).length ≤ Usize.max := by
    rw [← List.length_map (f := project c.marks), raws_drained, pairs.length_eq]
    exact room
  have distinct : (keys (raws c q)).Nodup := by
    rw [← project_keys c.marks, raws_drained]
    exact (pairs.map Event.key).nodup_iff.mpr (keys_nodup valid.valid)
  have finish : ∀ v : alloc.vec.Vec Raw, v.val.Perm (raws c q) →
      ∃ out, fel.sorted sort v env = ok (.Ok out) ∧ Gathered c q out.val := by
    intro v perm
    obtain ⟨out, run, same, le⟩ := sorted order v
      ((perm.map fun a : Raw => key a.key).nodup_iff.mpr distinct)
    refine ⟨out, run, ?_, le⟩
    rw [← raws_drained]
    exact (same.trans perm).map _
  cases q with
  | Small s =>
    simp only [raws, List.length_append] at size finish
    obtain ⟨v, heap, one⟩ := c.store.collect s.heap (by omega)
    obtain ⟨w, map, two⟩ := c.store.flush s.timers v (by rw [one.length_eq]; exact size)
    obtain ⟨out, run, done⟩ := finish w (two.trans (one.append_right _))
    exact ⟨out, by simp [fel.ScalarFutureEvents.into_sorted_with, fel.FutureEvents.into_sorted_with, fel.FutureEvents.into_events,
      heap, map, run], done⟩
  | Radix r =>
    simp only [raws, List.length_append] at size finish
    obtain ⟨n, len, heaped⟩ := c.store.size r.current (by omega)
    obtain ⟨k, count, timed⟩ := c.store.count r.timers (by omega)
    obtain ⟨sum, add, val⟩ := Protocols.success
      (Usize.add_spec (x := n) (y := k) (by omega))
    obtain ⟨total, b, big, scan, all, largest, le⟩ := count_buckets c.scan r.buckets (occupied r)
      (occupied r) r.non_empty sum 64#usize 0#usize (todo r) (fun _ h => h)
      (by simp only [remaining]; omega) (.inl ⟨rfl, rfl⟩) (Nat.zero_le _)
    simp only [remaining] at all
    by_cases none : total = 0#usize
    · have zero : total.val = 0 := by rw [none]; rfl
      obtain ⟨out, run, done⟩ := finish (alloc.vec.Vec.new Raw) (by
        have : (c.store.hs r.current ++ (occupied r).flatMap (records r.buckets) ++
            c.store.ts r.timers) = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_append]; omega
        rw [this]
        exact .refl _)
      refine ⟨alloc.vec.Vec.new Raw, ?_, ?_⟩
      · simp [fel.ScalarFutureEvents.into_sorted_with, fel.RadixFutureEvents.into_sorted_with,
          len, count, add, scan, none]
      · have blank : (raws c (.Radix r)) = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [raws, List.length_append]; omega
        exact ⟨by rw [← raws_drained, blank]; exact .refl _, List.Pairwise.nil⟩
    · obtain ⟨v, heap, one⟩ := c.store.collect r.current (by omega)
      -- the first vector and the buckets that stay behind
      obtain ⟨a, first, start, rest⟩ : ∃ (a : Array (alloc.vec.Vec Raw) 64#usize) (first : alloc.vec.Vec Raw),
          (if b < 64#usize then do
              let (v, back) ← Array.index_mut_usize r.buckets b
              let (largest, v1) ← fel.detach v
              let i ← total - big
              let largest1 ← c.storage.reserve_exact largest i
              ok (back v1, largest1)
            else ok (r.buckets, alloc.vec.Vec.with_capacity Raw total)) = ok (a, first) ∧
          (first.val ++ (occupied r).flatMap (records a)).Perm
            ((occupied r).flatMap (records r.buckets)) := by
        rcases largest with ⟨off, _⟩ | ⟨range, mem, long⟩
        · have no : ¬ b < 64#usize := by rw [UScalar.lt_equiv]; change ¬ b.val < 64; omega
          exact ⟨r.buckets, _, ite_eq_right no, by simp [alloc.vec.Vec.with_capacity]⟩
        · have yes : b < 64#usize := (UScalar.lt_equiv ..).mpr range
          have bound : b.val < r.buckets.val.length := by simpa using range
          obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
            (Array.index_mut_usize_spec r.buckets b (by simpa using range))
          obtain ⟨more, sub, left⟩ := Protocols.success
            (Usize.sub_spec (x := total) (y := big) le)
          have here := records_at r.buckets bound
          have grown := c.buffers.reserve (r.buckets.val[b.val]) more
            (by rw [← here, ← long]; have := total.hBounds; scalar_tac)
          refine ⟨r.buckets.set b (alloc.vec.Vec.new Raw), r.buckets.val[b.val], ?_, ?_⟩
          · simp [yes, get, detach, sub, grown]
          · have same : records (r.buckets.set b (alloc.vec.Vec.new Raw)) =
                fun i => if i = b.val then [] else records r.buckets i := by
              funext i
              rw [records_set _ _ range]; rfl
            rw [same, ← here]
            exact take_out (List.nodup_range.filter _) mem
      have sizes := rest.length_eq
      rw [List.length_append] at sizes
      obtain ⟨w, join, joined⟩ := append_ok first v (by rw [one.length_eq]; omega)
      obtain ⟨u, move, moved⟩ := append_buckets c.scan (occupied r) a w r.non_empty (todo r) (by
        simp only [remaining, joined, List.length_append, one.length_eq]; omega)
      obtain ⟨z, map, two⟩ := c.store.flush r.timers u (by
        rw [moved, joined]
        simp only [List.length_append, one.length_eq]; omega)
      obtain ⟨out, run, done⟩ := finish z (by
        refine two.trans (List.Perm.append_right _ ?_)
        rw [moved, joined, List.append_assoc]
        refine (List.perm_append_comm_assoc ..).trans ?_
        exact one.append rest)
      refine ⟨out, ?_, done⟩
      simp only [fel.ScalarFutureEvents.into_sorted_with, fel.RadixFutureEvents.into_sorted_with,
        len, count, add, scan, none, bind_ok, uncurry, ↓reduceIte]
      erw [start]
      simp [heap, join, move, map, run]

variable {X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)}

/-- The completed execution with the extracted export of its final queue. -/
theorem Execution.sorted
    (execution : Execution c d image body v q before x y last final log frames after)
    (init : InitialMachine image before) {T : Type}
    {sort : Live.Sorter T} {env : T} (order : Sorts sort env) :
    ∃ out, fel.ScalarFutureEvents.into_sorted_with c.store.heap c.store.map c.storage sort last env =
        ok (.Ok out) ∧
      Completed image (graph body) d.cut before after
        (log.map (Visit.view c)) (out.val.map (project c.marks)) := by
  obtain ⟨out, run, sort⟩ := into_sorted order execution.pending.model execution.pending.size
  exact ⟨out, run, execution.completed init (export_of_sort execution.pending.model sort).1⟩

/-- `production` followed by the extracted export: from an admitted image,
    the extracted loader and a successful driver return, the export returns
    `Ok`, and the observed callback batches with the exported suffix are a
    canonical completed run. The remaining premises are those of `production`
    and the library sort. -/
theorem production_sorted (binding : Binding c d image body v)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (cursor : v.cursor x = image.initialNextOriginSeq)
    (valid : v.valid x (prepared image fallback)) (startup : Startup c image q)
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) {T : Type}
    {sort : Live.Sorter T} {env : T} (order : Sorts sort env) :
    ∃ (log : List (Visit H M X)) (after : MachineState S) (out : alloc.vec.Vec Raw),
      fel.ScalarFutureEvents.into_sorted_with c.store.heap c.store.map c.storage sort last env =
        ok (.Ok out) ∧
      Completed image (graph body) d.cut (prepared image fallback) after
        (log.map (Visit.view c)) (out.val.map (project c.marks)) := by
  obtain ⟨log, _, after, init, execution⟩ :=
    production binding static roles fallback arena cursor valid startup memory ran
  obtain ⟨out, run, done⟩ := execution.sorted init order
  exact ⟨log, after, out, run, done⟩

end DispatchProof
