import Proof.Fel.Promote

/-! # Loading the image in order, with the first repeated key as the error

`ScalarFutureEvents::load` is extracted as a whole: the choice of the queue by the
number of events, the set of keys and the insertions. The set is the library model
of `BTreeSet` with the extracted order on keys. -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

abbrev Reply (α : Type) := core.result.Result α scalar.ExecutionError
abbrev KeySet := RustTime.alloc.collections.btree.set.BTreeSet event.EventKey alloc.alloc.Global

def seenKeys (s : KeySet) : List EventKey := s.entries.map key

private theorem order (k t : event.EventKey) :
    ∃ o, event.EventKey.Insts.CoreCmpOrd.cmp k t = ok o ∧ (o = .eq ↔ key t = key k) := by
  refine ⟨_, cmp_refines k t, ?_⟩
  split
  next lt => simpa using fun eq => EventKey.lt_irrefl _ (eq ▸ lt)
  next => split
          next eq => simp [eq]
          next ne => simpa using Ne.symm ne

private theorem found (k : event.EventKey) (es : List (event.EventKey × Unit)) :
    (key k ∈ es.map (key ·.1) ∧
      ∃ x, Entries.split ok event.EventKey.Insts.CoreCmpOrd.cmp k es = ok (some x)) ∨
    (key k ∉ es.map (key ·.1) ∧
      Entries.split ok event.EventKey.Insts.CoreCmpOrd.cmp k es = ok none) := by
  induction es with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons e es ih =>
    obtain ⟨o, cmp, eq⟩ := order k e.1
    by_cases same : key e.1 = key k
    · cases eq.mpr same
      exact .inl ⟨by simp [same], ([], e.1, e.2, es), by simp [Entries.split, cmp]⟩
    · have ne : o ≠ .eq := mt eq.mp same
      rcases ih with ⟨mem, ⟨a, u, w, b⟩, run⟩ | ⟨no, run⟩
      · refine .inl ⟨List.mem_cons_of_mem _ mem, (e :: a, u, w, b), ?_⟩
        cases o <;> simp_all [Entries.split]
      · refine .inr ⟨by simpa [Ne.symm same] using no, ?_⟩
        cases o <;> simp_all [Entries.split]

private theorem put (k : event.EventKey) (es : List (event.EventKey × Unit)) :
    ∃ out, Entries.place event.EventKey.Insts.CoreCmpOrd.cmp k () es = ok out ∧
      out.Perm ((k, ()) :: es) := by
  induction es with
  | nil => exact ⟨_, rfl, .refl _⟩
  | cons e es ih =>
    obtain ⟨o, cmp, _⟩ := order k e.1
    obtain ⟨out, run, perm⟩ := ih
    cases o with
    | lt => exact ⟨_, by simp [Entries.place, cmp], .refl _⟩
    | eq | gt =>
      exact ⟨e :: out, by simp [Entries.place, cmp, run], (perm.cons e).trans (.swap ..)⟩

/-- The set answers whether the key is new, and then holds it. -/
theorem key_insert (s : KeySet) (k : event.EventKey) :
    ∃ s', RustTime.alloc.collections.btree.set.BTreeSet.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.EventKey.Insts.CoreCmpOrd s k =
        ok (decide (key k ∉ seenKeys s), s') ∧
      (key k ∉ seenKeys s → (seenKeys s').Perm (key k :: seenKeys s)) := by
  have names : (RustTime.alloc.collections.btree.set.BTreeSet.units s).map (key ·.1) = seenKeys s := by
    simp [RustTime.alloc.collections.btree.set.BTreeSet.units, seenKeys, Function.comp_def]
  unfold RustTime.alloc.collections.btree.set.BTreeSet.insert Entries.insert
  rcases found k (RustTime.alloc.collections.btree.set.BTreeSet.units s) with
    ⟨mem, ⟨a, u, w, b⟩, run⟩ | ⟨no, run⟩
  · rw [names] at mem
    exact ⟨_, by simp [run, mem]; rfl, fun no => absurd mem no⟩
  · obtain ⟨out, place, perm⟩ := put k (RustTime.alloc.collections.btree.set.BTreeSet.units s)
    rw [names] at no
    refine ⟨⟨out.map Prod.fst⟩, by simp [run, place, no], fun _ => ?_⟩
    have := perm.map (key ·.1)
    rw [List.map_cons, names] at this
    simpa [seenKeys, List.map_map, Function.comp_def] using this

variable {H M A : Type} (c : Store H M) (m : Mark)

/-- **The first queue is empty.** Few events get one flat heap, many the radix queue. -/
theorem sized (alloc : Allocate A H M) (env : A) (vacant : Allocates c m alloc env) (n : Usize) :
    ∃ q, fel.ScalarFutureEvents.sized c.heap c.map alloc n env = ok q ∧
      c.view m q (empty n.val) := by
  by_cases many : n > fel.RADIX_PROMOTION_THRESHOLD
  · obtain ⟨_, r, call, blank⟩ := vacant
    have big : 512 < n.val := by simpa [UScalar.lt_equiv, fel.RADIX_PROMOTION_THRESHOLD] using many
    refine ⟨.Radix r, by simp [fel.ScalarFutureEvents.sized, many, call], [], blank.bins, ?_⟩
    simp [empty, big, Store.radix, blank.floor, blank.heap, blank.timers]
  · obtain ⟨h, heap, none⟩ := c.room n
    obtain ⟨t, map, free⟩ := c.fresh
    have few : ¬ 512 < n.val := by simpa [UScalar.lt_equiv, fel.RADIX_PROMOTION_THRESHOLD] using many
    refine ⟨.Small {heap := h, timers := t}, ?_, ?_⟩
    · simp [fel.ScalarFutureEvents.sized, many, fel.FutureEvents.with_capacity, heap, map]
    · change empty n.val = _
      simp [empty, few, Store.small, none, free]

/-- The answer of the loader against the specification. -/
def Loaded (reply : Reply (Queue H M)) (expected : Except EventKey (List Event)) : Prop :=
  match expected with
  | .ok p => ∃ s, reply = .Ok s ∧ ∃ q, c.view m s q ∧ Rep q p ∧ q.base = 0
  | .error j => ∃ k, reply = .Err (.DuplicateEventKey k) ∧ key k = j

theorem load_loop (alloc : Allocate A H M) (env : A) (vacant : Allocates c m alloc env)
    (events : Slice Raw) (todo : List Raw) (set : KeySet) (s : Queue H M) (read : Usize)
    (rest : events.val.drop read.val = todo) (le : read.val ≤ events.val.length)
    (q : Layout) (p : List Event) (view : c.view m s q) (rep : Rep q p) (zero : q.base = 0)
    (seen : (seenKeys set).Perm (p.map Event.key)) (size : todo.length + p.length ≤ Usize.max) :
    ∃ result, fel.ScalarFutureEvents.load_loop c.heap c.map alloc events env set s read = ok result ∧
      Loaded c m result ((todo.map (project m)).foldlM (fun ps e => FelSpec.insert e ps) p) := by
  induction todo generalizing set s read q p with
  | nil =>
    have length := congrArg List.length rest
    simp only [List.length_drop, List.length_nil] at length
    have done : ¬ read < Slice.len events := by
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    exact ⟨.Ok s, by rw [fel.ScalarFutureEvents.load_loop.eq_1, ite_eq_right done],
      s, rfl, q, view, rep, zero⟩
  | cons a xs ih =>
    have length := congrArg List.length rest
    simp only [List.length_drop, List.length_cons] at length
    have inside : read.val < events.val.length := by omega
    have guard : read < Slice.len events := by
      simpa only [UScalar.lt_equiv, Slice.len_val, Slice.length] using inside
    rw [List.drop_eq_getElem_cons inside] at rest
    obtain ⟨head, tail⟩ := List.cons.inj rest
    obtain ⟨_, get, rfl⟩ := Protocols.success (Slice.index_usize_spec events read inside)
    have cap := events.property
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := read) (y := 1#usize) (by simp; omega))
    have inc : next.val = read.val + 1 := by simpa using val
    obtain ⟨set', test, more⟩ := key_insert set a.key
    rw [fel.ScalarFutureEvents.load_loop.eq_1, ite_eq_left guard, get, bind_ok, head,
      List.map_cons, List.foldlM_cons]
    by_cases hit : key a.key ∈ p.map Event.key
    · have before := seen.mem_iff.mpr hit
      rw [FelSpec.insert, ite_eq_left (show (project m a).key ∈ p.map Event.key from hit)]
      refine ⟨.Err (.DuplicateEventKey a.key), ?_, a.key, rfl, rfl⟩
      simp [test, before]
    · have fresh := mt seen.mem_iff.mp hit
      simp only [List.length_cons] at size
      obtain ⟨out, after, call, placed, valid, floor⟩ :=
        insert_refines c m alloc env vacant s q a p view rep
          (by rw [zero]; exact Nat.zero_le _) (by omega) hit
      have perm := insertEvent_perm_cons (project m a) p
      have keys := ((more fresh).trans (seen.cons _)).trans (perm.map Event.key).symm
      have len := perm.length_eq
      rw [List.length_cons] at len
      obtain ⟨result, loop, done⟩ := ih set' out next (by rw [inc]; exact tail) (by omega) after _
        placed valid (by omega) keys (by omega)
      rw [(insert_fresh (e := project m a) rep.valid hit).1]
      refine ⟨result, ?_, done⟩
      simp [test, fresh, call, core.result.Result.Insts.CoreOpsTry.branch, step, loop]

/-- **The extracted loader is the specification's.** This covers arbitrary order and
    both kinds of queue. The slice itself bounds the number of events. -/
theorem load_events (alloc : Allocate A H M) (env : A) (vacant : Allocates c m alloc env)
    (copy : core.marker.Copy A) (events : Slice Raw) :
    ∃ result, fel.ScalarFutureEvents.load c.heap c.map copy alloc events env = ok result ∧
      Loaded c m result (FelSpec.load (events.val.map (project m))) := by
  obtain ⟨q, made, view⟩ := sized c m alloc env vacant (Slice.len events)
  have size := events.property
  obtain ⟨result, run, done⟩ := load_loop c m alloc env vacant events events.val ⟨[]⟩ q 0#usize
    (by simp) (Nat.zero_le _) _ [] view (empty_rep _)
    (by simp [Layout.base, empty]; split <;> rfl) (.refl _) (by simpa using size)
  refine ⟨result, ?_, done⟩
  simp only [fel.ScalarFutureEvents.load,
    RustTime.alloc.collections.btree.set.BTreeSetTGlobal.new, bind_ok, made]
  exact run

/-- The set is checked before the heap, so even two ordinary events
    with different bodies and a shared full key are refused immediately. -/
theorem loader_duplicate_iff (alloc : Allocate A H M) (env : A) (vacant : Allocates c m alloc env)
    (copy : core.marker.Copy A) (events : Slice Raw) :
    (∃ k, fel.ScalarFutureEvents.load c.heap c.map copy alloc events env =
      ok (.Err (.DuplicateEventKey k))) ↔ ¬ (keys events.val).Nodup := by
  obtain ⟨result, call, done⟩ := load_events c m alloc env vacant copy events
  let es := events.val.map (project m)
  have fit : ∀ e ∈ es, e.key.timeNs < 2^64 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact fits _ _
  have eq := load_refines es fit
  rw [call, ← project_keys m, ← load_duplicate_iff es fit]
  change Loaded c m result (FelSpec.load es) at done
  cases h : FelSpec.load es with
  | ok p =>
    rw [h] at done eq
    obtain ⟨s, rfl, _⟩ := done
    cases hl : load es <;> rw [hl] at eq
    · contradiction
    · simp
  | error j =>
    rw [h] at done eq
    obtain ⟨k, rfl, _⟩ := done
    cases hl : load es <;> rw [hl] at eq
    · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨k, rfl⟩⟩
    · contradiction

end FelProof.Live
