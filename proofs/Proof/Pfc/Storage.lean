import Proof.Pfc.Waiting

/-!
# Representation of the persistent FIFO order

This strengthens `Switch.Indexed` for the queue in `Proof.Pfc.Control`
and its existing first-eligible service rule. The proof pairs each
waiter with its arrival key. The implementation stores eight class
deques and the next key alongside the payload deque.

The interface to Rust storage is the logical order of each deque.
`push_back` appends, `pop_front` removes the first element, `remove(i)`
deletes position i, and `as_slices` splits at any point without changing
order. The pinned Rust `alloc/src/collections/vec_deque/mod.rs` also
bounds the length of a nonzero-sized element deque by `isize::MAX`.
`PayloadId` contains a u64. Thus the queue length is below 2^63 on
32-bit and 64-bit targets. The proofs use these library contracts and
the extracted selector. The mutation sites in `scalar/switch.rs`, the
deque internals and the map lookup by switch and queue slot remain
outside the extraction.
-/

namespace PfcControl.Switch.Storage

open Aeneas Aeneas.Std Result
open RustTime.scalar.pfc (Keys)

abbrev Entry := U64 × Waiting

def classKeys (es : List Entry) (p : Nat) : List U64 :=
  (es.filter (fun e => e.2.priority == p)).map Prod.fst

/-- Every removal spends at least two origin numbers. Each append advances
the key and increases the queue length together. Construction starts with
one key per waiter, independently of any imported arrival counters. -/
structure Inv (es : List Entry) (next cursor : U64) : Prop where
  priority : ∀ e ∈ es, e.2.priority < 8
  strict : (es.map Prod.fst).Pairwise (fun x y => x.val < y.val)
  below : ∀ k ∈ es.map Prod.fst, k.val < next.val
  budget : 2 * next.val ≤ 2 * es.length + cursor.val

variable {es : List Entry} {next cursor : U64}

theorem empty (cursor : U64) : Inv [] 0#u64 cursor := by
  constructor <;> simp

theorem Inv.advance (inv : Inv es next cursor) (after : U64) (later : cursor.val ≤ after.val) :
    Inv es next after :=
  { inv with budget := Nat.le_trans inv.budget (Nat.add_le_add_left later _) }

theorem Inv.fresh (inv : Inv es next cursor) (deque : es.length < 2 ^ 63) :
    next.val < U64.max := by
  have budget := inv.budget
  have bound := U64.le_max cursor
  rw [U64.max_eq]
  omega

/-- The physical queue and just the selected class append. The actual
u64 increment succeeds, and every older key stays strictly smaller. -/
theorem Inv.push (inv : Inv es next cursor) (deque : es.length < 2 ^ 63)
    (w : Waiting) (hp : w.priority < 8) :
    ∃ after, next + 1#u64 = ok after ∧ after.val = next.val + 1 ∧
      Inv (es ++ [(next, w)]) after cursor ∧
      ∀ p, classKeys (es ++ [(next, w)]) p =
        if w.priority = p then classKeys es p ++ [next] else classKeys es p := by
  obtain ⟨after, add, eq⟩ := Protocols.success (U64.add_spec (x := next) (y := 1#u64)
    (show next.val + 1 ≤ U64.max from inv.fresh deque))
  change after.val = next.val + 1 at eq
  refine ⟨after, add, eq, ?_, ?_⟩
  · constructor
    · rw [List.forall_mem_append]
      exact ⟨inv.priority, by simpa using hp⟩
    · simpa [List.pairwise_append] using And.intro inv.strict inv.below
    · intro k hk
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hk
      rcases hk with old | rfl
      · have := inv.below k old
        omega
      · omega
    · have := inv.budget
      simp only [List.length_append, List.length_singleton]
      omega
  · intro p
    by_cases same : w.priority = p <;> simp [classKeys, List.filter_append, same]

/-- Construction by one append after the other, as the switch builds its order of the classes.
The keys are precisely the initial physical positions, starting at zero. -/
theorem build (xs : List Waiting) (cursor : U64) (deque : xs.length < 2 ^ 63)
    (priority : ∀ w ∈ xs, w.priority < 8) :
    ∃ es next, Inv es next cursor ∧ es.map Prod.snd = xs ∧
      (es.map Prod.fst).map UScalar.val = List.range xs.length ∧ next.val = xs.length ∧
      xs.foldlM (fun (s : U64 × (Nat → List U64)) w => do
        let n ← s.1 + 1#u64
        ok (n, fun p => if w.priority = p then s.2 p ++ [s.1] else s.2 p))
        (0#u64, fun _ => []) = ok (next, classKeys es) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[], _, empty cursor, rfl, rfl, rfl, rfl⟩
  | append_singleton xs w ih =>
    simp only [List.length_append, List.length_singleton] at deque ⊢
    obtain ⟨es, next, inv, rfl, seq, len, built⟩ :=
      ih (by omega) (fun a h => priority a (by simp [h]))
    obtain ⟨after, add, inc, more, lanes⟩ :=
      inv.push (by simp only [List.length_map] at deque; omega) w (priority _ (by simp))
    refine ⟨_, after, more, by simp, by simp [List.range_succ, seq, len], by omega, ?_⟩
    rw [List.foldlM_append, built, bind_tc_ok, List.foldlM_cons]
    simp only [add, bind_ok, bind_tc_ok, funext lanes]
    rfl

private theorem partition (ps : List Nat) (unique : ps.Nodup)
    (covered : ∀ e ∈ es, e.2.priority ∈ ps) :
    (ps.flatMap (classKeys es)).Perm (es.map Prod.fst) := by
  induction ps generalizing es with
  | nil =>
    have empty : es = [] := List.eq_nil_iff_forall_not_mem.mpr
      fun e he => List.not_mem_nil (covered e he)
    simp [empty]
  | cons p ps ih =>
    obtain ⟨notin, nodup⟩ := List.nodup_cons.mp unique
    let rest := es.filter fun e => !(e.2.priority == p)
    have tail : (ps.flatMap (classKeys rest)).Perm (rest.map Prod.fst) := by
      apply ih nodup
      intro e he
      obtain ⟨mem, diff⟩ := List.mem_filter.mp he
      exact (List.mem_cons.mp (covered _ mem)).resolve_left (by simpa using diff)
    have keep : ps.flatMap (classKeys es) = ps.flatMap (classKeys rest) := by
      apply List.flatMap_congr
      intro q hq
      have diff : q ≠ p := by intro eq; exact notin (eq ▸ hq)
      unfold classKeys rest
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro e _
      by_cases same : e.2.priority = q <;> simp [same, diff]
    rw [List.flatMap_cons, keep]
    apply (tail.append_left _).trans
    simpa only [classKeys, rest, List.map_append] using
      (List.filter_append_perm (fun e : Entry => e.2.priority == p) es).map Prod.fst

/-- Any physical wrap in each class is allowed. -/
def Split (lanes : Aeneas.Std.Array Keys 8#usize) (es : List Entry) : Prop :=
  ∀ p : Nat, ∀ h : p < 8, keys (lanes.val[p]'(by simpa using h)) = classKeys es p

theorem Inv.indexed (inv : Inv es next cursor)
    {lanes : Aeneas.Std.Array Keys 8#usize} (split : Split lanes es) :
    Indexed lanes (es.map Prod.snd) := by
  refine ⟨es, rfl, inv.strict, ?_, split⟩
  have same : lanes.val.map keys = (List.range 8).map (classKeys es) := by
    apply List.ext_getElem (by simp)
    intro p hl hr
    have bound : p < 8 := by simpa using hl
    simpa only [List.getElem_map, List.getElem_range] using split p bound
  rw [List.flatMap_def, same, ← List.flatMap_def]
  exact partition _ List.nodup_range fun e he => List.mem_range.mpr (inv.priority e he)

theorem Inv.queueView (inv : Inv es next cursor) {T : Type} {read : ClassRead T}
    {ctx : T} {q : RustTime.scalar.pfc.Waiting}
    (rows : Rows read ctx q.payloads.1 q.payloads.2 (es.map Prod.snd))
    (split : ∀ lanes, q.order = some lanes → Split lanes es) :
    QueueView read ctx q (es.map Prod.snd) :=
  ⟨rows, fun lanes present => inv.indexed (split lanes present)⟩

end PfcControl.Switch.Storage
