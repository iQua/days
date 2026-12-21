import Proof.Fel.Pop
import Proof.Fel.Cancel

/-! # From live images and M3 batches to the canonical queue

A producer that has reserved every old origin sequence has no delayed
duplicate, even when the batch and the current minimum have the same time.
This section does not assume that a raw heap insertion checks every key.
-/

namespace FelProof

open DaysExecutor

variable {q : Layout} {p : List Event}

private theorem load_ok (xs : List Event) (valid : CanonicalPending p)
    (fresh : FreshEventKeys xs p) (unique : UniqueEventKeys xs) :
    xs.foldlM (fun ps a => FelSpec.insert a ps) p = .ok (insertEvents xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    have absent : a.key ∉ p.map Event.key := by
      intro mem
      obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
      exact fresh a List.mem_cons_self e he eq.symm
    obtain ⟨ok, good⟩ := insert_fresh valid absent
    obtain ⟨unused, distinct⟩ := List.nodup_cons.mp unique
    rw [List.foldlM_cons, ok]
    refine ih good ?_ distinct
    intro x hx y hy eq
    rcases (mem_insertEvent_iff ..).mp hy with rfl | old
    · exact unused (List.mem_map.mpr ⟨x,hx,eq⟩)
    · exact fresh x (List.mem_cons_of_mem _ hx) y old eq

theorem load_image (xs : List Event) (fit : ∀ a ∈ xs, a.key.timeNs < 2^64)
    (unique : UniqueEventKeys xs) :
    ∃ q, load xs = .ok q ∧ Rep q (canonicalizeEvents xs) := by
  have loaded := load_refines xs fit
  have ok : FelSpec.load xs = .ok (canonicalizeEvents xs) :=
    load_ok xs .nil (by simp [FreshEventKeys]) unique
  rw [ok] at loaded
  cases h : load xs with
  | error _ => rw [h] at loaded; contradiction
  | ok after => rw [h] at loaded; exact ⟨after, rfl, loaded⟩

theorem load_sorted (valid : CanonicalPending p) (fit : ∀ a ∈ p, a.key.timeNs < 2^64) :
    ∃ q, load p = .ok q ∧ Rep q p := by
  obtain ⟨q, loaded, rep⟩ := load_image p fit (keys_nodup valid)
  have eq := canonicalPending_eq_of_perm rep.valid valid
    (by simpa [canonicalizeEvents] using insertEvents_perm_append p [])
  exact ⟨q, loaded, eq ▸ rep⟩

/-- Insert a dispatch's output in call order. No seen-key set is needed
    when a producer has allocated a fresh interval of origin sequences. -/
def enqueue (q : Layout) : List Event → Except EventKey Layout
  | [] => .ok q
  | a :: xs =>
    match add q q.heap a with
    | .error k => .error k
    | .ok next => enqueue next xs

theorem enqueue_refines (r : Rep q p) (xs : List Event) (fresh : FreshEventKeys xs p)
    (unique : UniqueEventKeys xs) (fit : ∀ x ∈ xs, q.base ≤ x.key.timeNs ∧ x.key.timeNs < 2^64) :
    ∃ after, enqueue q xs = .ok after ∧ Rep after (insertEvents xs p) ∧ after.base ≤ q.base := by
  induction xs generalizing q p with
  | nil => exact ⟨q, rfl, r, le_rfl⟩
  | cons a xs ih =>
    have absent : a.key ∉ p.map Event.key := by
      intro mem
      obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
      exact fresh a List.mem_cons_self e he eq.symm
    obtain ⟨lo, hi⟩ := fit a List.mem_cons_self
    obtain ⟨mid, inserted, good, le⟩ := add_refines r _ (.refl _) lo hi absent
    obtain ⟨unused, distinct⟩ := List.nodup_cons.mp unique
    have next : FreshEventKeys xs (insertEvent a p) := by
      intro x hx y hy eq
      rcases (mem_insertEvent_iff ..).mp hy with rfl | old
      · exact unused (List.mem_map.mpr ⟨x,hx,eq⟩)
      · exact fresh x (List.mem_cons_of_mem _ hx) y old eq
    obtain ⟨after, ran, rep, floor⟩ := ih good next distinct fun x hx => by
      obtain ⟨lower, upper⟩ := fit x (List.mem_cons_of_mem _ hx)
      exact ⟨le.trans lower, upper⟩
    rw [enqueue, inserted]
    exact ⟨after, ran, rep, floor.trans le⟩

/-- The just-cancelled key remains absent through every sequence of
    deletions, pops and insertions not allocating this key again. -/
inductive PreservesAbsence (k : EventKey) : List Event → List Event → Prop
  | done (p : List Event) : PreservesAbsence k p p
  | erase {p rest : List Event} (a : Event) (tail : PreservesAbsence k (p.erase a) rest) :
      PreservesAbsence k p rest
  | insert {p rest : List Event} (a : Event) (different : a.key ≠ k)
      (tail : PreservesAbsence k (insertEvent a p) rest) : PreservesAbsence k p rest

theorem never_popped {k : EventKey} {rest : List Event} (gone : k ∉ p.map Event.key)
    (steps : PreservesAbsence k p rest) {a : Event} {after : Layout}
    (r : Rep q rest) (pop : popHot q = .ok (some (a,after))) : a.key ≠ k := by
  have absent : k ∉ rest.map Event.key := by
    clear pop r
    induction steps with
    | done => exact gone
    | erase _ _ ih =>
      exact ih (fun h => gone (((List.erase_sublist ..).map Event.key).subset h))
    | insert a diff _ ih =>
      apply ih
      rw [((insertEvent_perm_cons ..).map Event.key).mem_iff, List.map_cons]
      exact fun h => (List.mem_cons.mp h).elim (Ne.symm diff) gone
  cases rest with
  | nil => rw [(pop_refines r).2] at pop; cases pop
  | cons e es =>
    obtain ⟨_, _, popped, _⟩ := pop_refines r
    rw [popped] at pop
    cases pop
    exact fun eq => absent (List.mem_map.mpr ⟨_, List.mem_cons_self, eq⟩)

section Rust

open Aeneas Aeneas.Std RustTime EventProof

/-- The M3 extraction establishes the whole emitted interval. Only older
    pending keys of this owner need the cursor premise. -/
theorem enqueue_batch (r : Rep q p) {parent : event.Event} {seq last : U64}
    {before out : Children} {children : List Recorded} (run : Batch parent seq before children last out)
    (floor : q.base ≤ parent.key.time_ns.val)
    (reserved : ∀ a ∈ p, a.key.originNode = parent.target.val → a.key.originSeq < seq.val) :
    ∃ after, enqueue q (children.map Recorded.wire) = .ok after ∧
      Rep after (insertEvents (children.map Recorded.wire) p) ∧ after.base ≤ q.base := by
  have ks := (batch_result run).1
  refine enqueue_refines r _ ?_ (keys_unique ks) ?_
  · intro x hx y hy eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨lo, _, owner, _⟩ := keys_member ks _ ha
    have old := reserved y hy ((congrArg EventKey.originNode eq).symm.trans owner)
    have same : a.event.key.origin_seq.val = y.key.originSeq := congrArg EventKey.originSeq eq
    omega
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have later := (keys_member ks _ ha).2.2.2.2
    exact ⟨floor.trans (time_le (EventKey.lt_implies_le later)), a.event.key.time_ns.bv.isLt⟩

end Rust
end FelProof
