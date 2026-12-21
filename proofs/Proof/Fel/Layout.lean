import Proof.Fel.Set
import Proof.Fel.RadixBits

/-!
# A representation relation for the two Scalar queue layouts

The heap and map are observed in removal order. The vectors need no
internal order: an occurrence in a vector is tagged with its actual index.
`Rep` relates *all* occurrences to the canonical list by permutation,
including the CE mark of each event. No key disappears in that relation.
-/

namespace FelProof

open DaysExecutor

abbrev Entries := List (Nat × Event)

structure Layout where
  /-- None for the small heap, some timestamp for the monotone radix queue. -/
  floor : Option Nat := none
  heap : List Event := []
  later : Entries := []
  timers : List Event := []

def Layout.base (q : Layout) : Nat := q.floor.getD 0

def Layout.contents (q : Layout) : List Event :=
  q.heap ++ (q.timers ++ q.later.map Prod.snd)

/-- Both standard-library containers supply their entries in removal
    order. This weaker ordering also permits reasoning about diagnostics. -/
def Ordered (es : List Event) := es.Pairwise fun x y => x.key ≤ y.key

def AtFloor (q : Layout) (e : Event) : Prop :=
  e.kind ≠ .retransmissionTimeout ∧ (q.floor = none ∨ e.key.timeNs = q.base)

def InMap (q : Layout) (e : Event) : Prop :=
  e.kind = .retransmissionTimeout ∧ q.base ≤ e.key.timeNs

def InBucket (q : Layout) (x : Nat × Event) : Prop :=
  q.floor ≠ none ∧ x.2.kind ≠ .retransmissionTimeout ∧ q.base < x.2.key.timeNs ∧
    x.2.key.timeNs < 2^64 ∧ x.1 = bucket q.base x.2.key.timeNs

structure Shape (q : Layout) : Prop where
  heap : Ordered q.heap
  timers : Ordered q.timers
  current : ∀ e ∈ q.heap, AtFloor q e
  timeout : ∀ e ∈ q.timers, InMap q e
  future : ∀ x ∈ q.later, InBucket q x

structure Rep (q : Layout) (p : List Event) : Prop extends Shape q where
  valid : CanonicalPending p
  perm : q.contents.Perm p
  fits : ∀ e ∈ p, e.key.timeNs < 2^64
  small : q.floor = none → q.heap.length ≤ 512

variable {q : Layout} {p : List Event} {e : Event}

theorem Shape.flat (s : Shape q) (h : q.floor = none) : q.later = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr (fun x hx => (s.future x hx).1 h)

theorem Rep.floor_le (r : Rep q p) {a : Event} (ha : a ∈ p) : q.base ≤ a.key.timeNs := by
  have mem := r.perm.symm.subset ha
  simp only [Layout.contents, List.mem_append, List.mem_map] at mem
  rcases mem with h | h | ⟨x, hx, rfl⟩
  · rcases (r.current a h).2 with h0 | h0
    · simp [Layout.base, h0]
    · exact h0.ge
  · exact (r.timeout a h).2
  · exact (r.future x hx).2.2.1.le

theorem Shape.bin_range (s : Shape q) {x : Nat × Event} (h : x ∈ q.later) : x.1 < 64 := by
  obtain ⟨_, _, later, fits, idx⟩ := s.future _ h
  rw [idx]
  exact bucket_range later fits

theorem Ordered.first (o : Ordered (e :: p)) (x : Event) (h : x ∈ e :: p) :
    e.key ≤ x.key := by
  rcases List.mem_cons.mp h with rfl | h
  · exact EventKey.le_refl _
  · exact (List.pairwise_cons.mp o).1 x h

theorem Ordered.insert (o : Ordered p) (a : Event) : Ordered (insertEvent a p) := by
  induction p with
  | nil => simp [Ordered, insertEvent]
  | cons e p ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp o
    rw [insertEvent]
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_, o⟩
      exact fun x hx => EventKey.le_trans le (o.first x hx)
    next gt =>
      refine List.pairwise_cons.mpr ⟨?_, ih rest⟩
      intro x hx
      rcases (mem_insertEvent_iff ..).mp hx with rfl | h
      · exact (EventKey.le_total ..).resolve_left gt
      · exact first _ h

/-- A standard-library update in one tier. Each heap insertion is observed
    by its sorted removal order. Map insertion here is used at a fresh key.
    A vector push adds exactly one tagged occurrence. -/
def Layout.put (q : Layout) (a : Event) : Layout :=
  if a.kind = .retransmissionTimeout then { q with timers := insertEvent a q.timers }
  else if q.floor ≠ none ∧ q.base < a.key.timeNs then
    { q with later := (bucket q.base a.key.timeNs, a) :: q.later }
  else { q with heap := insertEvent a q.heap }

@[simp] theorem put_floor (q : Layout) (a : Event) : (q.put a).floor = q.floor := by
  unfold Layout.put
  split_ifs <;> rfl

@[simp] theorem put_base (q : Layout) (a : Event) : (q.put a).base = q.base := by
  simp [Layout.base]

theorem put_contents (q : Layout) (a : Event) : (q.put a).contents.Perm (a :: q.contents) := by
  unfold Layout.put Layout.contents
  split_ifs
  · exact (((insertEvent_perm_cons ..).append_right _).append_left q.heap).trans List.perm_middle
  · simp only [List.map_cons]
    exact (List.perm_middle.append_left q.heap).trans List.perm_middle
  · exact (insertEvent_perm_cons ..).append_right _

theorem Shape.put (s : Shape q) (a : Event) (lo : q.base ≤ a.key.timeNs)
    (hi : a.key.timeNs < 2^64) : Shape (q.put a) := by
  unfold Layout.put
  split
  next timer =>
    refine ⟨s.heap, s.timers.insert a, s.current, ?_, s.future⟩
    intro x hx
    rcases (mem_insertEvent_iff ..).mp hx with rfl | hx
    · exact ⟨timer, lo⟩
    · exact s.timeout _ hx
  next plain =>
    split
    next future =>
      refine ⟨s.heap, s.timers, s.current, s.timeout, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨future.1, plain, future.2, hi, rfl⟩
      · exact s.future _ hx
    next ready =>
      refine ⟨s.heap.insert a, s.timers, ?_, s.timeout, s.future⟩
      intro x hx
      rcases (mem_insertEvent_iff ..).mp hx with rfl | hx
      · refine ⟨plain, ?_⟩
        by_cases flat : q.floor = none
        · exact .inl flat
        · exact .inr (Nat.le_antisymm (Nat.le_of_not_gt (fun lt => ready ⟨flat,lt⟩)) lo)
      · exact s.current _ hx

/-- A move from an arbitrary buffer. No assumption on the buffer's order. -/
def scatter (q : Layout) (xs : List Event) := xs.foldl Layout.put q

theorem scatter_spec (s : Shape q) (xs : List Event)
    (fit : ∀ a ∈ xs, q.base ≤ a.key.timeNs ∧ a.key.timeNs < 2^64) :
    Shape (scatter q xs) ∧ (scatter q xs).floor = q.floor ∧
    (scatter q xs).contents.Perm (xs ++ q.contents) := by
  induction xs generalizing q with
  | nil => exact ⟨s, rfl, .refl _⟩
  | cons a xs ih =>
    obtain ⟨lo, hi⟩ := fit a List.mem_cons_self
    obtain ⟨sh, fl, pm⟩ := ih (s.put a lo hi) (fun b hb => by
      rw [put_base]; exact fit b (List.mem_cons_of_mem _ hb))
    exact ⟨sh, fl.trans (put_floor q a),
      pm.trans (((put_contents q a).append_left xs).trans List.perm_middle)⟩

def empty (capacity : Nat) : Layout := { floor := if 512 < capacity then some 0 else none }

theorem empty_rep (capacity : Nat) : Rep (empty capacity) [] := by
  constructor
  · constructor <;> simp [empty, Ordered]
  · exact .nil
  · exact .refl _
  · simp
  · simp [empty]

/-- `into_vec` may return *any* permutation. The old map is transferred
    directly and the new floor is zero even in the middle of a dispatch. -/
def promote (q : Layout) (buffer : List Event) : Layout :=
  scatter { floor := some 0, timers := q.timers } buffer

theorem promote_rep (r : Rep q p) (small : q.floor = none) (buffer : List Event)
    (drained : buffer.Perm q.heap) :
    Rep (promote q buffer) p ∧ (promote q buffer).floor = some 0 := by
  let fresh : Layout := { floor := some 0, timers := q.timers }
  have sh : Shape fresh := by
    refine ⟨.nil, r.timers, ?_, ?_, ?_⟩
    · simp [fresh]
    · exact fun a ha => ⟨(r.timeout a ha).1, Nat.zero_le _⟩
    · simp [fresh]
  obtain ⟨s, f, pm⟩ := scatter_spec sh buffer (fun a ha =>
    ⟨Nat.zero_le _, r.fits a (r.perm.subset (List.mem_append_left _ (drained.subset ha)))⟩)
  have old : (buffer ++ fresh.contents).Perm p := by
    have perm := r.perm
    simp only [Layout.contents, r.toShape.flat small, List.map_nil, List.append_nil] at perm
    simpa [fresh, Layout.contents] using (drained.append_right q.timers).trans perm
  exact ⟨⟨s, r.valid, pm.trans old, r.fits, fun h => by simp [promote, f, fresh] at h⟩, f⟩

end FelProof
