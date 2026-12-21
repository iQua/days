import LeanGuard.Days.Collective.Broadcast
import Proof.Broadcast.Laws
import Mathlib.Data.List.Perm.Subperm

/-!
The declaration checker builds an inverse array for each ordered channel.
Show that its acceptance test really checks a permutation, that a lookup
gives the rank's position in the original order, and that all sends,
receipts and gates agree with the rank model.
-/

namespace BroadcastGuard

open LeanGuard.Days.Collective BroadcastSpec

def wire (e : Edge) : Broadcast.Edge := ⟨e.channel, e.rank, e.step⟩

def layout (p : Profile) : Broadcast.Layout :=
  Broadcast.layout p.ranks p.total p.root p.rings

private def inverse (xs : List Nat) (start : Nat) (a : Array Nat) :=
  (xs.zipIdx start).foldr (fun (r, i) (a : Array Nat) => a.setIfInBounds r i) a

private theorem inverse_size (xs : List Nat) (start : Nat) (a : Array Nat) :
    (inverse xs start a).size = a.size := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change ((inverse xs (start+1) a).setIfInBounds x start).size = _
    rw [Array.size_setIfInBounds, ih]

private theorem inverse_at (xs : List Nat) (start i : Nat) (a : Array Nat) (hi : i < a.size) :
    (inverse xs start a)[i]? =
      if i ∈ xs then some (start + xs.idxOf i) else a[i]? := by
  induction xs generalizing start with
  | nil => simp [inverse]
  | cons x xs ih =>
    change ((inverse xs (start+1) a).setIfInBounds x start)[i]? = _
    rw [Array.getElem?_setIfInBounds, inverse_size, ih]
    by_cases h : x = i
    · simp [h, hi]
    · simp [h, Ne.symm h, Nat.add_assoc, Nat.add_comm 1]

private theorem pos_size (xs : List Nat) :
    (Broadcast.ofRing xs).pos.size = xs.length := by
  change (inverse xs 0 (Array.replicate xs.length xs.length)).size = _
  rw [inverse_size, Array.size_replicate]

theorem inverse_slot (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (Broadcast.ofRing xs).pos[i]? = some (xs.idxOf i) := by
  change (inverse xs 0 (Array.replicate xs.length xs.length))[i]? = _
  rw [inverse_at _ _ _ _ (by simpa), Array.getElem?_replicate]
  split
  · simp
  · rename_i h
    simp [List.idxOf_eq_length h]

theorem permutation (xs : List Nat) (n : Nat) :
    (Broadcast.ofRing xs).valid n = true ↔ xs.Perm (List.range n) := by
  have size : (Broadcast.ofRing xs).order.size = xs.length := by simp [Broadcast.ofRing]
  rw [Broadcast.Ring.valid, Bool.and_eq_true, beq_iff_eq, size, Array.all_eq_true]
  constructor
  · rintro ⟨rfl, all⟩
    have subset : List.range xs.length ⊆ xs := by
      intro i mem
      have hi := List.mem_range.mp mem
      have bound : i < (Broadcast.ofRing xs).pos.size := by rwa [pos_size]
      have eq := inverse_slot xs i hi
      rw [Array.getElem?_eq_getElem bound, Option.some.injEq] at eq
      apply List.idxOf_lt_length_iff.mp
      rw [← eq]
      exact of_decide_eq_true (all i bound)
    exact ((List.nodup_range.subperm subset).perm_of_length_le (by simp)).symm
  · intro order
    have len := ring_length order
    refine ⟨len, fun i hi => ?_⟩
    have lt : i < xs.length := by rwa [pos_size] at hi
    have eq := inverse_slot xs i lt
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at eq
    rw [eq]
    exact decide_eq_true (index_lt order (by omega))

theorem admission (p : Profile) : (layout p).fits = true ↔ p.valid = true := by
  rw [Broadcast.Layout.fits, Bool.and_eq_true, valid_iff, Array.all_eq_true_iff_forall_mem]
  have size : (layout p).rings.size = p.rings.length := by simp [layout, Broadcast.layout]
  rw [Broadcast.Layout.count, size]
  refine and_congr Iff.rfl ?_
  simp [layout, Broadcast.layout, permutation]

/-- A root singleton by itself selects the implicit source order. An explicit
list contributes its actual rings and must have nonempty stripes. -/
theorem declared (n total r : Nat) (rings : List (List Nat)) :
    (Broadcast.decode n total ([r] :: rings)).filter (·.fits) =
      (profile n total (some r) (if rings.isEmpty then none else some rings)).map layout := by
  let p : Profile := ⟨n, total, r, if rings.isEmpty then [List.range n] else rings⟩
  have dec : Broadcast.decode n total ([r] :: rings) = some (layout p) := rfl
  have norm : (if rings.isEmpty then none else some rings).getD [List.range n] = p.rings := by
    cases rings <;> rfl
  rw [dec, profile]
  simp only [norm]
  change (some (layout p)).filter _ = (if p.valid then some p else none).map layout
  simp only [Option.filter_some, admission]
  split <;> rfl

variable {p : Profile} {k r : Nat} {e : Edge}

private theorem ring (hk : k < p.rings.length) :
    (layout p).rings.getD k default = Broadcast.ofRing (p.ring k) := by
  simp [layout, Broadcast.layout, Profile.ring, List.getD_eq_getElem?_getD, hk]

private theorem inverse_rank (h : p.valid = true) (hk : k < p.rings.length)
    (hr : r < p.ranks) :
    (Broadcast.ofRing (p.ring k)).pos.getD r p.ranks = (p.ring k).idxOf r := by
  have hr' : r < (p.ring k).length := by rwa [ring_length (ring_perm h hk)]
  rw [Array.getD_eq_getD_getElem?, inverse_slot _ _ hr']
  rfl

theorem move (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) (d : Nat) :
    (layout p).move k r d =
      let i := ((p.ring k).idxOf r + d) % p.ranks
      (p.ring k).getD i i := by
  simp only [Broadcast.Layout.move, ring hk, show (layout p).ranks = p.ranks from rfl,
    inverse_rank h hk hr]
  simp [Broadcast.ofRing, List.getD_eq_getElem?_getD]

theorem distance_eq (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    (layout p).distance k r = distance (p.ring k) p.ranks p.root r := by
  simp only [Broadcast.Layout.distance, ring hk, show (layout p).ranks = p.ranks from rfl,
    show (layout p).root = p.root from rfl, inverse_rank h hk hr, inverse_rank h hk (root_lt h)]
  rfl

theorem target (h : p.valid = true) (he : e ∈ edges p) :
    (layout p).target (wire e) = e.target p :=
  move h (mem_edges.mp he).1 (mem_edges.mp he).2.1 1

theorem chunk (p : Profile) (e : Edge) : (layout p).chunk (wire e) = e.chunk p := by
  simp [Broadcast.Layout.chunk, layout, Broadcast.layout, Edge.chunk, wire]
  rfl

theorem send (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    (layout p).sent k r = (sent p k r).map wire := by
  have next : (layout p).move k r 1 = successor (p.ring k) p.ranks r := move h hk hr 1
  simp only [Broadcast.Layout.sent, next, distance_eq h hk hr, sent,
    show (layout p).root = p.root from rfl]
  split <;> rfl

theorem receipt (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    (layout p).received k r = (received p k r).map wire := by
  simp only [Broadcast.Layout.received, move h hk hr, distance_eq h hk hr, received, predecessor,
    show (layout p).root = p.root from rfl, show (layout p).ranks = p.ranks from rfl]
  split <;> rfl

private theorem count (p : Profile) : (layout p).rings.size = p.rings.length := by
  simp [layout, Broadcast.layout]

theorem stages (h : p.valid = true) :
    (layout p).stages = (edges p).map wire := by
  rw [Broadcast.Layout.stages, count, edges, List.map_flatMap]
  apply List.flatMap_congr
  intro k hk
  rw [List.map_filterMap]
  exact List.filterMap_congr fun _ hr => send h (List.mem_range.mp hk) (List.mem_range.mp hr)

theorem sends_eq (h : p.valid = true) (hr : r < p.ranks) :
    (layout p).sends r = (sends p r).map wire := by
  rw [Broadcast.Layout.sends, count, sends, List.map_filterMap]
  exact List.filterMap_congr fun _ hk => send h (List.mem_range.mp hk) hr

theorem receipts_eq (h : p.valid = true) (hr : r < p.ranks) :
    (layout p).receipts r = (receipts p r).map wire := by
  rw [Broadcast.Layout.receipts, count, receipts, List.map_filterMap]
  exact List.filterMap_congr fun _ hk => receipt h (List.mem_range.mp hk) hr

def required {α : Type} (p : Profile) (e : Edge) (key : Edge → α)
    (entry : Recursive.Waits α) : Recursive.Waits α :=
  match e.wait p with
  | none => entry
  | some prior => ([], [key prior], (prior.chunk p).2)

theorem gate (h : p.valid = true) (he : e ∈ edges p) {α : Type}
    (key : Broadcast.Edge → α) (entry : Recursive.Waits α) :
    (layout p).gate (wire e) key entry = required p e (key ∘ wire) entry := by
  obtain ⟨hk, hr, _⟩ := mem_edges.mp he
  rw [Broadcast.Layout.gate, show (wire e).channel = e.channel from rfl,
    show (wire e).rank = e.rank from rfl, receipt h hk hr, required, Edge.wait]
  cases received p e.channel e.rank <;> simp [chunk]

end BroadcastGuard
