import Proof.Accept.WindowScan

/-! # Recovering the saved window for the dispatcher

Only the positions, logical population and departure times are needed
by the dispatcher. Use one repeat per entry, as in `Window.reset`.
The history of a pair that has already sent uses its own counters. -/

namespace DispatchProof.Accept.WindowRows

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window
open FalconSpec FalconProof SelectiveProof
open CardProof (ran same)

variable {w v : falcon_window.FalconWindow} {k base i : Nat} {ps : List Packet}

variable {x : FalconPlace} {xs : List FalconPlace}

def entry (x : FalconPlace) : Packet :=
  match x with
  | .Acknowledged => ⟨.acked, 0, none, 0, 1⟩
  | .Waiting => ⟨.waiting false, 0, none, 0, 1⟩
  | .InFlight t => ⟨.inFlight, t.val, none, 0, 1⟩

theorem Scan.departures (scan : Scan w xs) (h : Shape w k) {j : Nat} (bound : j < 2 ^ k)
    (has : leaf w.departures k j ≠ never) :
    ∃ i t, xs[i]? = some (.InFlight t) ∧ (w.base.val + i) % 2 ^ k = j := by
  have eq (a : Nat) : a ∈ leaves w ↔ a < 2 ^ k ∧ leaf w.departures k a ≠ never := by
    simp [leaves, h.places, leaf]
  have occupied : ∀ i x, xs[i]? = some x → flying x = true → (w.base.val + i) % 2 ^ k ∈ leaves w := by
    intro i x at' air
    cases x with
    | InFlight t =>
      obtain ⟨atLeaf, time⟩ := (scan.placed h at').2.2 t rfl
      exact (eq _).mpr ⟨Nat.mod_lt _ (by positivity), by rw [atLeaf]; exact time.ne⟩
    | _ => cases air
  have fits : xs.length ≤ 2 ^ k := by rw [scan.length]; exact h.fits
  obtain ⟨i, x, at', air, slot⟩ := accounted fits scan.sizes.2.2.2.2 occupied j ((eq j).mpr ⟨bound, has⟩)
  cases x with
  | InFlight t => exact ⟨i, t, at', slot⟩
  | _ => cases air

theorem Scan.leafAt (scan : Scan w xs) (h : Shape w k) (at' : xs[i]? = some x) :
    leaf w.departures k ((w.base.val + i) % 2 ^ k) = Packet.leaf (entry x) := by
  by_cases air : ∃ t, x = .InFlight t
  · obtain ⟨t, rfl⟩ := air
    exact (scan.placed h at').2.2 t rfl |>.1
  have clear : Packet.leaf (entry x) = never := by cases x <;> simp_all [entry, Packet.leaf]
  rw [clear]
  by_contra occupied
  obtain ⟨j, t, read, same'⟩ := scan.departures h (Nat.mod_lt _ (by positivity)) occupied
  have fits : xs.length ≤ 2 ^ k := by rw [scan.length]; exact h.fits
  have eq := place_inj (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).1 fits)
    (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 fits) same'
  subst j
  exact air ⟨t, Option.some.inj (at'.symm.trans read)⟩

theorem Scan.tracks (scan : Scan w xs) (h : Shape w k) (bound : w.next.val ≤ 2 ^ 32) :
    Window.Tracks w k := by
  obtain ⟨on, off, left, right, _⟩ := scan.sizes
  obtain ⟨pos, small, space⟩ := h.opened
  have fits : xs.length ≤ 2 ^ k := by rw [scan.length]; exact h.fits
  obtain ⟨opened, bits⟩ := bitmap (base := w.base.val) pos small (fits.trans space) left
    fun _ _ at' => (scan.placed h at').1
  obtain ⟨waiting, waits⟩ := bitmap (base := w.base.val) (ws := w.waiting)
    (by rw [h.waitLen]; exact pos) (by rw [h.waitLen]; exact small) (by rw [h.waitLen]; exact fits.trans space) right
    fun _ _ at' => (scan.placed h at').2.1
  let rs : Slice FalconRepeats :=
    Slice.from (List.replicate w.repeats.length ⟨0#u32, 1#u32⟩) (by rw [List.length_replicate]; exact w.repeats.property)
  have bd : dorrc (xs.map entry) < 2 ^ 64 := by
    have a := dorrc_le (xs.map entry)
    rw [List.length_map] at a
    have : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
    omega
  let v := { w with repeats := rs, repeated := UScalar.ofNatCore _ bd }
  have n : rs.length = w.repeats.length := by simp [rs, Slice.length]
  have next : w.next.val = w.base.val + (xs.map entry).length := by
    rw [List.length_map, scan.length]
    have := h.order
    omega
  refine ⟨v, w.base.val, xs.map entry, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, n.symm⟩, ?_⟩
  refine ⟨h.small, n.trans h.places, h.tree, rfl, next, by rwa [List.length_map],
    by rwa [← next], h.openLen, h.waitLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact opened
  · rw [List.length_map]; exact waiting
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨x, read, rfl⟩ := Option.map_eq_some_iff.mp at'
    change bit w.open _ = _
    rw [bits i x read]
    cases x <;> rfl
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨x, read, rfl⟩ := Option.map_eq_some_iff.mp at'
    change bit w.waiting _ = _
    rw [waits i x read]
    cases x <;> rfl
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨x, read, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact scan.leafAt h read
  · intro j hj out
    by_contra occupied
    obtain ⟨i, t, read, slot⟩ := scan.departures h hj occupied
    exact out i (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp read).1) slot
  · intro i p at' air
    rw [List.getElem?_map] at at'
    obtain ⟨x, read, rfl⟩ := Option.map_eq_some_iff.mp at'
    cases x with
    | InFlight t => exact ((scan.placed h read).2.2 t rfl).2
    | _ => cases air
  · intro i p at' _
    rw [List.getElem?_map] at at'
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp at'
    have lt : (w.base.val + i) % 2 ^ k < w.repeats.length := by rw [h.places]; exact Nat.mod_lt _ (by positivity)
    exact ⟨⟨0#u32, 1#u32⟩, by simp [v, rs, lt], by cases x <;> rfl, by cases x <;> rfl⟩
  · intro i p at' _
    rw [List.getElem?_map] at at'
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp at'
    cases x <;> exact Nat.le_refl 1
  · rw [dorc, List.countP_map, show ((fun p : Packet => p.place != .acked) ∘ entry) = live by funext x; cases x <;> rfl]
    exact on
  · rw [List.countP_map, show Packet.isWaiting ∘ entry = lost by funext x; cases x <;> rfl]
    exact off
  · exact UScalar.ofNatCore_val_eq ..

theorem Checked.tracks (rows : Checked w v) (empty : Holds v k 0 []) (bound : w.next.val ≤ 2 ^ 32) :
    Window.Tracks w k := by
  obtain ⟨xs, read⟩ := rows.scan
  exact read.tracks (WindowRows.shape empty rows.shape rows.nodes) bound

end DispatchProof.Accept.WindowRows
