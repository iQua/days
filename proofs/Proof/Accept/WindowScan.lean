import Proof.Accept.WindowLayout
import Proof.Falcon.Sender

/-! # What `window_agrees` read and checked at each sequence number

The loop calls `place` on the whole half-open interval. It visits the
leaves through their sequence numbers and also counts all occupied
leaves in storage. An acknowledged or waiting packet cannot hide a
departure at its own place, or at any free place. -/

namespace DispatchProof.Accept.WindowRows

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window
open FalconSpec FalconProof SelectiveProof
open CardProof (ran same)

variable {w v : falcon_window.FalconWindow} {k base i : Nat} {ps : List Packet}

variable {x : FalconPlace} {xs : List FalconPlace}

def live : FalconPlace → Bool
  | .Acknowledged => false
  | _ => true

def lost : FalconPlace → Bool
  | .Waiting => true
  | _ => false

def flying : FalconPlace → Bool
  | .InFlight _ => true
  | _ => false

def checkedTime : FalconPlace → Prop
  | .InFlight left => validate.falcon.departure_time left = ok true
  | _ => True

def leaves (w : falcon_window.FalconWindow) : List Nat :=
  (List.range w.repeats.length).filter fun j =>
    decide (node w.departures (w.repeats.length + j) ≠ never)

/-- One traversal, with the counters passed to the extracted comparisons.
    The counter of repeated transmissions is immaterial to `Window.Same`. -/
structure Scan (w : falcon_window.FalconWindow) (xs : List FalconPlace) : Prop where
  length : xs.length = w.next.val - w.base.val
  reads : ∀ i x, xs[i]? = some x → ∃ seq : U64, seq.val = w.base.val + i ∧
    place w seq = ok x ∧ checkedTime x
  counts : ∃ a b c bits waits : U64, ∃ air : Usize,
    a.val = xs.countP live ∧ b.val = xs.countP lost ∧ bits.val = slicePopcount w.open ∧
    waits.val = slicePopcount w.waiting ∧ air.val = (leaves w).length ∧
    validate.falcon.window_counts w a b c = ok true ∧
    validate.falcon.occupancy a b (bits, waits) air = ok true

structure Checked (w empty : falcon_window.FalconWindow) : Prop where
  shape : validate.falcon.window_shape w empty = ok true
  scan : ∃ xs, Scan w xs
  nodes : Branches w empty

theorem Scan.sizes (scan : Scan w xs) :
    w.unacknowledged.val = xs.countP live ∧ w.lost.val = xs.countP lost ∧
    slicePopcount w.open = xs.countP live ∧ slicePopcount w.waiting = xs.countP lost ∧
    (leaves w).length = xs.countP flying := by
  obtain ⟨a, b, c, bits, waits, air, on, off, l, r, t, counts, occ⟩ := scan.counts
  obtain ⟨left, right, actual⟩ := occupancy occ
  have both : a = w.unacknowledged ∧ b = w.lost := by
    unfold validate.falcon.window_counts at counts
    split at counts
    · split at counts
      · constructor <;> assumption
      · cases same counts
    · cases same counts
  have total : ∀ ys : List FalconPlace, ys.countP live = ys.countP lost + ys.countP flying := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases y <;> simp only [List.countP_cons, live, lost, flying, Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨both.1 ▸ on, both.2 ▸ off, l.symm.trans (left.trans on), r.symm.trans (right.trans off),
    by rw [← t, actual, on, off, total, Nat.add_sub_cancel_left]⟩

theorem Shape.opened (h : Shape w k) : 0 < w.open.length ∧ w.open.length ≤ 510 ∧ 2 ^ k ≤ w.open.length * 64 := by
  have : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have := h.openLen
  omega

theorem before (t : U64) (ok' : validate.falcon.departure_time t = ok true) : t.val < never := by
  unfold validate.falcon.departure_time at ok'
  rw [FalconProof.max_time, bind_ok] at ok'
  have le := of_decide_eq_true (same ok')
  exact lt_of_le_of_lt (show t.val ≤ (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val from le) (by decide)

theorem Scan.placed (scan : Scan w xs) (shape : Shape w k) (at' : xs[i]? = some x) :
    (live x = true → bit w.open (w.base.val + i) = true) ∧
    (lost x = true → bit w.waiting (w.base.val + i) = true) ∧
    ∀ left, x = .InFlight left →
      leaf w.departures k ((w.base.val + i) % 2 ^ k) = left.val ∧ left.val < never := by
  obtain ⟨seq, number, read, time⟩ := scan.reads i x at'
  obtain ⟨pos, small, _⟩ := shape.opened
  have openBit : roce_selective.ring_test w.open seq = ok (bit w.open seq.val) :=
    ring_test_refines _ _ pos small
  have waiting : roce_selective.ring_test w.waiting seq = ok (bit w.waiting seq.val) :=
    ring_test_refines _ _ (shape.waitLen.symm ▸ pos) (by rw [shape.waitLen]; exact small)
  rw [← number]
  unfold place at read
  rw [openBit, bind_ok] at read
  cases op : bit w.open seq.val with
  | false =>
    have eq : x = .Acknowledged := by simpa [op, eq_comm] using read
    simp [eq, live, lost]
  | true =>
    simp only [op, ↓reduceIte, waiting, bind_ok] at read
    cases wait : bit w.waiting seq.val with
    | true =>
      have eq : x = .Waiting := by simpa [wait, eq_comm] using read
      simp [eq, live, lost]
    | false =>
      simp only [wait, Bool.false_eq_true, ↓reduceIte] at read
      obtain ⟨j, lookup, read⟩ := ran read
      obtain ⟨j', lookup', val⟩ := success (place_of_spec shape.places seq)
      cases same (lookup.symm.trans lookup')
      obtain ⟨index, calc', read⟩ := ran read
      obtain ⟨t, get, read⟩ := ran read
      cases same read
      have eq : index.val = 2 ^ k + seq.val % 2 ^ k := by rw [add calc', Slice.len_val, shape.places, val]
      refine ⟨fun _ => rfl, by simp [lost], ?_⟩
      rintro left e
      cases e
      exact ⟨by rw [leaf, ← eq, node_read get], before _ time⟩

end DispatchProof.Accept.WindowRows
