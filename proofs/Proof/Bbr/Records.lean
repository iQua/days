import Proof.Bbr.Ring

/-!
# The packets of a flow in the store

`Records` relates the store to the counter of the lost packets that still wait, and `window` is the list of packets of the
specification. A packet changes in one step to `delivered`, `lost`, or a new record.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime

/-- Marked as lost, not arrived, and not sent again. -/
def waits (p : BbrSpec.Packet) : Bool := p.isLost && !p.isDelivered

def packetAt (f : bbr.Flow) (ps : bbr.packets.Packets) (i : ℕ) : BbrSpec.Packet := packetOf f i (view ps i)

/-- The packets of the specification for `first..last`. -/
def window (f : bbr.Flow) (ps : bbr.packets.Packets) (first last : ℕ) : List BbrSpec.Packet :=
  (List.range' first (last - first)).map (packetAt f ps)

theorem mem_window {f ps first last p} (h : p ∈ window f ps first last) : ∃ i, first ≤ i ∧ i < last ∧ p = packetAt f ps i := by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range'_1] at inside
  exact ⟨i, inside.1, by omega, rfl⟩

/-- What holds of the store between two calls. -/
structure Records (ps : bbr.packets.Packets) (b : bbr.Bbr) (f : bbr.Flow) (first last : ℕ) : Prop where
  ring : Ring ps first last
  waiting : b.waiting.val = (window f ps first last).countP waits
  /-- Each packet has at least one octet. -/
  inside : ∀ i < last, i * f.smss.val < f.total.val
  total : f.total.val ≤ 4503599627370496
  few : last - first ≤ 1073741823

variable {ps ps' : bbr.packets.Packets} {b b' : bbr.Bbr} {f : bbr.Flow} {first last : ℕ}

theorem split_range (h : first ≤ i) (h' : i < last) :
    List.range' first (last - first) = List.range' first (i - first) ++ i :: List.range' (i + 1) (last - (i + 1)) := by
  have e : last - first = (i - first) + ((last - (i + 1)) + 1) := by omega
  rw [e, ← List.range'_append_1, List.range'_succ]
  have : first + (i - first) = i := by omega
  rw [this]

theorem count_change {g g' : ℕ → BbrSpec.Packet} {i : ℕ} (h : first ≤ i) (h' : i < last)
    (same : ∀ j, first ≤ j → j < last → j ≠ i → g' j = g j) :
    ((List.range' first (last - first)).map g').countP waits + (waits (g i)).toNat =
      ((List.range' first (last - first)).map g).countP waits + (waits (g' i)).toNat := by
  have before : (List.range' first (i - first)).map g' = (List.range' first (i - first)).map g := by
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range'_1] at hj
    exact same j hj.1 (by omega) (by omega)
  have after : (List.range' (i + 1) (last - (i + 1))).map g' = (List.range' (i + 1) (last - (i + 1))).map g := by
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range'_1] at hj
    exact same j (by omega) (by omega) (by omega)
  rw [split_range h h']
  simp only [List.map_append, List.map_cons, List.countP_append, List.countP_cons, before, after]
  cases waits (g i) <;> cases waits (g' i) <;> simp <;> omega

/-- One record of the window was written. -/
theorem written_at (w : Written ps ps' index packet) (slots : Slots ps k) (room : last - first ≤ 2 ^ k)
    (h : first ≤ index) (h' : index < last) : packetAt f ps' index = packetOf f index packet ∧
      ∀ j, first ≤ j → j < last → j ≠ index → packetAt f ps' j = packetAt f ps j := by
  constructor
  · unfold packetAt; rw [w.2, ite_eq_left rfl]
  · intro j hj hj' other
    unfold packetAt
    rw [w.2, ite_eq_right]
    rw [slots.count, same_slot hj hj' h h' room]
    exact other

theorem Records.slots (r : Records ps b f first last) (h : first ≤ i) (h' : i < last) : ∃ k, Slots ps k ∧ last - first ≤ 2 ^ k := by
  rcases r.ring with ⟨_, empty⟩ | found
  · omega
  · exact found

theorem Records.few_waiting (r : Records ps b f first last) : b.waiting.val ≤ 1073741823 := by
  rw [r.waiting]
  refine Nat.le_trans List.countP_le_length ?_
  unfold window
  rw [List.length_map, List.length_range']
  exact r.few

/-- One record changes, and the counter with it. -/
theorem Records.write (r : Records ps b f first last) (slots : Slots ps k) (room : last - first ≤ 2 ^ k) (slots' : Slots ps' k)
    (w : Written ps ps' index packet) (h : first ≤ index) (h' : index < last)
    (waiting : b'.waiting.val + (waits (packetAt f ps index)).toNat = b.waiting.val + (waits (packetOf f index packet)).toNat) :
    Records ps' b' f first last := by
  obtain ⟨at', other⟩ := written_at (f := f) w slots room h h'
  refine ⟨.inr ⟨k, slots', room⟩, ?_, r.inside, r.total, r.few⟩
  have := count_change (g := packetAt f ps) (g' := packetAt f ps') h h' other
  rw [at'] at this
  have old := r.waiting
  unfold window at old ⊢
  omega

/-- Nothing but the counter is read of the state. -/
theorem Records.congr (r : Records ps b f first last) (same : b'.waiting = b.waiting) : Records ps b' f first last :=
  ⟨r.ring, by rw [same]; exact r.waiting, r.inside, r.total, r.few⟩

/-- A part of the window that satisfies nothing. -/
theorem filter_window {q : BbrSpec.Packet → Bool} {from' to' : ℕ} (h : first ≤ from') (h' : from' ≤ to') (h'' : to' ≤ last)
    (none' : ∀ i, first ≤ i → i < last → (i < from' ∨ to' ≤ i) → q (packetAt f ps i) = false) :
    (window f ps first last).filter q = ((List.range' from' (to' - from')).map (packetAt f ps)).filter q := by
  have e : List.range' first (last - first) = List.range' first (from' - first) ++ (List.range' from' (to' - from') ++
      List.range' to' (last - to')) := by
    have e1 : last - first = (from' - first) + ((to' - from') + (last - to')) := by omega
    have e2 : first + (from' - first) = from' := by omega
    have e3 : from' + (to' - from') = to' := by omega
    rw [e1, ← List.range'_append_1, ← List.range'_append_1, e2, e3]
  have empty : ∀ a m, (∀ i, a ≤ i → i < a + m → first ≤ i ∧ i < last ∧ (i < from' ∨ to' ≤ i)) →
      ((List.range' a m).map (packetAt f ps)).filter q = [] := by
    intro a m bounds
    rw [List.filter_eq_nil_iff]
    intro p hp
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range'_1] at inside
    obtain ⟨b1, b2, b3⟩ := bounds i inside.1 inside.2
    rw [none' i b1 b2 b3]; simp
  unfold window
  rw [e, List.map_append, List.map_append, List.filter_append, List.filter_append,
    empty first _ (fun i a b => ⟨a, by omega, by omega⟩), empty to' _ (fun i a b => ⟨by omega, by omega, by omega⟩),
    List.nil_append, List.append_nil]

/-- The size of a packet, as Rust computes it. -/
theorem packet_size_val (index : U64) (inside : index.val * f.smss.val < f.total.val) (total : f.total.val ≤ 4503599627370496)
    (p : bbr.packets.Packet) :
    ∃ z, bbr.packet_size f index = ok z ∧ z.val = (packetOf f index.val p).size ∧ z.val ≤ f.smss.val ∧
      index.val * f.smss.val + z.val ≤ f.total.val := by
  obtain ⟨i, run, value⟩ := mul64 (x := index) (y := f.smss) (by omega)
  refine ⟨core.cmp.impls.OrdU64.min f.smss (core.num.U64.saturating_sub f.total i), ?_, ?_, ?_, ?_⟩
  · unfold bbr.packet_size
    simp only [run, lift, bind_ok]
  · rw [min_word, sat_sub, value, packetOf_size]
  · rw [min_word]; exact Nat.min_le_left _ _
  · rw [min_word, sat_sub, value]; omega

theorem packet_size_eq (r : Records ps b f first last) (index : U64) (h : index.val < last) (p : bbr.packets.Packet) :
    ∃ z, bbr.packet_size f index = ok z ∧ z.val = (packetOf f index.val p).size ∧ z.val ≤ f.smss.val ∧
      index.val * f.smss.val + z.val ≤ f.total.val :=
  packet_size_val index (r.inside _ h) r.total p

end BbrProof
