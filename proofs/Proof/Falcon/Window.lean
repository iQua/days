import Proof.Falcon.Spec
import Proof.Falcon.Tree
import Proof.Selective.Ring

/-!
# The window of a Falcon sender

The code keeps the packets of the specification in two bitmaps, a table of counters and the tree of departures, each used as a
ring. `Holds` says when they stand for a list of packets.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec SelectiveSpec SelectiveProof
set_option autoImplicit false

/-! ## The bitmaps -/

def bit (ws : Slice U64) (x : Nat) : Bool := sliceBit ws ((x / 64) % ws.length) (x % 64)

theorem mem_bit {ws : Slice U64} {lo hi x : Nat} (h : RingInv ws lo hi) (h1 : lo ≤ x) (h2 : x < hi) :
    mem x (sliceSet ws lo hi) = bit ws x := by
  rw [mem_sliceSet ws lo hi x h.1]; simp [h1, h2, bit]

theorem ring_set_bit {ws : Slice U64} {x : U64} {lo hi : Nat} (h : RingInv ws lo hi) (h1 : lo ≤ x.val) (h2 : x.val < hi) :
    roce_selective.ring_set ws x ⦃ r => r.2.length = ws.length ∧ RingInv r.2 lo hi ∧
      ∀ y, lo ≤ y → y < hi → bit r.2 y = if y = x.val then true else bit ws y ⦄ := by
  obtain ⟨c, w1, hrun, _, hinv, hset⟩ := ring_set_refines ws x h h1 h2
  obtain ⟨c', w1', hrun', hlen, _⟩ := ring_set_spec ws x h.1 h.2.1
  rw [hrun] at hrun'
  simp only [ok.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, rfl⟩ := hrun'
  rw [hrun]
  simp only [WP.spec_ok]
  refine ⟨hlen, hinv, fun y a b => ?_⟩
  rw [← mem_bit hinv a b, hset, mem_insertOrd, mem_bit h a b]
  by_cases hy : y = x.val <;> simp [hy]

theorem ring_clear_bit {ws : Slice U64} {x : U64} {lo hi : Nat} (h : RingInv ws lo hi) (h1 : lo ≤ x.val) (h2 : x.val < hi) :
    roce_selective.ring_clear ws x ⦃ r => r.1 = bit ws x.val ∧ r.2.length = ws.length ∧ RingInv r.2 lo hi ∧
      ∀ y, lo ≤ y → y < hi → bit r.2 y = if y = x.val then false else bit ws y ⦄ := by
  obtain ⟨c, w1, hrun, hc, hinv, hset⟩ := ring_clear_refines ws x h h1 h2
  obtain ⟨c', w1', hrun', hlen, _⟩ := ring_clear_spec ws x h.1 h.2.1
  rw [hrun] at hrun'
  simp only [ok.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, rfl⟩ := hrun'
  rw [hrun]
  simp only [WP.spec_ok]
  refine ⟨by rw [hc, mem_bit h h1 h2], hlen, hinv, fun y a b => ?_⟩
  rw [← mem_bit hinv a b, hset, mem_eraseOrd _ _ (sliceSet_sorted ws lo hi), mem_bit h a b]
  by_cases hy : y = x.val <;> simp [hy]

/-- One more place at the end: its bit is clear. -/
theorem ring_grow {ws : Slice U64} {lo hi : Nat} (h : RingInv ws lo hi) (hs : hi + 1 - lo ≤ ws.length * 64) :
    RingInv ws lo (hi + 1) ∧ bit ws hi = false := by
  refine ⟨⟨h.1, h.2.1, by have := h.2.2.1; omega, hs, fun w a b c d => ?_⟩, ?_⟩
  · obtain ⟨o, e1, e2, e3⟩ := h.2.2.2.2 w a b c d
    exact ⟨o, e1, by omega, e3⟩
  · by_contra hb
    have hb : bit ws hi = true := by simpa using hb
    obtain ⟨o, e1, e2, e3, e4⟩ := h.2.2.2.2 _ (Nat.mod_lt _ h.1) _ (Nat.mod_lt hi (by decide : 0 < 64)) hb
    have := no_alias_after_wrap h.1 hs e1 (by omega) (show lo ≤ hi by omega) (by omega) e3 e4
    omega

/-- The first places go, if their bits are clear. -/
theorem ring_raise {ws : Slice U64} {lo lo' hi : Nat} (h : RingInv ws lo hi) (h1 : lo ≤ lo') (h2 : lo' ≤ hi)
    (hc : ∀ y, lo ≤ y → y < lo' → bit ws y = false) : RingInv ws lo' hi := by
  refine ⟨h.1, h.2.1, h2, by have := h.2.2.2.1; omega, fun w a b c d => ?_⟩
  obtain ⟨o, e1, e2, e3, e4⟩ := h.2.2.2.2 w a b c d
  refine ⟨o, ?_, e2, e3, e4⟩
  by_contra hlt
  have := hc o e1 (by omega)
  unfold bit at this
  rw [e3, e4, d] at this
  cases this

/-! ## The relation -/

abbrev never : Nat := 2 ^ 64 - 1

def Packet.isWaiting (p : Packet) : Bool :=
  match p.place with | .waiting _ => true | _ => false

/-- What the leaf of a packet holds. -/
def Packet.leaf (p : Packet) : Nat := if p.place = .inFlight then p.sentNs else never

structure Holds (w : FalconWindow) (k base : Nat) (ps : List Packet) : Prop where
  small : k ≤ 10
  places : w.repeats.length = 2 ^ k
  tree : Tree w.departures k
  baseEq : w.base.val = base
  nextEq : w.next.val = base + ps.length
  fits : ps.length ≤ 2 ^ k
  bound : base + ps.length ≤ 2 ^ 32
  openLen : w.open.length * 64 = max 64 (2 ^ k)
  waitLen : w.waiting.length = w.open.length
  openInv : RingInv w.open base (base + ps.length)
  waitInv : RingInv w.waiting base (base + ps.length)
  openBit : ∀ (i : Nat) (p : Packet), ps[i]? = some p → bit w.open (base + i) = (p.place != .acked)
  waitBit : ∀ (i : Nat) (p : Packet), ps[i]? = some p → bit w.waiting (base + i) = Packet.isWaiting p
  leafAt : ∀ (i : Nat) (p : Packet), ps[i]? = some p → leaf w.departures k ((base + i) % 2 ^ k) = Packet.leaf p
  leafOut : ∀ j, j < 2 ^ k → (∀ i, i < ps.length → (base + i) % 2 ^ k ≠ j) → leaf w.departures k j = never
  time : ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place = .inFlight → p.sentNs < never
  counts : ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place ≠ .acked →
    ∃ r, w.repeats.val[(base + i) % 2 ^ k]? = some r ∧ r.timeouts.val = p.timeouts ∧ r.early.val = p.early
  waited : ∀ (i : Nat) (p : Packet), ps[i]? = some p → Packet.isWaiting p = true → 1 ≤ p.repeats
  unacknowledged : w.unacknowledged.val = dorc ps
  lost : w.lost.val = ps.countP Packet.isWaiting
  repeated : w.repeated.val = dorrc ps

theorem place_inj {base i j P : Nat} (hi : i < P) (hj : j < P) (h : (base + i) % P = (base + j) % P) : i = j := by
  have h1 : i ≡ j [MOD P] := Nat.ModEq.add_left_cancel' base h
  exact Nat.ModEq.eq_of_lt_of_lt h1 hi hj

theorem place_of_spec {w : FalconWindow} {k : Nat} (hp : w.repeats.length = 2 ^ k) (psn : U64) :
    place_of w psn ⦃ r => r.val = psn.val % 2 ^ k ⦄ := by
  unfold place_of
  have hu : w.repeats.length ≤ Usize.max := w.repeats.property
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hlen := Slice.len_val w.repeats
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .U64 (Slice.len w.repeats)).val = 2 ^ k := by
    rw [UScalar.cast_val_eq, hlen, hp]
    apply Nat.mod_eq_of_lt
    have := (Slice.len w.repeats).hBounds
    rw [hlen, hp] at this
    have hb : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hb)
  step as ⟨m, hm⟩
  have hand : (psn &&& m).val = psn.val % 2 ^ k := by
    rw [UScalar.val_and, show m.val = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]
  rw [UScalar.cast_val_eq, hand]
  apply Nat.mod_eq_of_lt
  have : psn.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk
  have := (Slice.len w.repeats).hBounds
  rw [hlen, hp] at this
  omega

theorem count_set (f : Packet → Bool) {ps : List Packet} {i : Nat} {p : Packet} (h : ps[i]? = some p) (q : Packet) :
    (ps.set i q).countP f + (if f p then 1 else 0) = ps.countP f + if f q then 1 else 0 := by
  induction ps generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.countP_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.countP_cons]
      omega

theorem count_pos (f : Packet → Bool) {ps : List Packet} {i : Nat} {p : Packet} (h : ps[i]? = some p) (hf : f p = true) :
    1 ≤ ps.countP f := by
  have := List.mem_of_getElem? h
  exact List.countP_pos_iff.mpr ⟨p, this, hf⟩

theorem getElem?_set' {ps : List Packet} {i j : Nat} {p q r : Packet} (h : ps[i]? = some p) (hr : (ps.set i q)[j]? = some r) :
    (j = i ∧ r = q) ∨ (j ≠ i ∧ ps[j]? = some r) := by
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_set] at hr
  by_cases hj : i = j
  · subst hj; simp [hi] at hr; exact .inl ⟨rfl, hr.symm⟩
  · rw [ite_eq_right hj] at hr; exact .inr ⟨Ne.symm hj, hr⟩

/-- One packet changes, and with it its bits, its leaf and its counters. -/
theorem Holds.set {w w' : FalconWindow} {k base i : Nat} {ps : List Packet} {p : Packet} (h : Holds w k base ps)
    (hp : ps[i]? = some p) (q : Packet) (hb : w'.base = w.base) (hn : w'.next = w.next)
    (hplaces : w'.repeats.length = w.repeats.length) (htree : Tree w'.departures k)
    (hleaf : ∀ j, leaf w'.departures k j = if j = (base + i) % 2 ^ k then Packet.leaf q else leaf w.departures k j)
    (hol : w'.open.length = w.open.length) (hoi : RingInv w'.open base (base + ps.length))
    (hob : ∀ y, base ≤ y → y < base + ps.length → bit w'.open y = if y = base + i then q.place != .acked else bit w.open y)
    (hwl : w'.waiting.length = w.waiting.length) (hwi : RingInv w'.waiting base (base + ps.length))
    (hwb : ∀ y, base ≤ y → y < base + ps.length →
      bit w'.waiting y = if y = base + i then Packet.isWaiting q else bit w.waiting y)
    (hrep : ∀ j, j ≠ (base + i) % 2 ^ k → w'.repeats.val[j]? = w.repeats.val[j]?)
    (hrepi : q.place ≠ .acked →
      ∃ r, w'.repeats.val[(base + i) % 2 ^ k]? = some r ∧ r.timeouts.val = q.timeouts ∧ r.early.val = q.early)
    (htime : q.place = .inFlight → q.sentNs < never) (hwaited : Packet.isWaiting q = true → 1 ≤ q.repeats)
    (hu : w'.unacknowledged.val = dorc (ps.set i q)) (hl : w'.lost.val = (ps.set i q).countP Packet.isWaiting)
    (hr : w'.repeated.val = dorrc (ps.set i q)) : Holds w' k base (ps.set i q) := by
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp hp).1
  have hfits := h.fits
  have hother : ∀ {j r}, j ≠ i → ps[j]? = some r → (base + j) % 2 ^ k ≠ (base + i) % 2 ^ k := by
    intro j r hj hr he
    have : j < ps.length := (List.getElem?_eq_some_iff.mp hr).1
    exact hj (place_inj (by omega) (by omega) he)
  constructor
  case small => exact h.small
  case places => rw [hplaces, h.places]
  case tree => exact htree
  case baseEq => rw [hb, h.baseEq]
  case nextEq => rw [hn, h.nextEq, List.length_set]
  case fits => rw [List.length_set]; exact h.fits
  case bound => rw [List.length_set]; exact h.bound
  case openLen => rw [hol, h.openLen]
  case waitLen => rw [hwl, hol, h.waitLen]
  case openInv => rw [List.length_set]; exact hoi
  case waitInv => rw [List.length_set]; exact hwi
  case openBit =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨hj, hr⟩
    · rw [hob _ (by omega) (by omega), ite_eq_left rfl]
    · have : j < ps.length := (List.getElem?_eq_some_iff.mp hr).1
      rw [hob _ (by omega) (by omega), ite_eq_right (by omega), h.openBit j r hr]
  case waitBit =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨hj, hr⟩
    · rw [hwb _ (by omega) (by omega), ite_eq_left rfl]
    · have : j < ps.length := (List.getElem?_eq_some_iff.mp hr).1
      rw [hwb _ (by omega) (by omega), ite_eq_right (by omega), h.waitBit j r hr]
  case leafAt =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨hj, hr⟩
    · rw [hleaf, ite_eq_left rfl]
    · rw [hleaf, ite_eq_right (hother hj hr), h.leafAt j r hr]
  case leafOut =>
    intro j hj ho
    rw [List.length_set] at ho
    rw [hleaf, ite_eq_right (Ne.symm (ho i hi)), h.leafOut j hj ho]
  case time =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · exact htime
    · exact h.time j r hr
  case counts =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨hj, hr⟩
    · exact hrepi
    · rw [hrep _ (hother hj hr)]; exact h.counts j r hr
  case waited =>
    intro j r hjr
    rcases getElem?_set' hp hjr with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · exact hwaited
    · exact h.waited j r hr
  case unacknowledged => exact hu
  case lost => exact hl
  case repeated => exact hr

/-! ## A packet leaves -/

theorem slice_set_getElem? {α : Type} (s : Slice α) (i : Usize) (x : α) (j : Nat) (hi : i.val < s.length) :
    (s.set i x).val[j]? = if j = i.val then some x else s.val[j]? := by
  rw [Slice.set_val_eq, List.getElem?_set]
  by_cases h : i.val = j
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem dorc_append (ps : List Packet) (p : Packet) : dorc (ps ++ [p]) = dorc ps + if p.place != .acked then 1 else 0 := by
  simp [dorc, List.countP_append, List.countP_cons]

theorem getElem?_snoc {ps : List Packet} {p q : Packet} {i : Nat} (h : (ps ++ [q])[i]? = some p) :
    (i < ps.length ∧ ps[i]? = some p) ∨ (i = ps.length ∧ p = q) := by
  rw [List.getElem?_append] at h
  split at h
  case isTrue hi => exact .inl ⟨hi, h⟩
  case isFalse hi =>
    have hl : i - ps.length < [q].length := (List.getElem?_eq_some_iff.mp h).1
    have he : i = ps.length := by simp at hl; omega
    subst he
    simp at h
    exact .inr ⟨rfl, h.symm⟩

theorem ring_room {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) :
    2 ^ k ≤ w.open.length * 64 ∧ w.open.length * 64 ≤ 1024 := by
  have h1 := h.openLen
  have h2 : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  omega

theorem dorc_le (ps : List Packet) : dorc ps ≤ ps.length := List.countP_le_length

theorem send_first_spec {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) (now : U64)
    (hroom : ps.length < 2 ^ k) (hb : base + ps.length < 2 ^ 32) (hnow : now.val < never) :
    send_first w now ⦃ w' => Holds w' k base
      (ps ++ [{ place := .inFlight, sentNs := now.val, rackDueNs := none, timeouts := 0, early := 0 }]) ∧
        w'.repeats.length = w.repeats.length ⦄ := by
  unfold send_first
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have hrr := ring_room h
  have hdl := dorc_le ps
  have hun := h.unacknowledged
  have hne := h.nextEq
  obtain ⟨go, gob⟩ := ring_grow h.openInv (by omega)
  obtain ⟨gw, gwb⟩ := ring_grow h.waitInv (by rw [h.waitLen]; omega)
  step with place_of_spec h.places as ⟨pl, hpl⟩
  have hpl' : pl.val < 2 ^ k := by rw [hpl]; exact Nat.mod_lt _ hpk
  step as ⟨rs, hrs⟩
  · rw [h.places]; exact hpl'
  step with tree_set_spec h.tree pl now hpl' as ⟨t, ht, hleaf⟩
  step with ring_set_bit (x := w.next) go (by omega) (by omega) as ⟨_, s2, s2l, s2i, s2b⟩
  step as ⟨u, hu⟩
  step as ⟨n, hn⟩
  have hnew : ∀ {j r}, ps[j]? = some r → j < ps.length := fun hr => (List.getElem?_eq_some_iff.mp hr).1
  have hplne : ∀ j, j < ps.length → (base + j) % 2 ^ k ≠ pl.val := by
    intro j hj he
    rw [hpl, hne] at he
    have := place_inj (by omega) (by omega) he
    omega
  have hll : (ps ++ [({ place := .inFlight, sentNs := now.val, rackDueNs := none, timeouts := 0, early := 0 } : Packet)]).length
      = ps.length + 1 := by simp
  refine ⟨?_, by rw [hrs, Slice.set_length]⟩
  constructor
  case small => exact h.small
  case places => show rs.length = _; rw [hrs, Slice.set_length, h.places]
  case tree => exact ht
  case baseEq => exact h.baseEq
  case nextEq => show n.val = _; rw [hll]; omega
  case fits => rw [hll]; omega
  case bound => rw [hll]; omega
  case openLen => show s2.length * 64 = _; rw [s2l, h.openLen]
  case waitLen => show w.waiting.length = s2.length; rw [s2l, h.waitLen]
  case openInv => rw [hll]; exact s2i
  case waitInv => rw [hll]; exact gw
  case openBit =>
    intro j r hjr
    show bit s2 _ = _
    rcases getElem?_snoc hjr with ⟨hj, hr⟩ | ⟨rfl, rfl⟩
    · rw [s2b _ (by omega) (by omega), ite_eq_right (by omega), h.openBit j r hr]
    · rw [s2b _ (by omega) (by omega), ite_eq_left (by omega)]; rfl
  case waitBit =>
    intro j r hjr
    rcases getElem?_snoc hjr with ⟨hj, hr⟩ | ⟨rfl, rfl⟩
    · exact h.waitBit j r hr
    · exact gwb
  case leafAt =>
    intro j r hjr
    show leaf t k _ = _
    rcases getElem?_snoc hjr with ⟨hj, hr⟩ | ⟨rfl, rfl⟩
    · rw [hleaf, ite_eq_right (hplne j hj), h.leafAt j r hr]
    · rw [hleaf, ite_eq_left (by rw [hpl, hne])]; rfl
  case leafOut =>
    intro j hj ho
    rw [hll] at ho
    show leaf t k _ = _
    rw [hleaf, ite_eq_right (by rw [hpl, hne]; exact Ne.symm (ho ps.length (by omega)))]
    exact h.leafOut j hj (fun i hi => ho i (by omega))
  case time =>
    intro j r hjr
    rcases getElem?_snoc hjr with ⟨_, hr⟩ | ⟨rfl, rfl⟩
    · exact h.time j r hr
    · exact fun _ => hnow
  case counts =>
    intro j r hjr
    show _ → ∃ x, rs.val[_]? = _ ∧ _
    rw [hrs, slice_set_getElem? _ _ _ _ (by rw [h.places]; exact hpl')]
    rcases getElem?_snoc hjr with ⟨hj, hr⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (hplne j hj)]; exact h.counts j r hr
    · rw [ite_eq_left (by rw [hpl, hne])]; exact fun _ => ⟨_, rfl, rfl, rfl⟩
  case waited =>
    intro j r hjr
    rcases getElem?_snoc hjr with ⟨_, hr⟩ | ⟨rfl, rfl⟩
    · exact h.waited j r hr
    · intro hc; cases hc
  case unacknowledged => show u.val = _; rw [dorc_append, hu, hun]; rfl
  case lost => show w.lost.val = _; rw [h.lost, List.countP_append]; rfl
  case repeated => show w.repeated.val = _; rw [h.repeated]; unfold dorrc; rw [List.countP_append]; rfl

theorem index_of {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) {i : Nat} {p : Packet}
    (hp : ps[i]? = some p) : i < ps.length ∧ i < 2 ^ k ∧ (base + i) % 2 ^ k < 2 ^ k := by
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨hi, by have := h.fits; omega, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem dorrc_le (ps : List Packet) : dorrc ps ≤ ps.length := List.countP_le_length

theorem send_again_spec {w : FalconWindow} {k base i : Nat} {ps : List Packet} {p : Packet} {probe : Bool}
    (h : Holds w k base ps) (hp : ps[i]? = some p) (hw : p.place = .waiting probe) (psn now : U64)
    (hpsn : psn.val = base + i) (hnow : now.val < never) :
    send_again w psn now ⦃ w' => Holds w' k base (ps.set i { p with place := .inFlight, sentNs := now.val }) ⦄ := by
  unfold send_again
  obtain ⟨hi, hik, hplt⟩ := index_of h hp
  have hisw : Packet.isWaiting p = true := by simp [Packet.isWaiting, hw]
  have hrep := h.waited i p hp hisw
  have hpos := count_pos _ hp hisw
  have hl := h.lost
  have hr := h.repeated
  have hrl := dorrc_le ps
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have hfits := h.fits
  step with place_of_spec h.places as ⟨pl, hpl⟩
  rw [hpsn] at hpl
  step with tree_set_spec h.tree pl now (by omega) as ⟨t, ht, hleaf⟩
  step with ring_clear_bit (x := psn) h.waitInv (by omega) (by omega) as ⟨_, s1, _, s1l, s1i, s1b⟩
  step as ⟨l, hl'⟩
  step as ⟨r, hr'⟩
  have c1 := count_set (fun p => p.place != .acked) hp { p with place := .inFlight, sentNs := now.val }
  have c2 := count_set Packet.isWaiting hp { p with place := .inFlight, sentNs := now.val }
  have c3 := count_set (fun p => p.place == .inFlight && decide (1 ≤ p.repeats)) hp { p with place := .inFlight, sentNs := now.val }
  apply h.set (w' := { w with lost := l, repeated := r, waiting := s1, departures := t }) hp _ rfl rfl rfl ht
  · intro j; rw [hleaf, hpl]; rfl
  · rfl
  · exact h.openInv
  · intro y _ _
    split
    · subst y; rw [h.openBit i p hp, hw]; rfl
    · rfl
  · exact s1l
  · exact s1i
  · intro y a b
    show bit s1 y = _
    rw [s1b y a b, hpsn]; rfl
  · intro j _; rfl
  · intro _
    exact h.counts i p hp (by rw [hw]; exact fun hc => by cases hc)
  · exact fun _ => hnow
  · intro hc; cases hc
  · show w.unacknowledged.val = _
    rw [h.unacknowledged]
    simp only [hw] at c1
    unfold dorc
    simpa using c1.symm
  · show l.val = _
    simp only [hisw] at c2
    have : Packet.isWaiting { p with place := .inFlight, sentNs := now.val } = false := rfl
    rw [this] at c2
    simp only [if_true, Bool.false_eq_true, if_false] at c2
    omega
  · show r.val = _
    have e : (1 ≤ Packet.repeats { p with place := .inFlight, sentNs := now.val }) := hrep
    simp only [hw, e] at c3
    unfold dorrc at hr ⊢
    simp at c3
    omega

/-! ## A packet is found lost -/

theorem lose_packet_spec {w : FalconWindow} {k base i : Nat} {ps : List Packet} {p : Packet} (h : Holds w k base ps)
    (hp : ps[i]? = some p) (hf : p.place = .inFlight) (cause : Cause) (psn : U64) (timeout : Bool)
    (ht : timeout = decide (cause = .timeout)) (hpsn : psn.val = base + i)
    (hmax : (p.lose cause).timeouts < 2 ^ 32 ∧ (p.lose cause).early < 2 ^ 32) :
    lose_packet w psn timeout ⦃ r => r.1.val = p.repeats + 1 ∧ Holds r.2 k base (ps.set i (p.lose cause)) ∧
      r.2.repeats.length = w.repeats.length ⦄ := by
  unfold lose_packet
  obtain ⟨hi, hik, hplt⟩ := index_of h hp
  obtain ⟨r0, hr0, hrt, hre⟩ := h.counts i p hp (by rw [hf]; exact fun hc => by cases hc)
  have hl := h.lost
  have hcl : ps.countP Packet.isWaiting ≤ ps.length := List.countP_le_length
  have hr := h.repeated
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have hfits := h.fits
  have hrepl : (p.lose cause).repeats = p.repeats + 1 := by
    unfold Packet.lose Packet.repeats; dsimp only; split <;> omega
  step with place_of_spec h.places as ⟨pl, hpl⟩
  rw [hpsn] at hpl
  have hplen : pl.val < w.repeats.length := by rw [h.places]; omega
  step as ⟨before, hbefore⟩
  have hbe : before = r0 := by
    rw [← hpl, List.getElem?_eq_getElem hplen, Option.some.injEq] at hr0
    rw [hbefore]; exact hr0
  subst hbe
  have hcounts : (if timeout then do
        let i2 ← before.timeouts + 1#u32
        ok (i2, before.early)
      else do
        let i2 ← before.early + 1#u32
        ok (before.timeouts, i2)) ⦃ c => c.1.val = (p.lose cause).timeouts ∧ c.2.val = (p.lose cause).early ⦄ := by
    subst ht
    unfold Packet.lose at hmax ⊢
    dsimp only at hmax ⊢
    by_cases hc : cause = .timeout
    · simp only [hc, decide_true, if_true] at hmax ⊢
      step as ⟨a, ha⟩
      exact ⟨by omega, hre⟩
    · simp only [hc, decide_false, Bool.false_eq_true, if_false] at hmax ⊢
      step as ⟨a, ha⟩
      exact ⟨hrt, by omega⟩
  apply WP.spec_bind hcounts
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  dsimp only at ha hb ⊢
  step as ⟨x, back, hx, hback⟩
  step with tree_set_spec h.tree pl NOT_IN_FLIGHT (by omega) as ⟨t, htr, hleaf⟩
  step with ring_set_bit (x := psn) h.waitInv (by omega) (by omega) as ⟨_, s1, s1l, s1i, s1b⟩
  step as ⟨l, hl'⟩
  simp only [lift, bind_ok]
  have ca : (UScalar.cast .U64 a).val = a.val := by simp
  have cb : (UScalar.cast .U64 b).val = b.val := by simp
  step as ⟨n, hn⟩
  have hnv : n.val = p.repeats + 1 := by
    rw [← hrepl, hn]; unfold Packet.repeats; omega
  have c1 := count_set (fun p => p.place != .acked) hp (p.lose cause)
  have c2 := count_set Packet.isWaiting hp (p.lose cause)
  have c3 := count_set (fun p => p.place == .inFlight && decide (1 ≤ p.repeats)) hp (p.lose cause)
  have hq : (p.lose cause).place = .waiting (cause == .probe) := rfl
  have hqw : Packet.isWaiting (p.lose cause) = true := rfl
  have hpw : Packet.isWaiting p = false := by simp [Packet.isWaiting, hf]
  have main : ∀ rr : U64, rr.val = dorrc (ps.set i (p.lose cause)) →
      Holds { w with lost := l, repeated := rr, waiting := s1, departures := t,
                     repeats := back { timeouts := a, early := b } } k base (ps.set i (p.lose cause)) := by
    intro rr hrr
    apply h.set (w' := { w with lost := l, repeated := rr, waiting := s1, departures := t,
                                repeats := back { timeouts := a, early := b } }) hp _ rfl rfl
    · show (back _).length = _; rw [hback, Slice.set_length]
    · exact htr
    · intro j
      show leaf t k j = _
      rw [hleaf, hpl, not_in_flight_val]; rfl
    · rfl
    · exact h.openInv
    · intro y _ _
      split
      · subst y; rw [h.openBit i p hp, hf]; rfl
      · rfl
    · exact s1l
    · exact s1i
    · intro y c d
      show bit s1 y = _
      rw [s1b y c d, hpsn, hqw]
    · intro j hj
      show (back _).val[j]? = _
      rw [hback, slice_set_getElem? _ _ _ _ hplen, ite_eq_right (by omega)]
    · intro _
      refine ⟨{ timeouts := a, early := b }, ?_, ha, hb⟩
      show (back _).val[_]? = _
      rw [hback, slice_set_getElem? _ _ _ _ hplen, ite_eq_left (by omega)]
    · intro hc; rw [hq] at hc; cases hc
    · intro _; rw [hrepl]; omega
    · show w.unacknowledged.val = _
      rw [h.unacknowledged]
      simp only [hq, hf] at c1
      unfold dorc
      simpa using c1.symm
    · show l.val = _
      rw [hqw, hpw] at c2
      simp at c2
      omega
    · exact hrr
  simp only [hq, hf] at c3
  unfold dorrc at hr main
  split
  case isTrue hgt =>
    have : 1 ≤ p.repeats := by scalar_tac
    simp [this] at c3
    step as ⟨rr, hrr⟩
    exact ⟨hnv, main rr (by omega), by rw [hback, Slice.set_length]⟩
  case isFalse hle =>
    have : ¬ 1 ≤ p.repeats := by scalar_tac
    simp [this] at c3
    simp only [WP.spec_ok]
    exact ⟨hnv, main w.repeated (by omega), by rw [hback, Slice.set_length]⟩

/-! ## Packets are acknowledged -/

def acked (p : Packet) : Packet := { p with place := .acked, rackDueNs := none }

theorem acknowledge_tail_spec {w : FalconWindow} {k base i : Nat} {ps : List Packet} {p : Packet} (h : Holds w k base ps)
    (hp : ps[i]? = some p) (hf : p.place = .inFlight) (psn u : U64) (o wt : Slice U64) (hpsn : psn.val = base + i)
    (hu : u.val + 1 = dorc ps) (hol : o.length = w.open.length) (hoi : RingInv o base (base + ps.length))
    (hob : ∀ y, base ≤ y → y < base + ps.length → bit o y = if y = base + i then false else bit w.open y)
    (hwl : wt.length = w.waiting.length) (hwi : RingInv wt base (base + ps.length))
    (hwb : ∀ y, base ≤ y → y < base + ps.length → bit wt y = if y = base + i then false else bit w.waiting y) (w1 : FalconWindow)
    (hw1 : w1.repeats = w.repeats) :
    (do
      let place ← place_of w1 psn
      let i1 ←
        if w.repeated > 0#u64
        then
          do
          let repeats ← Slice.index_usize w.repeats place
          if repeats.timeouts > 0#u32
          then w.repeated - 1#u64
          else
            if repeats.early > 0#u32
            then w.repeated - 1#u64
            else ok w.repeated
        else ok w.repeated
      let s ← tree_set w.departures place NOT_IN_FLIGHT
      ok (1#u64,
        { w with unacknowledged := u, repeated := i1, «open» := o, waiting := wt, departures := s })) ⦃ r =>
      r.1.val = 1 ∧ Holds r.2 k base (ps.set i (acked p)) ⦄ := by
  obtain ⟨hi, hik, hplt⟩ := index_of h hp
  obtain ⟨r0, hr0, hrt, hre⟩ := h.counts i p hp (by rw [hf]; exact fun hc => by cases hc)
  have hr := h.repeated
  step with place_of_spec (w := w1) (by rw [hw1]; exact h.places) as ⟨pl, hpl⟩
  rw [hpsn] at hpl
  have hplen : pl.val < w.repeats.length := by rw [h.places]; omega
  have hdec : (if p.place == .inFlight && decide (1 ≤ p.repeats) then 1 else 0) ≤ dorrc ps := by
    split
    · exact count_pos _ hp (by assumption)
    · omega
  have c1 := count_set (fun p => p.place != .acked) hp (acked p)
  have c2 := count_set Packet.isWaiting hp (acked p)
  have c3 := count_set (fun p => p.place == .inFlight && decide (1 ≤ p.repeats)) hp (acked p)
  have hq : (acked p).place = .acked := rfl
  have hqw : Packet.isWaiting (acked p) = false := rfl
  have hpw : Packet.isWaiting p = false := by simp [Packet.isWaiting, hf]
  have hrepeated : (if w.repeated > 0#u64
        then
          do
          let repeats ← Slice.index_usize w.repeats pl
          if repeats.timeouts > 0#u32
          then w.repeated - 1#u64
          else
            if repeats.early > 0#u32
            then w.repeated - 1#u64
            else ok w.repeated
        else ok w.repeated) ⦃ r => r.val = dorrc (ps.set i (acked p)) ⦄ := by
    simp only [hf, hq] at c3 hdec
    unfold dorrc at hr hdec ⊢
    have hsum : p.repeats = p.timeouts + p.early := rfl
    split
    case isTrue hpos =>
      have hpos : 0 < w.repeated.val := by scalar_tac
      step as ⟨x, hx⟩
      have hxe : x = r0 := by
        rw [← hpl, List.getElem?_eq_getElem hplen, Option.some.injEq] at hr0
        rw [hx]; exact hr0
      subst hxe
      split
      case isTrue ht =>
        have : 1 ≤ p.repeats := by scalar_tac
        simp [this] at c3
        step as ⟨y, hy⟩
        omega
      case isFalse ht =>
        split
        case isTrue he =>
          have : 1 ≤ p.repeats := by scalar_tac
          simp [this] at c3
          step as ⟨y, hy⟩
          omega
        case isFalse he =>
          have : ¬ 1 ≤ p.repeats := by scalar_tac
          simp [this] at c3
          simp only [WP.spec_ok]
          omega
    case isFalse hz =>
      have hz : w.repeated.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simp at c3
      omega
  apply WP.spec_bind hrepeated
  intro rr hrr
  step with tree_set_spec h.tree pl NOT_IN_FLIGHT (by omega) as ⟨t, htr, hleaf⟩
  refine ⟨rfl, ?_⟩
  apply h.set (w' := { w with unacknowledged := u, repeated := rr, «open» := o, waiting := wt, departures := t }) hp _ rfl rfl rfl htr
  · intro j; rw [hleaf, hpl, not_in_flight_val]; rfl
  · exact hol
  · exact hoi
  · exact hob
  · exact hwl
  · exact hwi
  · exact hwb
  · intro j _; rfl
  · intro hc; exact absurd hq hc
  · intro hc; rw [hq] at hc; cases hc
  · intro hc; rw [hqw] at hc; cases hc
  · show u.val = _
    simp only [hq, hf] at c1
    unfold dorc at hu ⊢
    simp at c1 ⊢
    omega
  · show w.lost.val = _
    rw [hqw, hpw] at c2
    rw [h.lost]
    exact c2.symm
  · exact hrr

theorem acknowledge_spec {w : FalconWindow} {k base i : Nat} {ps : List Packet} {p : Packet} (h : Holds w k base ps)
    (hp : ps[i]? = some p) (psn : U64) (hpsn : psn.val = base + i) :
    acknowledge w psn ⦃ r => r.1.val = (if p.place != .acked then 1 else 0) ∧ Holds r.2 k base (ps.set i (acked p)) ⦄ := by
  unfold acknowledge
  obtain ⟨hi, hik, hplt⟩ := index_of h hp
  have hdorc := h.unacknowledged
  have hlost := h.lost
  have c1 := count_set (fun p => p.place != .acked) hp (acked p)
  have c2 := count_set Packet.isWaiting hp (acked p)
  have c3 := count_set (fun p => p.place == .inFlight && decide (1 ≤ p.repeats)) hp (acked p)
  have hq : (acked p).place = .acked := rfl
  have hqw : Packet.isWaiting (acked p) = false := rfl
  step with ring_clear_bit (x := psn) h.openInv (by omega) (by omega) as ⟨b, o, hb, hol, hoi, hob⟩
  rw [hpsn, h.openBit i p hp] at hb
  rw [hpsn] at hob
  split
  case isFalse hc =>
    have hpa : p.place = .acked := by
      rw [hb] at hc; simpa using hc
    have hpw : Packet.isWaiting p = false := by simp [Packet.isWaiting, hpa]
    simp only [WP.spec_ok]
    refine ⟨by simp [hpa], ?_⟩
    apply h.set (w' := { w with «open» := o }) hp _ rfl rfl rfl h.tree
    · intro j
      split
      · subst j
        rw [h.leafAt i p hp]
        unfold Packet.leaf
        rw [hpa, hq]; rfl
      · rfl
    · exact hol
    · exact hoi
    · exact hob
    · rfl
    · exact h.waitInv
    · intro y _ _
      split
      · subst y; rw [h.waitBit i p hp, hpw]; rfl
      · rfl
    · intro j _; rfl
    · intro hc; exact absurd hq hc
    · intro hc; rw [hq] at hc; cases hc
    · intro hc; rw [hqw] at hc; cases hc
    · show w.unacknowledged.val = _
      rw [hdorc]
      simp only [hq, hpa] at c1
      exact c1.symm
    · show w.lost.val = _
      rw [hqw, hpw] at c2
      rw [hlost]; exact c2.symm
    · show w.repeated.val = _
      rw [h.repeated]
      simp only [hq, hpa] at c3
      exact c3.symm
  case isTrue hc =>
    have hpo : (p.place != .acked) = true := by rw [← hb]; exact hc
    have hpos := count_pos (fun p : Packet => p.place != .acked) hp hpo
    have hud : 1 ≤ w.unacknowledged.val := by rw [hdorc]; exact hpos
    step as ⟨u, hu⟩
    have hu' : u.val + 1 = dorc ps := by omega
    rw [hpo]
    split
    case isTrue hl =>
      step with ring_clear_bit (x := psn) h.waitInv (by omega) (by omega) as ⟨b1, s1, hb1, s1l, s1i, s1b⟩
      rw [hpsn, h.waitBit i p hp] at hb1
      rw [hpsn] at s1b
      split
      case isTrue hc1 =>
        have hpw : Packet.isWaiting p = true := by rw [← hb1]; exact hc1
        have hpn : p.place ≠ .inFlight := by intro hc; simp [Packet.isWaiting, hc] at hpw
        have := count_pos _ hp hpw
        step as ⟨l, hl'⟩
        refine ⟨by simp, ?_⟩
        refine h.set (w' := { w with unacknowledged := u, lost := l, «open» := o, waiting := s1 }) hp (acked p) rfl rfl rfl h.tree
          ?_ hol hoi hob s1l s1i s1b (fun j _ => rfl) (fun hc => absurd hq hc) ?_ ?_ ?_ ?_ ?_
        · intro j
          split
          · subst j
            rw [h.leafAt i p hp]
            unfold Packet.leaf
            rw [hq, ite_eq_right hpn]; rfl
          · rfl
        · intro hc; rw [hq] at hc; cases hc
        · intro hc; rw [hqw] at hc; cases hc
        · show u.val = _
          simp only [hq, hpo] at c1
          unfold dorc at hu' ⊢
          simp at c1 ⊢
          omega
        · show l.val = _
          rw [hqw, hpw] at c2
          simp only [if_true, Bool.false_eq_true, if_false] at c2
          omega
        · show w.repeated.val = _
          rw [h.repeated]
          have : (p.place == .inFlight) = false := by simpa using hpn
          simp only [hq, this] at c3
          exact c3.symm
      case isFalse hc1 =>
        have hpw : Packet.isWaiting p = false := by rw [← hb1]; simpa using hc1
        have hpf : p.place = .inFlight := by
          revert hpw hpo; unfold Packet.isWaiting; cases p.place <;> simp
        exact acknowledge_tail_spec h hp hpf psn u o s1 hpsn hu' hol hoi hob s1l s1i s1b _ rfl
    case isFalse hl =>
      have hl0 : w.lost.val = 0 := by scalar_tac
      have hpw : Packet.isWaiting p = false := by
        by_contra hc
        have := count_pos _ hp (by simpa using hc)
        omega
      have hpf : p.place = .inFlight := by
        revert hpw hpo; unfold Packet.isWaiting; cases p.place <;> simp
      refine acknowledge_tail_spec h hp hpf psn u o w.waiting hpsn hu' hol hoi hob rfl h.waitInv ?_ _ rfl
      intro y _ _
      split
      · subst y; rw [h.waitBit i p hp, hpw]
      · rfl

/-! ### Several packets -/

/-- The packets that `t` picks are acknowledged. -/
def ackWhere (t : Nat → Bool) (ps : List Packet) : List Packet := ps.mapIdx fun n p => if t n then acked p else p

theorem ackWhere_length (t : Nat → Bool) (ps : List Packet) : (ackWhere t ps).length = ps.length := by simp [ackWhere]

theorem ackWhere_getElem? (t : Nat → Bool) (ps : List Packet) (n : Nat) :
    (ackWhere t ps)[n]? = ps[n]?.map fun p => if t n then acked p else p := by simp [ackWhere, List.getElem?_mapIdx]

theorem ackWhere_none {t : Nat → Bool} {ps : List Packet} (h : ∀ n, n < ps.length → t n = false) : ackWhere t ps = ps := by
  apply List.ext_getElem?
  intro n
  rw [ackWhere_getElem?]
  rcases hn : ps[n]? with _ | p
  · rfl
  · simp [h n (List.getElem?_eq_some_iff.mp hn).1]

theorem acked_acked (p : Packet) : acked (acked p) = acked p := rfl

/-- One more packet. -/
theorem ackWhere_set {t t' : Nat → Bool} {ps : List Packet} {i : Nat} {p : Packet} (hp : ps[i]? = some p)
    (ht : ∀ n, t' n = (t n || decide (n = i))) : ackWhere t (ps.set i (acked p)) = ackWhere t' ps := by
  apply List.ext_getElem?
  intro n
  rw [ackWhere_getElem?, ackWhere_getElem?, List.getElem?_set, ht]
  by_cases hn : i = n
  · subst hn
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    simp [hlt, acked_acked]
  · simp [hn, Ne.symm hn]

/-- How many packets are new. -/
theorem dorc_set {ps : List Packet} {i : Nat} {p : Packet} (hp : ps[i]? = some p) :
    dorc (ps.set i (acked p)) + (if p.place != .acked then 1 else 0) = dorc ps := by
  have := count_set (fun p => p.place != .acked) hp (acked p)
  simpa [acked, dorc] using this

theorem acknowledge_below_loop_spec {k base : Nat} (w : FalconWindow) (ps : List Packet) (h : Holds w k base ps) (m : Nat)
    (hm : m ≤ ps.length) (psn count : U64) (hpsn : psn.val = base + m) (hc : count.val + dorc ps < 2 ^ 32) :
    acknowledge_below_loop w psn count ⦃ next u l r o wt d rs n =>
      n.val + dorc (ackWhere (fun n => decide (n < m)) ps) = count.val + dorc ps ∧
      Holds { base := w.base, next := next, unacknowledged := u, lost := l, repeated := r, «open» := o, waiting := wt,
              departures := d, repeats := rs } k base (ackWhere (fun n => decide (n < m)) ps) ⦄ := by
  unfold acknowledge_below_loop
  have hbase := h.baseEq
  split
  case isFalse hle =>
    have : m = 0 := by have : ¬ w.base.val < psn.val := by scalar_tac
                       omega
    subst this
    rw [ackWhere_none (by simp)]
    simp only [WP.spec_ok]
    exact ⟨rfl, h⟩
  case isTrue hgt =>
    have hgt : w.base.val < psn.val := by scalar_tac
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, ps[m]? = some p := ⟨ps[m], List.getElem?_eq_getElem (by omega)⟩
    have hd := dorc_set hp
    step as ⟨psn1, hpsn1⟩
    step with acknowledge_spec h hp psn1 (by omega) as ⟨i, w1, hi, h1⟩
    rw [← hi] at hd
    step as ⟨c1, hc1⟩
    have := acknowledge_below_loop_spec w1 _ h1 m (by rw [List.length_set]; omega) psn1 c1 (by omega) (by omega)
    rw [ackWhere_set hp (t' := fun n => decide (n < m + 1)) (by intro n; rw [Bool.eq_iff_iff]; simp; omega)] at this
    apply WP.spec_mono this
    rintro ⟨next, u, l, r, o, wt, d, rs, n⟩ ⟨h2, h3⟩
    have hb1 : w1.base = w.base := by
      apply UScalar.eq_of_val_eq; rw [h1.baseEq, hbase]
    rw [hb1] at h3
    exact ⟨by omega, h3⟩
termination_by m

/-- The first packets go, when all of them are acknowledged. -/
theorem Holds.drop {w : FalconWindow} {k base m : Nat} {ps : List Packet} (h : Holds w k base ps) (hm : m ≤ ps.length)
    (ha : ∀ (i : Nat) (p : Packet), i < m → ps[i]? = some p → p.place = .acked) (b : U64) (hb : b.val = base + m) :
    Holds { w with base := b } k (base + m) (ps.drop m) := by
  have hl : (ps.drop m).length = ps.length - m := List.length_drop
  have hg : ∀ (i : Nat), (ps.drop m)[i]? = ps[m + i]? := fun i => List.getElem?_drop
  have hsum : base + m + (ps.drop m).length = base + ps.length := by omega
  have hadd : ∀ i, base + m + i = base + (m + i) := fun i => Nat.add_assoc _ _ _
  have hget : ∀ {i}, i < m → ∃ p, ps[i]? = some p := fun hi => ⟨ps[_]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hcount : ∀ f : Packet → Bool, (∀ p : Packet, p.place = .acked → f p = false) → (ps.drop m).countP f = ps.countP f := by
    intro f hf
    conv => rhs; rw [← List.take_append_drop m ps, List.countP_append]
    have : (ps.take m).countP f = 0 := by
      rw [List.countP_eq_zero]
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      rw [List.getElem?_take] at hi
      split at hi
      case isTrue hlt => simp [hf p (ha i p hlt hi)]
      case isFalse => cases hi
    omega
  constructor
  case small => exact h.small
  case places => exact h.places
  case tree => exact h.tree
  case baseEq => exact hb
  case nextEq => show w.next.val = _; rw [hsum]; exact h.nextEq
  case fits => rw [hl]; have := h.fits; omega
  case bound => rw [hsum]; exact h.bound
  case openLen => exact h.openLen
  case waitLen => exact h.waitLen
  case openInv =>
    rw [hsum]
    refine ring_raise h.openInv (by omega) (by omega) (fun y h1 h2 => ?_)
    obtain ⟨p, hp⟩ := hget (i := y - base) (by omega)
    have := h.openBit _ p hp
    rw [ha _ p (by omega) hp, show base + (y - base) = y by omega] at this
    exact this
  case waitInv =>
    rw [hsum]
    refine ring_raise h.waitInv (by omega) (by omega) (fun y h1 h2 => ?_)
    obtain ⟨p, hp⟩ := hget (i := y - base) (by omega)
    have := h.waitBit _ p hp
    rw [show base + (y - base) = y by omega] at this
    rw [show bit w.waiting y = _ from this]
    simp [Packet.isWaiting, ha _ p (by omega) hp]
  case openBit => intro i p hp; rw [hg] at hp; rw [hadd]; exact h.openBit _ p hp
  case waitBit => intro i p hp; rw [hg] at hp; rw [hadd]; exact h.waitBit _ p hp
  case leafAt => intro i p hp; rw [hg] at hp; rw [hadd]; exact h.leafAt _ p hp
  case leafOut =>
    intro j hj ho
    by_cases hc : ∀ i, i < ps.length → (base + i) % 2 ^ k ≠ j
    · exact h.leafOut j hj hc
    · push_neg at hc
      obtain ⟨i, hi, he⟩ := hc
      have him : i < m := by
        by_contra hge
        have := ho (i - m) (by omega)
        rw [hadd, show m + (i - m) = i by omega] at this
        exact this he
      obtain ⟨p, hp⟩ := hget him
      show leaf w.departures k j = _
      rw [← he, h.leafAt i p hp]
      unfold Packet.leaf
      rw [ha i p him hp]; rfl
  case time => intro i p hp; rw [hg] at hp; exact h.time _ p hp
  case counts => intro i p hp; rw [hg] at hp; rw [hadd]; exact h.counts _ p hp
  case waited => intro i p hp; rw [hg] at hp; exact h.waited _ p hp
  case unacknowledged => show w.unacknowledged.val = _; rw [h.unacknowledged]; exact (hcount _ (by simp +contextual)).symm
  case lost => show w.lost.val = _; rw [h.lost]; exact (hcount _ (by simp +contextual [Packet.isWaiting])).symm
  case repeated => show w.repeated.val = _; rw [h.repeated]; exact (hcount _ (by simp +contextual)).symm

theorem ackWhere_drop {ps : List Packet} {m : Nat} : (ackWhere (fun n => decide (n < m)) ps).drop m = ps.drop m := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_drop, List.getElem?_drop, ackWhere_getElem?]
  have : ¬ m + n < m := by omega
  simp [this]

theorem acknowledge_below_spec {k base : Nat} (w : FalconWindow) (ps : List Packet) (h : Holds w k base ps) (m : Nat)
    (hm : m ≤ ps.length) (b : U64) (hb : b.val = base + m) :
    acknowledge_below w b ⦃ r => r.1.val + dorc (ps.drop m) = dorc ps ∧ Holds r.2 k (base + m) (ps.drop m) ⦄ := by
  unfold acknowledge_below
  have hlen := dorc_le ps
  have hf := h.fits
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  apply WP.spec_bind (acknowledge_below_loop_spec w ps h m hm b 0#u64 hb (by
    have : (0#u64).val = 0 := rfl
    omega))
  rintro ⟨next, u, l, r, o, wt, d, rs, n⟩ ⟨h1, h2⟩
  have h3 := h2.drop (m := m) (by rw [ackWhere_length]; exact hm) (by
    intro i p hi hp
    rw [ackWhere_getElem?] at hp
    rcases hq : ps[i]? with _ | q
    · rw [hq] at hp; cases hp
    · rw [hq] at hp; simp [hi] at hp; rw [← hp]; rfl) b hb
  rw [ackWhere_drop] at h3
  have hd : dorc (ackWhere (fun n => decide (n < m)) ps) = dorc (ps.drop m) := by
    have := h2.unacknowledged
    have := h3.unacknowledged
    simp_all
  have h0 : (0#u64).val = 0 := rfl
  change ok (n, ({ base := b, next := next, unacknowledged := u, lost := l, repeated := r, «open» := o, waiting := wt,
                   departures := d, repeats := rs } : FalconWindow)) ⦃ _ ⦄
  rw [WP.spec_ok]
  exact ⟨by show n.val + _ = _; omega, h3⟩

/-! ### The bits of a bitmap -/

theorem lowest_bit_clear {x n : Nat} (h1 : ∀ j < n, x.testBit j = false) (h2 : x.testBit n = true) (j : Nat) :
    (x &&& (x - 1)).testBit j = (x.testBit j && decide (j ≠ n)) := by
  induction n generalizing x j with
  | zero =>
    have hodd : x % 2 = 1 := by simpa [Nat.testBit_zero] using h2
    cases j with
    | zero => simp [Nat.testBit_and, Nat.testBit_zero]; omega
    | succ j =>
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega]
      simp
  | succ n ih =>
    have heven : x % 2 = 0 := by
      have := h1 0 (by omega)
      simp [Nat.testBit_zero] at this; omega
    have hx : x ≠ 0 := by rintro rfl; simp at h2
    cases j with
    | zero => simp [Nat.testBit_and, Nat.testBit_zero, heven]
    | succ j =>
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (x - 1) / 2 = x / 2 - 1 by omega, ← Nat.testBit_and,
        ih (fun j hj => by rw [← Nat.testBit_succ]; exact h1 _ (by omega)) (by rw [← Nat.testBit_succ]; exact h2)]
      simp

theorem testBit_bitAt (n k : Nat) : n.testBit k = bitAt n k := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  unfold bitAt
  have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h]

theorem acknowledge_bits_loop_spec {k base off : Nat} (w : FalconWindow) (ps : List Packet) (h : Holds w k base ps)
    (start new count : U64) (hs : start.val = base + off) (hin : ∀ j, new.val.testBit j = true → off + j < ps.length)
    (hc : count.val + dorc ps < 2 ^ 32) :
    acknowledge_bits_loop w start new count ⦃ r =>
      r.1.val + dorc (ackWhere (fun n => decide (off ≤ n) && new.val.testBit (n - off)) ps) = count.val + dorc ps ∧
      Holds r.2 k base (ackWhere (fun n => decide (off ≤ n) && new.val.testBit (n - off)) ps) ⦄ := by
  unfold acknowledge_bits_loop
  split
  case isFalse hz =>
    have hz : new.val = 0 := by simpa using hz
    rw [ackWhere_none (by simp [hz])]
    simp only [WP.spec_ok]
    exact ⟨by simp, h⟩
  case isTrue hnz =>
    have hnz : new.val ≠ 0 := by simpa using hnz
    obtain ⟨n, hn, n1, n2, n3, n4⟩ := ctz64_spec new
    have hn64 : n.val < 64 := by
      have : n.val ≠ 64 := fun hc => hnz (n4.mp hc)
      omega
    have hbn : new.val.testBit n.val = true := by rw [testBit_bitAt]; exact n3 hn64
    have hlow : ∀ j < n.val, new.val.testBit j = false := fun j hj => by rw [testBit_bitAt]; exact n2 j hj
    have hidx := hin _ hbn
    obtain ⟨p, hp⟩ : ∃ p, ps[off + n.val]? = some p := ⟨ps[off + n.val], List.getElem?_eq_getElem hidx⟩
    have hd := dorc_set hp
    have hbd := h.bound
    rw [hn]
    simp only [bind_ok, lift]
    have hcast : (UScalar.cast .U64 n).val = n.val := by simp
    step as ⟨x, hx⟩
    step with acknowledge_spec h hp x (by omega) as ⟨i, w1, hi, h1⟩
    rw [← hi] at hd
    step as ⟨c1, hc1⟩
    step as ⟨y, hy⟩
    have hyv : (new &&& y).val = new.val &&& (new.val - 1) := by
      rw [UScalar.val_and, show y.val = new.val - 1 by omega]
    have hclear : ∀ j, (new &&& y).val.testBit j = (new.val.testBit j && decide (j ≠ n.val)) := by
      intro j; rw [hyv]; exact lowest_bit_clear hlow hbn j
    have hlt : (new &&& y).val < new.val := by
      rw [hyv]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    have := acknowledge_bits_loop_spec w1 _ h1 start (new &&& y) c1 hs
      (by intro j hj; rw [hclear] at hj; rw [List.length_set]; exact hin j (by simp at hj; exact hj.1)) (by omega)
    rw [ackWhere_set hp (t' := fun m => decide (off ≤ m) && new.val.testBit (m - off)) (by
      intro m
      rw [hclear]
      by_cases hm : m = off + n.val
      · subst hm; simp [hbn]
      · by_cases ho : off ≤ m
        · have : m - off ≠ n.val := by omega
          simp [this, hm]
        · simp [ho, hm])] at this
    apply WP.spec_mono this
    rintro r ⟨h2, h3⟩
    exact ⟨by omega, h3⟩
termination_by new.val

/-! ### Timers of packets are not in the window -/

def bare (p : Packet) : Packet := { p with rackDueNs := none }

theorem Holds.congr {w : FalconWindow} {k base : Nat} {ps qs : List Packet} (h : Holds w k base ps)
    (he : qs.map bare = ps.map bare) : Holds w k base qs := by
  have hlen : qs.length = ps.length := by simpa using congrArg List.length he
  have hget : ∀ {i : Nat} {q : Packet}, qs[i]? = some q → ∃ p, ps[i]? = some p ∧ bare q = bare p := by
    intro i q hq
    have h1 := congrArg (·[i]?) he
    simp only [List.getElem?_map, hq, Option.map_some] at h1
    rcases hp : ps[i]? with _ | p
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; exact ⟨p, rfl, by simpa using h1⟩
  have hcount : ∀ f : Packet → Bool, (∀ p, f (bare p) = f p) → qs.countP f = ps.countP f := by
    intro f hf
    have h1 := congrArg (List.countP f) he
    rw [List.countP_map, List.countP_map] at h1
    have : f ∘ bare = f := funext hf
    rwa [this] at h1
  have hplace : ∀ {p q : Packet}, bare q = bare p →
      q.place = p.place ∧ q.sentNs = p.sentNs ∧ q.timeouts = p.timeouts ∧ q.early = p.early := by
    intro p q hb
    simp only [bare, Packet.mk.injEq] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
  constructor
  case small => exact h.small
  case places => exact h.places
  case tree => exact h.tree
  case baseEq => exact h.baseEq
  case nextEq => rw [hlen]; exact h.nextEq
  case fits => rw [hlen]; exact h.fits
  case bound => rw [hlen]; exact h.bound
  case openLen => exact h.openLen
  case waitLen => exact h.waitLen
  case openInv => rw [hlen]; exact h.openInv
  case waitInv => rw [hlen]; exact h.waitInv
  case openBit =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    rw [h.openBit i p hp, (hplace hb).1]
  case waitBit =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    rw [h.waitBit i p hp]; unfold Packet.isWaiting; rw [(hplace hb).1]
  case leafAt =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    rw [h.leafAt i p hp]; unfold Packet.leaf; rw [(hplace hb).1, (hplace hb).2.1]
  case leafOut => intro j hj ho; exact h.leafOut j hj (by rw [hlen] at ho; exact ho)
  case time =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    rw [(hplace hb).1, (hplace hb).2.1]; exact h.time i p hp
  case counts =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    rw [(hplace hb).1, (hplace hb).2.2.1, (hplace hb).2.2.2]; exact h.counts i p hp
  case waited =>
    intro i q hq; obtain ⟨p, hp, hb⟩ := hget hq
    unfold Packet.isWaiting Packet.repeats
    rw [(hplace hb).1, (hplace hb).2.2.1, (hplace hb).2.2.2]; exact h.waited i p hp
  case unacknowledged => rw [h.unacknowledged]; exact (hcount _ (fun _ => rfl)).symm
  case lost => rw [h.lost]; exact (hcount _ (fun _ => rfl)).symm
  case repeated => rw [h.repeated]; exact (hcount _ (fun _ => rfl)).symm

/-- To acknowledge an acknowledged packet changes only its timer. -/
theorem ackWhere_bare {t t' : Nat → Bool} {ps : List Packet}
    (h : ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place ≠ .acked → t i = t' i) :
    (ackWhere t ps).map bare = (ackWhere t' ps).map bare := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map, List.getElem?_map, ackWhere_getElem?, ackWhere_getElem?]
  rcases hp : ps[n]? with _ | p
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    by_cases ha : p.place = .acked
    · have : bare (acked p) = bare p := by unfold bare acked; rw [← ha]
      split <;> split <;> simp [this]
    · rw [h n p hp ha]

theorem acknowledge_bits_spec {k base off : Nat} (w : FalconWindow) (ps : List Packet) (h : Holds w k base ps) (start bits : U64)
    (hs : start.val = base + off)
    (hin : ∀ j, bits.val.testBit j = true → off + j < ps.length) :
    acknowledge_bits w start bits ⦃ r =>
      r.1.val + dorc (ackWhere (fun n => decide (off ≤ n) && bits.val.testBit (n - off)) ps) = dorc ps ∧
      Holds r.2 k base (ackWhere (fun n => decide (off ≤ n) && bits.val.testBit (n - off)) ps) ⦄ := by
  unfold acknowledge_bits
  have hf := h.fits
  have hrr := ring_room h
  have hdl := dorc_le ps
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  obtain ⟨m, hm, hmv⟩ := ring_extract_sack_refines w.open start w.next h.openInv (by omega) (by rw [h.nextEq]; omega)
  rw [hm]
  simp only [bind_ok, lift]
  have hbit : ∀ j, (bits &&& m).val.testBit j =
      (bits.val.testBit j && (decide (off + j < ps.length) && bit w.open (base + (off + j)))) := by
    intro j
    rw [UScalar.val_and, Nat.testBit_and]
    by_cases hj : j < 64
    · congr 1
      have := encodeSackBits_bit (sliceSet w.open base (base + ps.length)) start.val w.next.val j hj
      rw [← hmv, hs, h.nextEq] at this
      rw [testBit_bitAt]
      unfold bitAt
      rw [this]
      by_cases hl : off + j < ps.length
      · rw [Nat.add_assoc base off j, mem_bit h.openInv (by omega) (by omega)]
        simp [hl]
      · simp [hl]; omega
    · have : bits.val.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have := bits.hBounds
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by simpa using (by omega : 64 ≤ j)))
      simp [this]
  have := acknowledge_bits_loop_spec w ps h start (bits &&& m) 0#u64 hs (by
    intro j hj; rw [hbit] at hj; simp at hj; exact hj.2.1) (by
    have : (0#u64).val = 0 := rfl
    omega)
  have he : (ackWhere (fun n => decide (off ≤ n) && bits.val.testBit (n - off)) ps).map bare =
      (ackWhere (fun n => decide (off ≤ n) && (bits &&& m).val.testBit (n - off)) ps).map bare := by
    apply ackWhere_bare
    intro i p hp ha
    have hi := (List.getElem?_eq_some_iff.mp hp).1
    by_cases ho : off ≤ i
    · rw [hbit, show off + (i - off) = i by omega, h.openBit i p hp]
      have : (p.place != .acked) = true := by simpa using ha
      simp [hi, this]
    · simp [ho]
  apply WP.spec_mono this
  rintro r ⟨h1, h2⟩
  have h3 := h2.congr he
  refine ⟨?_, h3⟩
  rw [← h3.unacknowledged, h2.unacknowledged, h1]; simp

/-! ## Questions to the window -/

theorem lowestWaiting_none {base : Nat} {ps : List Packet} (h : ∀ p ∈ ps, Packet.isWaiting p = false) :
    lowestWaiting base ps = none := by
  induction ps generalizing base with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p (by simp)
    unfold lowestWaiting
    unfold Packet.isWaiting at hp
    split
    · simp_all
    · exact ih (fun q hq => h q (by simp [hq]))

theorem lowestWaiting_some {base i : Nat} {ps : List Packet} {p : Packet} {probe : Bool} (hp : ps[i]? = some p)
    (hw : p.place = .waiting probe) (hl : ∀ j < i, ∀ q, ps[j]? = some q → Packet.isWaiting q = false) :
    lowestWaiting base ps = some (base + i, probe) := by
  induction ps generalizing base i with
  | nil => simp at hp
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      unfold lowestWaiting; rw [hw]; rfl
    | succ i =>
      have ha := hl 0 (by omega) a (by simp)
      unfold lowestWaiting
      unfold Packet.isWaiting at ha
      split
      · simp_all
      · rw [ih (i := i) (by simpa using hp) (fun j hj q hq => hl (j + 1) (by omega) q (by simpa using hq))]
        congr 2; omega

theorem lowest_waiting_spec {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) :
    lowest_waiting w ⦃ r => r.map (·.val) = (lowestWaiting base ps).map (·.1) ⦄ := by
  unfold lowest_waiting
  have hl := h.lost
  split
  case isTrue hz =>
    have hz : w.lost.val = 0 := by rw [hz]; rfl
    simp only [WP.spec_ok]
    rw [lowestWaiting_none]
    · rfl
    · intro p hp
      have := List.countP_eq_zero.mp (show ps.countP Packet.isWaiting = 0 by omega) p hp
      simpa using this
  case isFalse hnz =>
    obtain ⟨r, hr, hrs⟩ := ring_find_first_set_refines w.waiting w.base w.next h.waitInv (by rw [h.baseEq])
      (by rw [h.nextEq])
    rw [hr]
    simp only [WP.spec_ok]
    rw [h.baseEq, h.nextEq] at hrs
    cases r with
    | none =>
      dsimp only at hrs
      rw [lowestWaiting_none]
      · rfl
      · intro p hp
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
        have hil := (List.getElem?_eq_some_iff.mp hi).1
        have := hrs (base + i) (by omega) (by omega)
        rwa [mem_bit h.waitInv (by omega) (by omega), h.waitBit i p hi] at this
    | some x =>
      dsimp only at hrs
      obtain ⟨x1, x2, x3, x4⟩ := hrs
      obtain ⟨p, hp⟩ : ∃ p, ps[x.val - base]? = some p :=
        ⟨ps[x.val - base], List.getElem?_eq_getElem (by omega)⟩
      have hx : base + (x.val - base) = x.val := by omega
      rw [mem_bit h.waitInv x1 x2, ← hx, h.waitBit _ p hp] at x3
      obtain ⟨probe, hprobe⟩ : ∃ probe, p.place = .waiting probe := by
        revert x3; unfold Packet.isWaiting; cases p.place <;> simp
      rw [lowestWaiting_some hp hprobe]
      · simp [hx]
      · intro j hj q hq
        have := x4 (base + j) (by omega) (by omega)
        rwa [mem_bit h.waitInv (by omega) (by omega), h.waitBit j q hq] at this

/-- The packet with this PSN is in flight and left at `bound` or before. -/
def Left (base : Nat) (ps : List Packet) (bound x : Nat) : Prop :=
  ∃ p, ps[x - base]? = some p ∧ p.place = .inFlight ∧ p.sentNs ≤ bound

theorem leaf_left {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) {bound x : Nat}
    (hb : bound < never) (h1 : base ≤ x) (h2 : x < base + 2 ^ k) :
    leaf w.departures k (x % 2 ^ k) ≤ bound ↔ Left base ps bound x := by
  have hx : base + (x - base) = x := by omega
  by_cases hl : x - base < ps.length
  · obtain ⟨p, hp⟩ : ∃ p, ps[x - base]? = some p := ⟨ps[x - base], List.getElem?_eq_getElem hl⟩
    have := h.leafAt _ p hp
    rw [hx] at this
    rw [this]
    unfold Packet.leaf Left
    rw [hp]
    by_cases hf : p.place = .inFlight
    · simp [hf]
    · simp only [hf, if_false, Option.some.injEq]
      constructor
      · intro hc; omega
      · rintro ⟨q, rfl, hq, _⟩; exact absurd hq hf
  · have := h.leafOut (x % 2 ^ k) (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by
      intro i hi he
      rw [← hx] at he
      have := h.fits
      have := place_inj (by omega) (by omega) he
      omega)
    rw [this]
    unfold Left
    rw [List.getElem?_eq_none (by omega)]
    simp; exact hb

theorem next_departed_spec {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) (a limit bound : U64)
    (hb : bound.val < never) (ha : base ≤ a.val) :
    next_departed w a limit bound ⦃ r =>
      match r with
      | some x => a.val ≤ x.val ∧ x.val < limit.val ∧ x.val < base + ps.length ∧ Left base ps bound.val x.val ∧
          ∀ y, a.val ≤ y → y < x.val → ¬ Left base ps bound.val y
      | none => ∀ y, a.val ≤ y → y < limit.val → ¬ Left base ps bound.val y ⦄ := by
  unfold next_departed
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have hf := h.fits
  have hbd := h.bound
  have hne := h.nextEq
  have hin : ∀ {y}, Left base ps bound.val y → y - base < ps.length := by
    rintro y ⟨p, hp, _⟩; exact (List.getElem?_eq_some_iff.mp hp).1
  split
  case isTrue hc =>
    have hc : limit.val ≤ a.val := by scalar_tac
    simp only [WP.spec_ok]; intro y h1 h2; omega
  case isFalse hc =>
    split
    case isTrue hc2 =>
      have hc2 : w.next.val ≤ a.val := by scalar_tac
      simp only [WP.spec_ok]; intro y h1 h2 h3; have := hin h3; omega
    case isFalse hc2 =>
      have hc2 : a.val < w.next.val := by scalar_tac
      step with place_of_spec h.places as ⟨pl, hpl⟩
      have hpl' : pl.val < 2 ^ k := by rw [hpl]; exact Nat.mod_lt _ hpk
      step with tree_first_spec h.tree pl bound hpl' as ⟨found, hfound⟩
      have hlen : (Slice.len w.repeats).val = 2 ^ k := by rw [Slice.len_val, h.places]
      -- Where the packets at and after `a` have their places.
      have hdiv := Nat.div_add_mod a.val (2 ^ k)
      rw [← hpl] at hdiv
      have near : ∀ j, pl.val ≤ j → j < 2 ^ k → (a.val + (j - pl.val)) % 2 ^ k = j := by
        intro j h1 h2
        rw [show a.val + (j - pl.val) = j + 2 ^ k * (a.val / 2 ^ k) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      have far : ∀ j, j < 2 ^ k → (a.val + (2 ^ k - pl.val) + j) % 2 ^ k = j := by
        intro j h2
        rw [show a.val + (2 ^ k - pl.val) + j = j + 2 ^ k * (a.val / 2 ^ k + 1) by rw [Nat.mul_add]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      have hpsn : (if found < Slice.len w.repeats then do
            let i ← found - pl
            let i1 ← lift (UScalar.cast .U64 i)
            a + i1
          else do
            let i ← Slice.len w.repeats - pl
            let i1 ← lift (UScalar.cast .U64 i)
            let i2 ← a + i1
            let i3 ← tree_first w.departures 0#usize bound
            let i4 ← lift (UScalar.cast .U64 i3)
            i2 + i4) ⦃ x => a.val ≤ x.val ∧ (∀ y, a.val ≤ y → y < x.val → y < base + ps.length → ¬ Left base ps bound.val y) ∧
              (x.val < base + ps.length → Left base ps bound.val x.val) ⦄ := by
        split
        case isTrue hlt =>
          have hlt : found.val < 2 ^ k := by rw [← hlen]; scalar_tac
          rcases hfound with ⟨f1, _⟩ | ⟨f1, f2, f3, f4⟩
          · omega
          simp only [lift, bind_ok]
          step as ⟨i, hi⟩
          have ci : (UScalar.cast .U64 i).val = i.val := by
            rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
          step as ⟨x, hx⟩
          have hxv : x.val = a.val + (found.val - pl.val) := by omega
          refine ⟨by omega, fun y h1 h2 h3 h4 => ?_, fun h3 => ?_⟩
          · have h5 := f4 (pl.val + (y - a.val)) (by omega) (by omega)
            have h6 := near (pl.val + (y - a.val)) (by omega) (by omega)
            rw [show a.val + (pl.val + (y - a.val) - pl.val) = y by omega] at h6
            rw [← h6] at h5
            have := (leaf_left h hb (by omega) (by omega)).mpr h4
            omega
          · rw [hxv]
            rw [← near found.val f2 hlt] at f3
            exact (leaf_left h hb (by omega) (by omega)).mp f3
        case isFalse hge =>
          have hge : 2 ^ k ≤ found.val := by rw [← hlen]; scalar_tac
          rcases hfound with ⟨f1, f2⟩ | ⟨f1, _⟩
          swap
          · omega
          simp only [lift, bind_ok]
          step as ⟨i, hi⟩
          have ci : (UScalar.cast .U64 i).val = i.val := by
            rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
          step as ⟨x, hx⟩
          step with tree_first_spec h.tree 0#usize bound (by simpa using hpk) as ⟨g, hg⟩
          have hgle : g.val ≤ 2 ^ k := by rcases hg with ⟨g1, _⟩ | ⟨g1, _⟩ <;> omega
          have cg : (UScalar.cast .U64 g).val = g.val := by
            rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
          step as ⟨z, hz⟩
          have hzv : z.val = a.val + (2 ^ k - pl.val) + g.val := by omega
          have hg4 : ∀ j, j < g.val → bound.val < leaf w.departures k j := by
            intro j hj
            rcases hg with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩
            · exact g2 j (by simp) (by omega)
            · exact g4 j (by simp) hj
          refine ⟨by omega, fun y h1 h2 h3 h4 => ?_, fun h3 => ?_⟩
          · have h7 := (leaf_left h hb (by omega) (by omega)).mpr h4
            by_cases hy : y < a.val + (2 ^ k - pl.val)
            · have h5 := f2 (pl.val + (y - a.val)) (by omega) (by omega)
              have h6 := near (pl.val + (y - a.val)) (by omega) (by omega)
              rw [show a.val + (pl.val + (y - a.val) - pl.val) = y by omega] at h6
              rw [← h6] at h5
              omega
            · have h5 := hg4 (y - (a.val + (2 ^ k - pl.val))) (by omega)
              have h6 := far (y - (a.val + (2 ^ k - pl.val))) (by omega)
              rw [show a.val + (2 ^ k - pl.val) + (y - (a.val + (2 ^ k - pl.val))) = y by omega] at h6
              rw [← h6] at h5
              omega
          · rcases hg with ⟨g1, _⟩ | ⟨g1, _, g3, _⟩
            · omega
            · rw [hzv]
              rw [← far g.val g1] at g3
              exact (leaf_left h hb (by omega) (by omega)).mp g3
      apply WP.spec_bind hpsn
      rintro x ⟨x1, x2, x3⟩
      split
      case isTrue c1 =>
        have c1 : x.val < limit.val := by scalar_tac
        split
        case isTrue c2 =>
          have c2 : x.val < base + ps.length := by rw [← hne]; scalar_tac
          simp only [WP.spec_ok]
          exact ⟨x1, c1, c2, x3 c2, fun y h1 h2 => x2 y h1 h2 (by omega)⟩
        case isFalse c2 =>
          have c2 : w.next.val ≤ x.val := by scalar_tac
          simp only [WP.spec_ok]
          intro y h1 h2 h3
          have := hin h3
          exact x2 y h1 (by omega) (by omega) h3
      case isFalse c1 =>
        have c1 : limit.val ≤ x.val := by scalar_tac
        simp only [WP.spec_ok]
        intro y h1 h2 h3
        have := hin h3
        exact x2 y h1 (by omega) (by omega) h3

/-- The least departure among the packets that `f` picks, or `never`. -/
def Earliest (ps : List Packet) (n r : Nat) : Prop :=
  (∀ (i : Nat) (p : Packet), i < n → ps[i]? = some p → p.place = .inFlight → r ≤ p.sentNs) ∧
    (r = never ∨ ∃ (i : Nat) (p : Packet), i < n ∧ ps[i]? = some p ∧ p.place = .inFlight ∧ p.sentNs = r)

theorem leaf_cases {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) {j : Nat} (hj : j < 2 ^ k) :
    leaf w.departures k j = never ∨
      ∃ (i : Nat) (p : Packet), ps[i]? = some p ∧ p.place = .inFlight ∧ (base + i) % 2 ^ k = j ∧ leaf w.departures k j = p.sentNs := by
  by_cases hc : ∀ i, i < ps.length → (base + i) % 2 ^ k ≠ j
  · exact .inl (h.leafOut j hj hc)
  · push_neg at hc
    obtain ⟨i, hi, he⟩ := hc
    have hp : ps[i]? = some ps[i] := List.getElem?_eq_getElem hi
    have := h.leafAt i _ hp
    rw [he] at this
    unfold Packet.leaf at this
    split at this
    · exact .inr ⟨i, _, hp, by assumption, he, this⟩
    · exact .inl this

theorem earliest_departure_spec {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) :
    earliest_departure w ⦃ r => ∀ n, ps.length ≤ n → Earliest ps n r.val ⦄ := by
  unfold earliest_departure
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hlen := h.tree.length
  have h1l : (1#usize).val < w.departures.length := by show 1 < _; omega
  apply WP.spec_mono (Slice.index_usize_spec w.departures 1#usize h1l)
  intro r hr n hnl
  have hn : node w.departures 1 = r.val := node_eq h1l hr
  refine ⟨fun i p _ hp hf => ?_, ?_⟩
  · have h1 := root_le h.tree _ (index_of h hp).2.2
    rw [h.leafAt i p hp, hn] at h1
    unfold Packet.leaf at h1
    rwa [ite_eq_left hf] at h1
  · obtain ⟨j, hj, he⟩ := root_leaf h.tree
    rw [hn] at he
    rcases leaf_cases h hj with h1 | ⟨i, p, hp, hf, _, h1⟩
    · left; rw [← he, h1]
    · exact .inr ⟨i, p, by have := (index_of h hp).1; omega, hp, hf, by rw [← h1, he]⟩

theorem earliest_departure_below_spec {w : FalconWindow} {k base : Nat} {ps : List Packet} (h : Holds w k base ps) (limit : U64)
    (hl : base < limit.val) :
    earliest_departure_below w limit ⦃ r => Earliest ps (limit.val - base) r.val ⦄ := by
  unfold earliest_departure_below
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
  have hf := h.fits
  have hne := h.nextEq
  split
  case isTrue hc =>
    have hc : w.next.val ≤ limit.val := by scalar_tac
    apply WP.spec_mono (earliest_departure_spec h)
    intro r hr
    exact hr _ (by omega)
  case isFalse hc =>
    have hc : limit.val < w.next.val := by scalar_tac
    step with place_of_spec h.places as ⟨a, ha⟩
    step with place_of_spec h.places as ⟨b, hb⟩
    rw [h.baseEq] at ha
    have ha' : a.val < 2 ^ k := by rw [ha]; exact Nat.mod_lt _ hpk
    have hb' : b.val < 2 ^ k := by rw [hb]; exact Nat.mod_lt _ hpk
    have hlen : (Slice.len w.repeats).val = 2 ^ k := by rw [Slice.len_val, h.places]
    have hda := Nat.div_add_mod base (2 ^ k)
    rw [← ha] at hda
    have hplace : ∀ i, i < 2 ^ k → (base + i) % 2 ^ k = if a.val + i < 2 ^ k then a.val + i else a.val + i - 2 ^ k := by
      intro i hi
      split
      · rw [show base + i = a.val + i + 2 ^ k * (base / 2 ^ k) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [show base + i = a.val + i - 2 ^ k + 2 ^ k * (base / 2 ^ k + 1) by rw [Nat.mul_add]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hbv := hplace (limit.val - base) (by omega)
    rw [show base + (limit.val - base) = limit.val by omega, ← hb] at hbv
    -- A range of places that holds exactly the packets below the limit gives their least time.
    have main : ∀ (r : Nat) (S : Nat → Prop), (∀ i, i < 2 ^ k → (S ((base + i) % 2 ^ k) ↔ i < limit.val - base)) →
        (∀ j, S j → j < 2 ^ k → r ≤ leaf w.departures k j) →
        (r = never ∨ ∃ j, S j ∧ j < 2 ^ k ∧ leaf w.departures k j = r) → Earliest ps (limit.val - base) r := by
      intro r S hS h1 h2
      refine ⟨fun i p hi hp hfl => ?_, ?_⟩
      · obtain ⟨_, i2, i3⟩ := index_of h hp
        have := h1 _ ((hS i i2).mpr hi) i3
        rw [h.leafAt i p hp] at this
        unfold Packet.leaf at this
        rwa [ite_eq_left hfl] at this
      · rcases h2 with h2 | ⟨j, hj, hjk, hjr⟩
        · exact .inl h2
        · rcases leaf_cases h hjk with h3 | ⟨i, p, hp, hfl, he, h3⟩
          · left; rw [← hjr, h3]
          · subst he
            exact .inr ⟨i, p, (hS i (index_of h hp).2.1).mp hj, hp, hfl, by rw [← h3, hjr]⟩
    split
    case isTrue hlt =>
      have hlt : a.val < b.val := by scalar_tac
      apply WP.spec_mono (tree_least_spec h.tree a b (by omega) (by omega))
      rintro r ⟨h1, h2⟩
      refine main r.val (fun j => a.val ≤ j ∧ j < b.val) (fun i hi => ?_) (fun j hj _ => h1 j hj.1 hj.2) ?_
      · rw [hplace i hi]; split at hbv <;> split <;> omega
      · rcases h2 with h2 | ⟨j, j1, j2, j3⟩
        · exact .inl h2
        · exact .inr ⟨j, ⟨j1, j2⟩, by omega, j3⟩
    case isFalse hge =>
      have hge : b.val ≤ a.val := by scalar_tac
      step with tree_least_spec h.tree a (Slice.len w.repeats) (by omega) (by omega) as ⟨x, hx1, hx2⟩
      step with tree_least_spec h.tree 0#usize b (by simp) (by omega) as ⟨y, hy1, hy2⟩
      apply WP.spec_mono (least_spec x y)
      intro r hr
      rw [hlen] at hx1 hx2
      refine main r.val (fun j => a.val ≤ j ∨ j < b.val) (fun i hi => ?_) (fun j hj hjk => ?_) ?_
      · rw [hplace i hi]; split at hbv <;> split <;> omega
      · rcases hj with hj | hj
        · have := hx1 j hj hjk; omega
        · have := hy1 j (by simp) hj; omega
      · rcases Nat.le_total x.val y.val with hxy | hxy
        · rcases hx2 with h2 | ⟨j, j1, j2, j3⟩
          · left; unfold never; omega
          · exact .inr ⟨j, .inl j1, j2, by omega⟩
        · rcases hy2 with h2 | ⟨j, j1, j2, j3⟩
          · left; unfold never; omega
          · exact .inr ⟨j, .inr j2, by omega, by omega⟩

/-! ## A new window -/

theorem places_for_loop_spec (packets : U64) (places : Usize) (j : Nat) (hj : places.val = 2 ^ j) (hj10 : j ≤ 10)
    (hp : packets.val ≤ 1024) : places_for_loop packets places ⦃ r => ∃ k, r.val = 2 ^ k ∧ k ≤ 10 ∧ packets.val ≤ 2 ^ k ⦄ := by
  unfold places_for_loop
  have h1024 : 2 ^ j ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hj10
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .U64 places).val = places.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
  split
  case isFalse hge =>
    have hge : packets.val ≤ places.val := by rw [← hc]; scalar_tac
    simp only [WP.spec_ok]
    exact ⟨j, hj, hj10, by omega⟩
  case isTrue hlt =>
    have hlt : places.val < packets.val := by rw [← hc]; scalar_tac
    have hj9 : j < 10 := by
      by_contra hc
      have : j = 10 := by omega
      subst this; omega
    step as ⟨m, hm⟩
    · rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have hm : m.val = 2 ^ 20 := by
      rw [hm]
      have hb : 32 ≤ Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, UScalarTy.numBits, h]
      have : 2 ^ 32 ≤ Usize.size := by
        simp only [Usize.size, UScalar.size]
        exact Nat.pow_le_pow_right (by decide) hb
      exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨p2, hp2⟩
    exact places_for_loop_spec packets p2 (j + 1) (by rw [hp2, hj]; rfl) (by omega) hp
termination_by 10 - j

theorem node_replicate {t : Slice U64} {n : Nat} {v : U64} (h : t.val = List.replicate n v) {i : Nat} (hi : i < n) :
    node t i = v.val := by
  unfold node; rw [h, List.getElem?_replicate]; simp [hi]

theorem bit_zeros {t : Slice U64} {n : Nat} (h : t.val = List.replicate n 0#u64) (w b : Nat) : sliceBit t w b = false := by
  unfold sliceBit wordVal
  rw [h, List.getElem?_replicate]
  split <;> simp [bitAt]

theorem ring_zeros {t : Slice U64} {n : Nat} (h : t.val = List.replicate n 0#u64) (h1 : 1 ≤ n) (h2 : n ≤ 510) : RingInv t 0 0 := by
  have hl : t.length = n := by show t.val.length = n; rw [h, List.length_replicate]
  refine ⟨by omega, by omega, Nat.le_refl _, by omega, fun w _ b _ hb => ?_⟩
  rw [bit_zeros h] at hb; cases hb

theorem new_window_spec (packets : U64) (hp : packets.val ≤ 1024) :
    new_window packets ⦃ w => ∃ k, Holds w k 0 [] ∧ packets.val ≤ 2 ^ k ⦄ := by
  unfold new_window places_for
  step with places_for_loop_spec packets 1#usize 0 rfl (by omega) hp as ⟨P, k, hP, hk, hle⟩
  have hsm : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hk
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨words, hwords⟩
  step with alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 words (by simp) as ⟨v, hv⟩
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok]
  step as ⟨two, htwo⟩
  step with alloc.vec.from_elem_global_spec core.clone.CloneU64 NOT_IN_FLIGHT two (by simp) as ⟨v1, hv1⟩
  step with alloc.vec.from_elem_global_spec FalconRepeats.Insts.CoreCloneClone { timeouts := 0#u32, early := 0#u32 } P (by rfl)
    as ⟨v2, hv2⟩
  refine ⟨k, ?_, hle⟩
  have hw : words.val * 64 = max 64 (2 ^ k) := by
    have hdvd : 64 ≤ 2 ^ k → 2 ^ k % 64 = 0 := by
      intro h
      have h6 : 6 ≤ k := by
        by_contra hc
        have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [show k = 6 + (k - 6) by omega, Nat.pow_add]
      exact Nat.mul_mod_right 64 _
    omega
  have e : v.deref.val = List.replicate words.val 0#u64 := by simpa [alloc.vec.Vec.deref] using hv
  have e1 : v1.deref.val = List.replicate two.val NOT_IN_FLIGHT := by simpa [alloc.vec.Vec.deref] using hv1
  have e2 : v2.deref.val = List.replicate P.val { timeouts := 0#u32, early := 0#u32 } := by simpa [alloc.vec.Vec.deref] using hv2
  have l : v.deref.length = words.val := by show v.deref.val.length = _; rw [e, List.length_replicate]
  have l1 : v1.deref.length = 2 * 2 ^ k := by show v1.deref.val.length = _; rw [e1, List.length_replicate, htwo, hP]
  have l2 : v2.deref.length = 2 ^ k := by show v2.deref.val.length = _; rw [e2, List.length_replicate, hP]
  have hnode : ∀ i, i < 2 * 2 ^ k → node v1.deref i = never := by
    intro i hi
    rw [node_replicate e1 (by omega), not_in_flight_val]
  constructor
  case small => exact hk
  case places => exact l2
  case tree => exact ⟨l1, fun n h1 h2 => by unfold NodeOk; rw [hnode _ (by omega), hnode _ (by omega), hnode _ (by omega)]; rfl⟩
  case baseEq => rfl
  case nextEq => rfl
  case fits => simp
  case bound => simp
  case openLen => show v.deref.length * 64 = _; rw [l, hw]
  case waitLen => rfl
  case openInv => exact ring_zeros e (by omega) (by omega)
  case waitInv => exact ring_zeros e (by omega) (by omega)
  case openBit => intro i p hp; simp at hp
  case waitBit => intro i p hp; simp at hp
  case leafAt => intro i p hp; simp at hp
  case leafOut => intro j hj _; exact hnode _ (by omega)
  case time => intro i p hp; simp at hp
  case counts => intro i p hp; simp at hp
  case waited => intro i p hp; simp at hp
  case unacknowledged => rfl
  case lost => rfl
  case repeated => rfl

end FalconProof
