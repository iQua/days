import Proof.PacketStore.Shipped2

/-! # A live witness: one drop at a slab-tier store

`tests/packet_store_witness.rs` runs `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar and
cuts it just before and just after the first switch drop whose instant changes nothing but the
dropped packet: Scalar's resident packets before the drop (fifty, so the store is a slab) and
after it. The witness builds the shipped store from `new` by entering the packets present
before, applies the shipped `terminal` step to the dropped payload, and shows the store then
holds exactly the packets present after the cut. `CheckPacketStore.lean` compares the live
capture with `captured`. -/

namespace StoreProof.Witness

open Aeneas Aeneas.Std Result RustTime

structure Capture where
  before : List Nat
  after : List Nat
  dropped : Nat
  deriving DecidableEq, Repr

def captured : Capture where
  before := [0, 1, 2, 121, 133, 145, 157, 169, 181, 182, 193, 205, 206, 217, 218, 229, 230, 242, 253, 254, 265, 266, 277, 278, 290, 302, 314, 326, 338, 350, 362, 374, 386, 396, 398, 410, 420, 422, 432, 434, 444, 446, 456, 458, 468, 470, 480, 482, 492, 494]
  after := [0, 1, 2, 121, 133, 145, 157, 169, 181, 182, 193, 205, 206, 217, 218, 229, 230, 242, 253, 254, 265, 266, 277, 278, 290, 302, 314, 326, 338, 350, 362, 374, 386, 396, 398, 410, 420, 432, 434, 444, 446, 456, 458, 468, 470, 480, 482, 492, 494]
  dropped := 422

/-- Entering the captured residents. -/
def entering (l : List Nat) : List Op := l.map fun id => .insert (packet id)

theorem word_val {n : Nat} (h : n < 2 ^ 64) : (word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem keeps_entering (l : List Nat) : ∀ op ∈ entering l, Keeps op := by
  intro op h; simp only [entering, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; trivial

theorem inserts_entering (l : List Nat) : inserts (entering l) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [entering, inserts] at *; exact ih

theorem entering_keys (l : List Nat) (m : StoreSpec.Map scalar.ResidentPacket) (k : Nat) :
    ((specRun (entering l) m).2 k).isSome = true ↔
      (m k).isSome = true ∨ ∃ id ∈ l, (word id).val = k := by
  induction l generalizing m with
  | nil => simp [entering, specRun]
  | cons x l ih =>
    simp only [entering, List.map_cons, specRun, specStep] at ih ⊢
    rw [ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    have key : (packet x).descriptor.id = word x := rfl
    rw [key]
    unfold StoreSpec.Map.put
    by_cases h : k = (word x).val
    · simp only [h, ite_true, Option.isSome_some, true_or, or_true]
    · simp only [h, ite_false]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl h1
        · exact absurd h1.symm h
        · exact Or.inr h1

theorem entering_some (l : List Nat) (m : StoreSpec.Map scalar.ResidentPacket) (k : Nat)
    (r : scalar.ResidentPacket) (h : (specRun (entering l) m).2 k = some r) :
    m k = some r ∨ ∃ id ∈ l, (word id).val = k ∧ r = packet id := by
  induction l generalizing m with
  | nil => exact Or.inl (by simpa [entering, specRun] using h)
  | cons x l ih =>
    simp only [entering, List.map_cons, specRun, specStep] at h
    rcases ih _ h with h1 | ⟨id, hid, hk, hr⟩
    · unfold StoreSpec.Map.put at h1
      by_cases e : k = (packet x).descriptor.id.val
      · rw [ite_eq_left e] at h1; cases h1
        exact Or.inr ⟨x, List.mem_cons_self, e.symm, rfl⟩
      · rw [ite_eq_right e] at h1; exact Or.inl h1
    · exact Or.inr ⟨id, List.mem_cons_of_mem _ hid, hk, hr⟩

/-- The live drop step. -/
theorem live_drop :
    ∃ t0 t1, run shippedStore (entering captured.before) (.Small (alloc.vec.Vec.new _)) =
        ok ((specRun (entering captured.before) StoreSpec.Map.empty).1, t0) ∧
      StoreInv payloadOf t0 ∧
      scalar.residency.terminal shippedStore t0 (word captured.dropped) = ok (.Ok (), t1) ∧
      StoreInv payloadOf t1 ∧
      ∀ k, (storeView t1 k).isSome = true ↔ k ∈ captured.after := by
  have small : ∀ id ∈ captured.before, id < 2 ^ 64 := by decide
  obtain ⟨t0, run0, inv0, view0⟩ := run_spec packet_store_ops shipped_sized (2 ^ 30)
    (fun t _ s => by cases t <;> simp_all [storeRoom, storeSize]) (entering captured.before)
    (.Small (alloc.vec.Vec.new _)) ⟨by simp [Distinct], by simp⟩ (keeps_entering _)
    (by rw [inserts_entering]; simp [storeSize, captured])
  rw [new_store.2] at run0 view0
  have at0 : storeView t0 (word captured.dropped).val = some (packet captured.dropped) := by
    rw [view0]
    have wd : (word captured.dropped).val = captured.dropped := word_val (by decide)
    rw [wd]
    have mem : captured.dropped ∈ captured.before := by decide
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      ((entering_keys captured.before StoreSpec.Map.empty captured.dropped).mpr
        (Or.inr ⟨captured.dropped, mem, wd⟩))
    rw [hr]
    rcases entering_some _ _ _ _ hr with h | ⟨id, hid, hk, rfl⟩
    · simp [StoreSpec.Map.empty] at h
    · rw [word_val (small id hid)] at hk; rw [hk]
  have spec_eq : StoreSpec.drop (specOf storeView t0) (word captured.dropped).val false =
      .ok ((specOf storeView t0).erase (word captured.dropped).val) := by
    have e0 : specOf storeView t0 (word captured.dropped).val =
        some (entryOf (packet captured.dropped)) := by simp [specOf, at0]
    unfold StoreSpec.drop
    rw [e0]
    simp [StoreSpec.settle, QueueSpec.Resident.released, QueueSpec.Resident.drop, entryOf, packet]
  have R := shipped_terminal t0 inv0 0#u64 (word captured.dropped) false
  rw [spec_eq] at R
  obtain ⟨t1, step, inv1, view1⟩ := R
  refine ⟨t0, t1, run0, inv0, step, inv1, fun k => ?_⟩
  have e := congrFun view1 k
  have iso : (storeView t1 k).isSome = ((specOf storeView t1) k).isSome := by
    simp [specOf]
  rw [iso, e]
  unfold StoreSpec.Map.erase
  have wd : (word captured.dropped).val = captured.dropped := word_val (by decide)
  rw [wd]
  have filt : captured.before.filter (· ≠ captured.dropped) = captured.after := by decide
  by_cases hk : k = captured.dropped
  · rw [ite_eq_left hk, hk]
    have : captured.dropped ∉ captured.after := by decide
    simp [this]
  · rw [ite_eq_right hk]
    simp only [specOf, Option.isSome_map, view0]
    rw [entering_keys]
    simp only [StoreSpec.Map.empty, Option.isSome_none, Bool.false_eq_true, false_or]
    rw [← filt]
    constructor
    · rintro ⟨id, hid, hkid⟩
      rw [word_val (small id hid)] at hkid
      subst hkid
      simp [hid, hk]
    · intro hka
      simp only [List.mem_filter, decide_eq_true_eq] at hka
      exact ⟨k, hka.1, word_val (small k hka.1)⟩

end StoreProof.Witness
