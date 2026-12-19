import Proof.Pfc.SwitchCapture

/-! The Scalar cuts supply the unmodified FIFO contents and both
ingresses. Check all eight classes, including the disabled ones. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole HostRole Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

def trafficOf (xs : HostRole.Packets) := xs.map (traffic incoming)

private theorem octet (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem counts (s : OrderedSet) : Counts OrderedSet.ops (sets s) (mask s) := by
  apply Holds.counts _ OrderedSet.model
  intro i h
  rcases octet i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sets, class3, mask, Std.HashMap.getD_insert, OrderedSet.ids, BoundedSet.empty]

private theorem checked (link : LinkId) (lane : U32) (size n : U64) (a : Bool)
    (q : List Traffic) (fits : n.val ≤ 100000)
    (level : if a then 1000 < n.val else n.val < 3000)
    (bytes : n.val = waitingBytes q link.val 3) (p : Usize) (h : p.val < 8) :
    let m := Threshold.monitor (meter link lane size n a) p h
    Threshold.Valid m ∧ (m.xoff ≠ 0 → m.occupancy = waitingBytes q link.val p.val) := by
  have choices : p = 0#usize ∨ p = 1#usize ∨ p = 2#usize ∨ p = 3#usize ∨
      p = 4#usize ∨ p = 5#usize ∨ p = 6#usize ∨ p = 7#usize := by
    simpa [UScalar.eq_equiv] using octet p.val h
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact ⟨.inl rfl, fun ne => (ne rfl).elim⟩
  exact ⟨.inr ⟨show 1000 < 3000 by decide, show 3000 ≤ 100000 by decide, fits, level⟩,
    fun _ => bytes⟩

theorem healthy (q : List Traffic) (n : U64) (a : Bool)
    (fits : n.val ≤ 100000) (level : if a then 1000 < n.val else n.val < 3000)
    (one : n.val = waitingBytes q 5 3) (two : 0 = waitingBytes q 7 3) :
    Healthy (meters n a) q := by
  intro link p h m member
  obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp member
  obtain ⟨mem, eq⟩ := lookup_link found
  have same := Option.some.inj eq
  subst link
  simp [meters] at mem
  rcases mem with rfl | rfl
  · exact checked 5#u64 9#u32 1000#u64 n a q fits level one p h
  · exact checked 7#u64 10#u32 0#u64 0#u64 false q (by decide) (by decide) two p h

abbrev Keys := Option (pfc.order.PfcClassOrder (Slice U64))

def initial : pfc.egress.Buffer (Slice U64) := ⟨meters 2000#u64 false, none, 4000#u64⟩
def loaded : pfc.egress.Buffer (Slice U64) := ⟨meters 2000#u64 true, none, 7000#u64⟩
def blocked (ks : Keys) : pfc.egress.Buffer (Slice U64) := ⟨meters 1000#u64 false, ks, 7000#u64⟩

theorem at_pause : BufferView Slice.val initial (trafficOf firstQueue) 12#u64 :=
  ⟨rfl, healthy _ 2000#u64 false (by decide) (by decide) rfl rfl, by simp [IndexAt, Reception.Indexed, initial]⟩

theorem at_resume : BufferView Slice.val loaded (trafficOf drainQueue) 26#u64 :=
  ⟨rfl, healthy _ 2000#u64 true (by decide) (by decide) rfl rfl, by simp [IndexAt, Reception.Indexed, loaded]⟩

/-- Start with the very table the preceding PAUSE installed at
11,064 ns. Push the class-zero arrival at 12,000 ns before
reserving the next TxReady. -/
theorem at_bypass : ∃ ks : Keys, ks.isSome ∧
    BufferView Slice.val (blocked ks) (trafficOf bypassQueue) 32#u64 := by
  obtain ⟨_, _, step, _, _, order, _, _, _, _, _, state, _, built, present, _⟩ := Fifo.pause_applies
  have current : step.cursor = 32#u64 := by
    apply UScalar.eq_of_val_eq
    rw [state.sequence]
    simp [committed, emitted, Step.failure, PfcControl.step, wake, restartPairs, requests,
      issue, Fifo.pause, Input.port, maxWord]
  have valid : IndexAt Slice.val order (trafficOf thirdQueue) 32#u64 := current ▸ built.table
  have room : Space (trafficOf thirdQueue) := by
    change 6 < 2 ^ 63 ∧ 6 < Usize.max
    constructor <;> scalar_tac
  obtain ⟨ks, write, table⟩ := valid.push Storage.bounded_rings room
    (x := traffic incoming (inputB 181#u64)) (p := 0#usize) (by decide) rfl
  refine ⟨ks, ?_, rfl, healthy _ 1000#u64 false (by decide) (by decide) rfl rfl, ?_⟩
  · cases order
    · cases present
    · obtain ⟨_, _, rfl, _⟩ := write
      rfl
  · exact table

end PfcControl.Switch.Witness
