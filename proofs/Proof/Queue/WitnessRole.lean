import Proof.Queue.Role
import Proof.Pfc.SwitchWitnessArrival

/-! The PFC switch capture (`tests/pfc_switch_role.rs`, `CheckSwitchRole.lean`)
records a FIFO arrival on a TailDrop queue of capacity 100 holding four
packets. The M10 witness supplied the policy's answer by hand. Here the
queue step with the shipped decision applies to the same captured state,
and that decision is the answer the run produced. -/

namespace QueueRole.Witness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open PfcControl.Switch PfcControl.Switch.Witness PfcControl.SwitchRole
open PfcControl.Reception PfcControl.Reception.Witness
open QueueSpec QueueProof

/-- A list model of the waiting queue. -/
def listOps : scalar.queue.Waiting (List PayloadId) where
  count q := if h : q.length < 2 ^ UScalarTy.U64.numBits then ok (UScalar.ofNatCore q.length h)
    else fail .panic
  append q id := ok (q ++ [id])
  put q i id := ok (q.insertIdx i.val id)

theorem listLine : Line listOps id where
  count q short := by
    have h : q.length < 2 ^ UScalarTy.U64.numBits := by
      rw [UScalarTy.U64_numBits_eq]; rw [U64.max_eq] at short; simp only [id] at short; omega
    exact ⟨_, dite_eq_left h, UScalar.ofNatCore_val_eq h⟩
  append _ _ := ⟨_, rfl, rfl⟩
  put _ _ _ _ := ⟨_, rfl, rfl⟩

def waiting : List PayloadId := firstQueue.map (·.2.id)

/-- The captured arrival's TailDrop decision: four waiting packets below
the capacity of 100, so the packet is enqueued. -/
theorem fifo_decision :
    verdict pauseEvent.target (decision .TailDrop 100#u64 4#u64 initial.bytes crossed.2 0#u64
      pauseEvent 0#u64) = .Ok .Enqueue := by
  rfl

theorem monitored : ∃ count : U64, count.val = 4 ∧
    ∃ p h out b' pending' drops' w', p.val = (traffic incoming crossed).priority ∧
      scalar.queue.arrive Storage.bounded OrderedSet.ops listOps pauseEvent 0#u64 crossed.2
        crossed.1 (some 5#u64) .TailDrop 100#u64 0#u64 initial
        ⟨some (sets BoundedSet.empty), some 14#u64, some 19#u64⟩ false 0#u64 waiting .Tail none =
          ok (out, b', pending', drops', w') ∧
      AdmissionView Slice.val initial 12#u64 (trafficOf firstQueue) (mask BoundedSet.empty)
        (some 14#u64) (some 19#u64) false 0#u64 pauseEvent (some 5#u64) p h
        (traffic incoming crossed) (.Ok .Enqueue) (out, b', pending', drops') ∧
      w' = QueueRole.after .Tail waiting pauseEvent.payload out := by
  have room : Space (trafficOf firstQueue) := by
    change 4 < 2 ^ 63 ∧ 4 < Usize.max
    constructor <;> scalar_tac
  obtain ⟨count, hc, p, h, out, b', pending', drops', w', peq, run, view, after⟩ :=
    arrive_monitored (lanes := Storage.bounded) (ctrl := OrderedSet.ops) (contents := Slice.val)
      (ops := listOps) (values := id) (hop := incoming) (v := crossed) (l := some 5#u64)
      (e := pauseEvent) listLine waiting .TailDrop trivial 100#u64 0#u64 .Tail trivial
      (by rw [U64.max_eq]; decide) at_pause (counts BoundedSet.empty) Storage.bounded_rings room
      (some 14#u64) (some 19#u64) false 0#u64 rfl rfl (by decide) (by decide) rfl
  have four : count = 4#u64 := UScalar.eq_of_val_eq hc
  subst four
  rw [fifo_decision] at view
  exact ⟨4#u64, rfl, p, h, out, b', pending', drops', w', peq, run, view, after⟩

end QueueRole.Witness
