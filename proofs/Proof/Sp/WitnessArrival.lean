import Proof.Sp.Capture
import Proof.Sp.Arrival
import Proof.Sp.Startup
import Proof.Queue.WitnessRole
import Proof.Pfc.SwitchWitnessState

/-! The import at 7000 ns is a low-band FIFO. The first arrival
precedes the whole FIFO and the second follows every existing tie.
The high arrival uses Q1's live monitored step, including its policy. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open PfcControl PfcControl.Switch PfcControl.SwitchRole
open PfcControl.Switch.Witness (inputA inputB held incoming sets mask meters counts healthy trafficOf)
open PfcControl.Reception (OrderedSet)
open Validated.Witness (items enumeration reader)
open QueueRole.Witness (listOps listLine)

def lookupFlow : Lookup (List Entry) :=
  reader fun xs id => (xs.find? (fun x => x.2.id == id)).map (fun x => x.2.flow)
def left := Slice.from (ids initialQueue) (by change 5 ≤ Usize.max; scalar_tac)
def right := Slice.from ([] : List PayloadId) (by simp)
def front := Slice.from [high.2.id] (by simp; scalar_tac)

def initialBuffer : pfc.egress.Buffer (Slice U64) := ⟨meters 0#u64 false, none, 5000#u64⟩

private theorem supplied : Rows lookupFlow initialQueue left right initialQueue ∧
    Rows lookupFlow (high :: initialQueue) front left (high :: initialQueue) := by
  refine ⟨⟨rfl, by change 5 ≤ Usize.max; scalar_tac, ?_⟩,
    ⟨rfl, by change 6 ≤ Usize.max; scalar_tac, ?_⟩⟩ <;> intro x mem <;>
    simp only [initialQueue, List.mem_cons, List.not_mem_nil, or_false] at mem
  · rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def Imported : Prop :=
  validate.sp.ordered items priorities (initialQueue.map waiting) = ok (.Ok ()) ∧
    SpSpec.Represents (level priorities) initialQueue initialQueue

theorem imported : Imported := by
  obtain ⟨result, call, accepts⟩ :=
    startup_refines (xs := initialQueue) priorities (enumeration _)
  have order : SpSpec.Ordered (level priorities) initialQueue := by
    simp [SpSpec.Ordered, initialQueue, level, inputB, Reception.Witness.Fifo.data]
  have yes := accepts.mpr ⟨by simp [priorities], order, fun _ => rfl⟩
  exact ⟨yes ▸ call, (accepts.mp yes).2⟩

def Inserted : Prop :=
  sp.rank lookupFlow firstIn.target priorities high.2.flow left right initialQueue =
    ok (.Ok 0#usize) ∧
  (∃ out b, scalar.queue.arrive Storage.bounded OrderedSet.ops listOps firstIn 0#u64
    high.2 high.1 (some 5#u64) .TailDrop 100#u64 16#u64 initialBuffer
    ⟨some (sets held), some 14#u64, some 72#u64⟩ false 0#u64 (ids initialQueue) (.At 0#usize) =
      ok (.Ok out, b, false, 0#u64, ids (high :: initialQueue)) ∧ out.kept ∧
      BufferView Slice.val b (trafficOf (high :: initialQueue)) 15#u64) ∧
  sp.rank lookupFlow secondIn.target priorities low.2.flow front left (high :: initialQueue) =
    ok (.Ok 6#usize) ∧
  SpSpec.Represents (level priorities) physical history

private theorem accepted {p : Usize} {h : p.val < 8}
    {out : core.result.Result pfc.egress.Admission ExecutionError}
    {b : pfc.egress.Buffer (Slice U64)} {wake : Bool} {drops : U64}
    (cls : p.val = (traffic incoming high).priority)
    (view : AdmissionView Slice.val initialBuffer 15#u64 (trafficOf initialQueue) (mask held)
      (some 14#u64) (some 72#u64) false 0#u64 firstIn (some 5#u64) p h
      (traffic incoming high) (.Ok .Enqueue) (out, b, wake, drops)) :
    ∃ raw, out = .Ok raw ∧ raw.kept ∧ wake = false ∧ drops = 0#u64 := by
  have eq : p = 3#usize := UScalar.eq_of_val_eq cls
  subst p
  let trigger := (traffic incoming high).trigger (EventProof.wire firstIn false)
  let meter := Switch.Witness.meter 5#u64 9#u32 1000#u64 0#u64 false
  let before := Threshold.monitor meter 3#usize (by decide)
  let admitted : Threshold.Arrival :=
    ⟨some .enqueue, Threshold.change trigger before .enqueue (before.occupancy + trigger.bytes)⟩
  have measured : cell initialBuffer.ingresses (some 5#u64) 3#usize (by decide) = some before := by
    have found : lookup initialBuffer.ingresses (some 5#u64) = some meter := by rfl
    rw [cell, found]
    rfl
  have update : Threshold.arrive trigger
      (cell initialBuffer.ingresses (some 5#u64) 3#usize (by decide))
      (Threshold.decision (.Ok .Enqueue)) = .ok admitted := by
    have room : Threshold.overflow before trigger.bytes = false := by
      change (3000 != (0 : Nat) && decide (1000 > (100000 : Nat))) = false
      decide
    rw [measured, Threshold.arrive]
    simp only [Option.any_some, room, Bool.false_eq_true, ite_false]
    rfl
  simp only [AdmissionView,
    ← show trigger = (traffic incoming high).trigger (EventProof.wire firstIn false) from rfl,
    update] at view
  obtain ⟨_, _, _, _, ⟨wakeEq, bill⟩, _⟩ := view
  split at bill
  · obtain ⟨raw, same, paid⟩ := bill
    exact ⟨raw, same, paid.kept, wakeEq, UScalar.eq_of_val_eq paid.dropped⟩
  · rename_i bad
    exact (bad (show 6000 ≤ maxWord ∧ 0 ≤ maxWord by decide)).elim

theorem inserted : Inserted := by
  have pre : BufferView Slice.val initialBuffer (trafficOf initialQueue) 15#u64 :=
    ⟨rfl, healthy _ 0#u64 false (by decide) (by decide) rfl rfl,
      by simp [IndexAt, Reception.Indexed, initialBuffer]⟩
  have room : Space (trafficOf initialQueue) := by
    change 5 < 2 ^ 63 ∧ 5 < Usize.max
    constructor <;> scalar_tac
  have valid : priorities.val ≠ [] := by simp [priorities]
  obtain ⟨i, scan, rank, count, size, p, h, out, b, wake, drops, w, cls, call, view, write⟩ :=
    arrive_monitored (lanes := Storage.bounded) (ctrl := OrderedSet.ops) (hop := incoming)
      (p := high) (e := firstIn) (l := some 5#u64) listLine (ids initialQueue) valid
      supplied.1 imported.2 rfl .TailDrop trivial 100#u64 16#u64 (by rw [U64.max_eq]; decide)
      pre (counts held) Storage.bounded_rings room (some 14#u64) (some 72#u64)
      false 0#u64 rfl rfl (by decide) (by decide) rfl
  have zero : i = 0#usize := UScalar.eq_of_val_eq rank
  have five : count = 5#u64 := UScalar.eq_of_val_eq size
  subst i count
  obtain ⟨raw, same, keep, noWake, noDrops⟩ := accepted cls view
  subst out wake drops
  have buffer := monitored_buffer (p := high) (hop := incoming) rfl view priorities
  rw [keep] at buffer
  simp only [Enqueued, kept, keep, ite_true, id] at write
  have placed : w = ids (high :: initialQueue) := write.1
  subst w
  have rep : SpSpec.Represents (level priorities) (high :: initialQueue)
      (initialQueue ++ [high]) := write.2
  obtain ⟨j, second, pos, _, _⟩ := rank_refines secondIn.target valid supplied.2 rep low
  have six : j = 6#usize := UScalar.eq_of_val_eq pos
  exact ⟨scan, ⟨raw, b, call, keep, buffer⟩, six ▸ second, rep.enqueue low true⟩

end SpProof.Witness
