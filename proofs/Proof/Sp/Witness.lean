import Proof.Sp.WitnessArrival
import Proof.Sp.WitnessFeedback
import Proof.Sp.Service
import Proof.Pfc.SwitchWitnessSelect

/-! Exercise the selection and start theorems on the successor of the
two arrivals. The controller still holds class three. A busy packet
finishes, then service bypasses the *higher* priority packet. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open PfcControl PfcControl.Switch PfcControl.SwitchRole
open PfcControl.HostRole (Descriptors)
open PfcControl.Switch.Witness (inputA inputB held incoming sets mask counts trafficOf
  Service keys fetch route fifo blocked healthy)
open PfcControl.Reception (OrderedSet)
open PfcControl.Reception.Witness.Fifo (flow0 flow1)

def exampleService : Service :=
  ⟨physical, by change 7 ≤ Usize.max; scalar_tac, held, ready, 16#u64,
    1#usize, (inputB 1#u64).2, 0#usize, some 7#u64⟩

private theorem descriptors :
    Descriptors PhysicalQueue.read PhysicalQueue.flows exampleService.packets [flow0, flow1]
      (PhysicalQueue.contents exampleService.queue) physical ∧
    (∀ v ∈ physical, route.call_once [flow0, flow1] v.2 = ok (.Ok (v.1, incoming v.1 v.2.kind))) ∧
    (∀ v ∈ physical, 0 < v.2.size_bytes.val) := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro v mem <;>
    simp only [physical, initialQueue, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | decide

private theorem bypass :
    physical.find? (allowed (mask held)) = some (inputB 1#u64) ∧
    skipped (mask held) physical = 1 ∧
    physical.eraseP (allowed (mask held)) = finalQueue := by
  have off : allowed (mask held) high = false := by
    change Pfc.eligible (mask held) 3 = false
    simp [mask, Pfc.eligible, held]
  have on : allowed (mask held) (inputB 1#u64) = true := by
    change Pfc.eligible (mask held) 0 = true
    simp [mask, Pfc.eligible, Std.HashMap.getD_insert]
  simp [physical, initialQueue, finalQueue, skipped, off, on]

def Served : Prop :=
  pfc.egress.claim ready 14#u64 none true = ok (.Ok (), false) ∧
  ∃ hit reads s rest b signals,
    pfc.order.first Storage.bounded PhysicalQueue.ops OrderedSet.ops keys PhysicalQueue.read
      PhysicalQueue.flows ready.target exampleService.queue (sets held) none
      exampleService.packets [flow0, flow1] = ok (.Ok (hit, reads)) ∧
    pfc.order.selected fetch route hit exampleService.packets [flow0, flow1] = ok (.Ok (some s)) ∧
    Winner priorities (mask held) physical history s (inputB 1#u64) ∧ s.position.val = 1 ∧
    pfc.egress.start Storage.bounded PhysicalQueue.ops fifo ready 0#u64 s
      (blocked none) exampleService.queue none () =
      ok (.Ok (1#u64, signals), b, rest, some 1#u64) ∧
    PhysicalQueue.contents rest = ids finalQueue ∧
    SpSpec.Represents (level priorities) finalQueue
      (SpSpec.remaining (level priorities) (allowed (mask held)) history)

theorem served : Served := by
  have rep := inserted.2.2.2
  have pre : BufferView Slice.val (blocked none) (trafficOf physical) 16#u64 :=
    ⟨rfl, healthy _ 1000#u64 false (by decide) (by decide) rfl rfl,
      by simp [IndexAt, Reception.Indexed, blocked]⟩
  obtain ⟨ds, routes, positive⟩ := descriptors
  obtain ⟨hit, reads, out, run, choice, empty, _, picked⟩ :=
    select_refines (hop := incoming) (lookup := keys) (slot := none) (fetch := fetch)
      (route := route) (ctx := exampleService.packets) (links := [flow0, flow1])
      rep pre (PhysicalQueue.model _) ds (counts held) Storage.bounded_rings rfl ds.packet
      routes ready.target
  cases out with
  | none =>
    have noHit := (rep.first _).trans (empty.mp rfl)
    rw [bypass.1] at noHit
    cases noHit
  | some s =>
    obtain ⟨sel, p, win⟩ := picked s rfl
    have exactPacket := Option.some.inj (win.first.symm.trans bypass.1)
    subst p
    obtain ⟨result, b, rest, busy, signals, start, _, status, payload, left, post⟩ :=
      start_refines (work := fifo) (ctx := ()) (hop := incoming) rep sel win pre
        (PhysicalQueue.model _) ds Storage.bounded_rings ready rfl positive (fun _ _ => rfl)
    rw [status, payload] at start
    rw [bypass.2.2] at left post
    exact ⟨(SpProof.claim_refines ready 14#u64 none true (mask held) physical incoming 16#u64).1,
      hit, reads, s, rest, b, signals, run, choice, win, win.position.trans bypass.2.1,
      start, left, post⟩

def Realized (actual : Capture) : Prop :=
  actual = captured ∧ Imported ∧ Inserted ∧ Served ∧ FeedbackChecked

theorem applies : Realized captured := ⟨rfl, imported, inserted, served, feedback_checked⟩

end SpProof.Witness
