import Proof.Pfc.SwitchWitnessPost

/-! Exercise the XOFF crossing with the observed packet in the
ordinary tail-drop enqueue branch. The link is busy, so the only
child of this arrival is PAUSE. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole PortQueue Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

open EventProof (wire)

def policy : Policy Unit := ⟨fun _ () => ok (.Ok .Enqueue)⟩

def low :=
  Threshold.monitor (meter 5#u64 9#u32 1000#u64 2000#u64 false) 3#usize (by decide)

def input : Traffic := traffic incoming crossed

def accepted : Threshold.Arrival :=
  ⟨some .enqueue, Threshold.change (input.trigger (wire pauseEvent false)) low .enqueue 3000⟩

theorem clear : Active true false (mask BoundedSet.empty) := by
  refine ⟨by simp, ?_⟩
  intro _ _ i _
  simp [mask, BoundedSet.empty, Pfc.eligible, Std.HashMap.getD_insert]

def Arrival (out : pfc.egress.Admission) (b : pfc.egress.Buffer (Slice U64)) : Prop :=
  pfc.egress.arrive Storage.bounded OrderedSet.ops policy pauseEvent 0#u64 crossed.2 crossed.1
    (some 5#u64) initial ⟨some (sets BoundedSet.empty), some 14#u64, some 19#u64⟩ false 0#u64 () =
      ok (.Ok out, b, false, 0#u64) ∧
  out.kept ∧ out.update.1.map Threshold.request = some (edge true) ∧
  AdmissionView Slice.val initial 12#u64 (trafficOf firstQueue) (mask BoundedSet.empty)
    (some 14#u64) (some 19#u64) false 0#u64 pauseEvent (some 5#u64) 3#usize
    (by decide) input (.Ok .Enqueue) (.Ok out, b, false, 0#u64)

private theorem measured :
    cell initial.ingresses (some 5#u64) 3#usize (by decide) = some low := by
  have found : lookup initial.ingresses (some 5#u64) =
      some (meter 5#u64 9#u32 1000#u64 2000#u64 false) := by rfl
  rw [cell, found]
  rfl

private theorem update : Threshold.arrive (input.trigger (wire pauseEvent false))
    (cell initial.ingresses (some 5#u64) 3#usize (by decide)) (Threshold.decision (.Ok .Enqueue)) =
      .ok accepted := by
  rw [measured]
  rfl

theorem arrived : ∃ out b, Arrival out b := by
  have room : Space (trafficOf firstQueue) := by
    change 4 < 2 ^ 63 ∧ 4 < Usize.max
    constructor <;> scalar_tac
  obtain ⟨p, h, ⟨status, b, ready, drops⟩, cls, run, view⟩ :=
    arrive_refines (e := pauseEvent) (v := crossed) (hop := incoming) (l := some 5#u64)
      (policy := policy) (ctx := ()) at_pause (counts BoundedSet.empty) Storage.bounded_rings room
      (some 14#u64) (some 19#u64) false 0#u64 rfl rfl (by decide) (by decide) rfl
      (.Ok .Enqueue) rfl (fun _ _ _ _ => rfl)
  have classEq : p = 3#usize := UScalar.eq_of_val_eq cls
  subst p
  simp only [AdmissionView, ← show input = traffic incoming crossed from rfl, update] at view
  obtain ⟨actual, step, edges, checked, ⟨now, bill⟩, balance⟩ := view
  split at bill
  case isFalse denied => exact (denied (show 5000 ≤ maxWord ∧ 0 ≤ maxWord by decide)).elim
  rename_i fits
  obtain ⟨out, eq, paid⟩ := bill
  have zero : drops = 0#u64 := UScalar.eq_of_val_eq paid.dropped
  have noWake : ready = false := now
  subst status ready drops
  refine ⟨out, b, run, paid.kept, ?_, ?_⟩
  · rw [paid.signals]
    exact step.output.frame
  · simp only [AdmissionView, update]
    exact ⟨actual, step, edges, checked, ⟨rfl, by rw [ite_eq_left fits]; exact ⟨out, rfl, paid⟩⟩,
      balance⟩

def Paused : Prop :=
  ∃ out b, Arrival out b ∧
    Posted pauseEvent 12#u64 out.update accepted.update (.Wake out.token) (.wake none)
      (.Ok ()) 13#u64 ∧
    BufferView Slice.val b (trafficOf firstQueue ++ [input]) 13#u64

theorem paused : Paused := by
  obtain ⟨out, b, run⟩ := arrived
  have route : ∀ r ∈ out.update.1.map Threshold.request,
      Threshold.Routed channels pauseEvent r (lanes r) := by
    rw [run.2.2.1]
    intro r hr
    have : edge true = r := Option.some.inj hr
    subst r
    exact (routed pauseEvent rfl true).2
  obtain ⟨a, status, next, move, post, _, after⟩ :=
    run.2.2.2.effects clear rfl (Model.sink_ops Unit) journal
      (by change 0 < Usize.max; scalar_tac) (store vacant) route 18#u64 empty
      (by change 0 + 3 ≤ Usize.max; scalar_tac)
  have actual : accepted = a := Except.ok.inj move
  subst a
  obtain ⟨done, seq⟩ := delivered post (by decide) (by
    change ∀ r ∈ some (edge true), _
    intro r hr
    have : edge true = r := Option.some.inj hr
    subst r
    unfold Threshold.Delivery.canIssue
    decide)
  have cursor : next = 13#u64 := UScalar.eq_of_val_eq seq
  subst status next
  refine ⟨out, b, run, post, after rfl _ ?_⟩
  rw [run.2.1]
  exact ⟨List.perm_append_singleton _ _, fun _ => rfl⟩

end PfcControl.Switch.Witness
