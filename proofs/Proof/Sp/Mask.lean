import Proof.Sp.Import
import Proof.Pfc.Controllers

/-! The SP checker remembers one bit per class. M10 remembers every
controller. Only an aggregate edge changes the checker's list. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.mechanism_trace
open LeanGuard.Days.Semantics
open LeanGuard.Days.Sp.Semantics (SchedulerState Global Kind step)

def Mask (m : Pfc.PauseMask) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ c, c ∈ xs ↔ m.getD c [] ≠ []

/-- The checkpoint walk visits classes zero to seven once. Each
initial pause prepends the class to the checker's list. -/
theorem initial_mask (m : Pfc.PauseMask) (valid : ∀ c, 8 ≤ c → m.getD c [] = []) :
    Mask m ((List.range 8).filter fun c => !Pfc.eligible m c).reverse := by
  refine ⟨List.nodup_reverse.mpr (List.nodup_range.filter _), ?_⟩
  intro c
  by_cases h : c < 8
  · simp [Pfc.eligible, h]
  · simp [h, valid c (Nat.le_of_not_gt h)]

theorem Mask.eligible {m : Pfc.PauseMask} {xs : List Nat} (mask : Mask m xs) (c : Nat) :
    Pfc.eligible m c = !xs.contains c := by
  apply Bool.eq_iff_iff.mpr
  simp [Pfc.eligible, mask.2]

def controlEvent (r : PfcControlTransitionRecord) (id : U128) (rate : Option Nat) :
    LeanGuard.Days.Sp.Semantics.Event :=
  ⟨EventProof.key r.key, controlKind r.action, id.val, 0, 0, 0, 0, 0, 0, none, r.priority.val, rate⟩

/-- One actual switch assignment, including a duplicate pause or a
partial release by one of several controllers. Event ordering and the
absence of a missed service across timestamps are dispatch premises. -/
theorem control_step {p : PfcControl.Port} {f : PfcControl.Frame}
    {r : PfcControlTransitionRecord} {g : Global} {st : SchedulerState}
    (record : PfcControl.Switch.RecordView r (PfcControl.step .switch p f).record)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·))
    (line : Nat) (rate : Option Nat)
    (lookup : g.schedulers.getD (SpSpec.schedulerId r.node.val r.queue_id.val) {rate} = st)
    (speed : st.rate = rate) (prior : Mask p.mask st.paused)
    (timely : st.observed.any (· < r.key.time_ns.val) = true → st.idleWithWork = false) :
    ∃ changed id, sp_changed r = ok changed ∧ sp_scheduler_id r.node r.queue_id = ok id ∧
    let m := (PfcControl.step .switch p f).port.mask
    if changed then
      ∃ xs, Mask m xs ∧ step line g (controlEvent r id rate) =
        .ok (setScheduler g id.val {st with paused := xs, observed := some r.key.time_ns.val})
    else Mask m st.paused := by
  obtain ⟨changed, call, edge⟩ := control_refines record strict
  obtain ⟨id, get, value⟩ := scheduler_id_refines r.node r.queue_id
  refine ⟨changed, id, call, get, ?_⟩
  let m := (PfcControl.step .switch p f).port.mask
  let c := f.header.priority
  have phase : r.key.phase.val = 0 := congrArg DaysExecutor.EventKey.phase record.key
  have cls : r.priority.val = c := record.priority
  have other (k : Nat) (ne : k ≠ c) : k ∈ st.paused ↔ m.getD k [] ≠ [] := by
    rw [prior.2, show m.getD k [] = p.mask.getD k [] from
      PfcControl.step_other_priority .switch p f ne]
  change (if changed then some (controlKind r.action) else none) =
    SpSpec.edge (p.mask.getD c []) (m.getD c []) at edge
  have seen := prior.2 c
  have time : st.observed.any (· < r.key.time_ns.val) = false ∨ st.idleWithWork = false := by
    cases h : st.observed.any (· < r.key.time_ns.val)
    · exact .inl rfl
    · exact .inr (timely h)
  cases changed
  · refine ⟨prior.1, fun k => ?_⟩
    change k ∈ st.paused ↔ m.getD k [] ≠ []
    by_cases h : k = c
    · subst k
      rw [seen]
      cases before : p.mask.getD c [] <;> cases after : m.getD c [] <;>
        simp [before, after, SpSpec.edge] at edge ⊢
    exact other k h
  cases before : p.mask.getD c [] <;> cases after : m.getD c [] <;>
    simp [before, after, SpSpec.edge] at edge
  · have absent : c ∉ st.paused := by simp [seen, before]
    refine ⟨c :: st.paused, ⟨List.nodup_cons.mpr ⟨absent, prior.1⟩, fun k => ?_⟩, ?_⟩
    · change k ∈ c :: st.paused ↔ m.getD k [] ≠ []
      by_cases h : k = c
      · simp [h, after]
      simpa [h] using other k h
    · rcases time with a | a <;>
        simp [step, controlEvent, edge, Kind.isInitial, LeanGuard.Days.Sp.Semantics.expectedPhase,
          EventProof.key, phase, cls, value, lookup, speed, a, absent, LeanGuard.Shared.require,
          setScheduler, Bind.bind, Pure.pure, Except.bind, Except.pure]
  · have present : c ∈ st.paused := by simp [seen, before]
    refine ⟨st.paused.erase c, ⟨prior.1.erase _, fun k => ?_⟩, ?_⟩
    · change k ∈ st.paused.erase c ↔ m.getD k [] ≠ []
      by_cases h : k = c
      · simp [h, prior.1.mem_erase_iff, after]
      rw [List.mem_erase_of_ne h, other k h]
    · rcases time with a | a <;>
        simp [step, controlEvent, edge, Kind.isInitial, LeanGuard.Days.Sp.Semantics.expectedPhase,
          EventProof.key, phase, cls, value, lookup, speed, a, present, LeanGuard.Shared.require,
          setScheduler, Bind.bind, Pure.pure, Except.bind, Except.pure]

end SpProof
