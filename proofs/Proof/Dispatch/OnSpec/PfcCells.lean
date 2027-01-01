import Proof.Dispatch.OnSpec.Monitors
import Proof.Adaptive.Publication

/-! # The monitor and holders that a physical port contributes to State.step

Use the first matching ingress, exactly as in the request scan. Outside
the eight priorities a port has no monitor and no holders. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm PfcControl
open LeanGuard.Days.LinkReplay (Monitor)
open AdaptivePfcSpec (Holders)

def controllers (sets : Paused) : Holders := fun priority =>
  ((sets.val[priority]?).map fun s => s.entries.map UScalar.val).getD []

def held (q : image.SwitchQueueState) : Holders :=
  ((pfcOf q.pfc).map fun p => controllers p.paused_by_controller).getD (fun _ => [])

theorem opens (sets : Paused) (priority : Nat) :
    (controllers sets).opens priority = openAt sets priority := by
  simp only [Holders.opens, controllers, openAt]
  cases sets.val[priority]? <;> simp

def reading (p : image.PfcQueueState) (link priority : Nat) : Option Monitor :=
  if priority < 8 then
    (p.ingresses.val.find? fun m => m.controlled_link.val == link).map fun m => Admission.monitors m priority
  else none

def monitor (q : image.SwitchQueueState) (link priority : Nat) : Option Monitor :=
  (pfcOf q.pfc).bind fun p => reading p link priority

variable {q q' : image.SwitchQueueState} {p p' : image.PfcQueueState}
    {l : event.LinkId} {i : Usize} {signals : Threshold.Signals} {u : Threshold.Update}
    {link priority : Nat}

private theorem first (ms : List image.PfcIngressState) (l : event.LinkId) :
    ((SwitchRole.controlled (some l.val) (ms.map fun m => m.controlled_link.val)).bind
      fun i => ms[i]?) = ms.find? (fun m => m.controlled_link.val == l.val) := by
  unfold SwitchRole.controlled
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases eq : l.val = m.controlled_link.val
    · simp [List.findIdx?_cons, eq]
    · simp only [List.map_cons, List.findIdx?_cons, List.find?_cons, Option.some_beq_some,
        beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr (Ne.symm eq),
        Bool.false_eq_true, ↓reduceIte]
      simp only [Option.some_beq_some] at ih
      rw [← ih]
      cases List.findIdx? _ _ <;> rfl

theorem at_meter (p : image.PfcQueueState) (l : event.LinkId) (i : Usize) (h : i.val < 8) :
    reading p l.val i.val = meter p (some l) i h := by
  unfold meter Switch.cell Threshold.selected Switch.lookup Switch.address
  simp only [reading, h, ↓reduceIte, Admission.monitor_at _ i h, Option.map_some]
  rw [first]
  rfl

theorem asks_monitor (q : image.SwitchQueueState) (l : event.LinkId) (h : priority < 8) :
    asks l priority q = (monitor q l.val priority).any (·.asserted) := by
  have eq : (fun m : image.PfcIngressState => m.controlled_link == l) =
      (fun m => m.controlled_link.val == l.val) := by
    funext m
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, UScalar.eq_equiv]
  unfold asks atLink monitor
  rw [eq, show queuePfc q = pfcOf q.pfc from rfl]
  cases pfcOf q.pfc <;> simp [reading, h, Option.any_map]

theorem no_word (p : image.PfcQueueState) (above : ¬ ∃ l : event.LinkId, l.val = link) :
    reading p link priority = none := by
  have eq : (p.ingresses.val.find? fun m => m.controlled_link.val == link) = none := by
    apply List.find?_eq_none.mpr
    exact fun m _ is => above ⟨m.controlled_link, beq_iff_eq.mp is⟩
  simp [reading, eq]

/-- A settlement changes exactly the addressed cell. The frame plan,
    when present, is the one in the threshold record. -/
theorem moved {incoming : Option event.LinkId} {h : i.val < 8}
    (step : Gauged p p' incoming i h signals u) (l r : Nat) :
    reading p' l r =
      if incoming.map UScalar.val = some l ∧ r = i.val then u.state else reading p l r := by
  by_cases valid : ∃ link : event.LinkId, link.val = l
  swap
  · have diff : incoming.map UScalar.val ≠ some l := fun same =>
      let ⟨x, _, at'⟩ := Option.map_eq_some_iff.mp same
      valid ⟨x, at'⟩
    simp [no_word _ valid, diff]
  obtain ⟨link, rfl⟩ := valid
  by_cases small : r < 8
  swap
  · have diff : r ≠ i.val := fun eq => small (eq.symm ▸ h)
    simp [reading, small, diff]
  split
  · rename_i same
    obtain ⟨x, rfl, val⟩ := Option.map_eq_some_iff.mp same.1
    cases UScalar.eq_of_val_eq val
    rw [same.2, at_meter p' _ i h]
    exact step.1.output.state
  · rename_i diff
    let j : Usize := UScalar.ofNatCore r (by scalar_tac)
    have jr : j.val = r := UScalar.ofNatCore_val_eq _
    rw [← jr, at_meter p' _ j (by omega), at_meter p _ j (by omega)]
    apply step.1.elsewhere
    by_cases hit : incoming = some link
    · exact .inr fun same => diff ⟨by rw [hit]; rfl, jr.symm.trans same.symm⟩
    · exact .inl hit

end DispatchProof.OnSpec.Adaptive.Pause
