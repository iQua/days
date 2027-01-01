import Proof.Adaptive.PfcSpec
import Proof.Pfc.Requests
import Proof.Pfc.ThresholdMonitor

/-! # The switch, rather than one of its ports, owns each pause

Each queue has already recorded its own edge when the publisher runs.
Only that queue's new bit must be subtracted to recover the other ports.
The proof uses the order of the port table, independent of the scheduler. -/

namespace AdaptiveProof.Publication

open Aeneas Aeneas.Std Result RustTime PfcControl PfcControl.Threshold
open AdaptivePfcSpec (Site)
open RailSpec (Node)

abbrev Queues := List image.SwitchQueueState

/-- Contribution of the actual ports, read after the local crossing. -/
def requests (qs : Queues) (f : scalar.PfcFramePlan) : Nat :=
  qs.countP (PfcControl.asks f.header.controlled_link f.header.priority.val)

def publishPlan (qs : Queues) (plan : Option scalar.PfcFramePlan) : Option scalar.PfcFramePlan :=
  plan.bind fun f =>
    if 1 < qs.length ∧ f.header.pause.toNat < requests qs f then none else some f

@[simp] theorem no_request (qs : Queues) : publishPlan qs none = none := rfl

theorem single_queue {qs : Queues} (one : qs.length ≤ 1) (plan : Option scalar.PfcFramePlan) :
    publishPlan qs plan = plan := by
  cases plan <;> simp [publishPlan, Nat.not_lt_of_ge one]

/-- The port which crossed has the new bit. All other ports still have
    their old bits, in the same order as the queues read by the publisher. -/
def AfterCrossing (st : AdaptivePfcSpec.State) (site : Site) (out : Node) (qs : Queues)
    (f : scalar.PfcFramePlan) : Prop :=
  qs.map (PfcControl.asks f.header.controlled_link f.header.priority.val) =
    site.ports.map fun n => if n = out then f.header.pause
      else st.asserted n f.header.controlled_link.val f.header.priority.val

private theorem elsewhere {ports : List Node} {out : Node}
    (distinct : ports.Nodup) (present : out ∈ ports) (ask : Node → Bool) (bit : Bool) :
    let bits := ports.map fun n => if n = out then bit else ask n
    (1 < ports.length ∧ bit.toNat < (bits.filter id).length) ↔
      (ports.any fun n => n != out && ask n) = true := by
  intro bits
  obtain ⟨left, right, rfl⟩ := List.append_of_mem present
  obtain ⟨_, tail, apart⟩ := List.nodup_append.mp distinct
  have absent : out ∉ left := fun mem => apart out mem out (by simp) rfl
  have after := (List.nodup_cons.mp tail).1
  have beforeBits : left.map (fun n => if n = out then bit else ask n) = left.map ask := by
    apply List.map_congr_left
    intro n mem
    rw [ite_eq_right (by rintro rfl; contradiction)]
  have afterBits : right.map (fun n => if n = out then bit else ask n) = right.map ask := by
    apply List.map_congr_left
    intro n mem
    rw [ite_eq_right (by rintro rfl; contradiction)]
  have someOther (xs : List Node) (away : out ∉ xs) :
      (xs.any fun n => n != out && ask n) = true ↔ 0 < ((xs.map ask).filter id).length := by
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.length_pos_iff_exists_mem,
      List.mem_filter, List.mem_map, id_eq]
    constructor
    · rintro ⟨n, mem, _, h⟩; exact ⟨true, ⟨n, mem, h⟩, rfl⟩
    · rintro ⟨_, ⟨n, mem, rfl⟩, h⟩; exact ⟨n, mem, by rintro rfl; contradiction, h⟩
  have l := List.length_filter_le id (left.map ask)
  have r := List.length_filter_le id (right.map ask)
  simp only [List.length_map] at l r
  simp only [bits, List.length_append, List.length_cons, List.map_append, List.map_cons,
    beforeBits, afterBits, ↓reduceIte, List.filter_append, List.length_append, List.any_append,
    List.any_cons, bne_self_eq_false, Bool.false_and, Bool.false_or, Bool.or_eq_true,
    someOther left absent, someOther right after]
  cases bit <;> simp only [List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem suppressed {st : AdaptivePfcSpec.State} {site : Site} {out : Node}
    {qs : Queues} {f : scalar.PfcFramePlan}
    (distinct : site.ports.Nodup) (present : out ∈ site.ports)
    (after : AfterCrossing st site out qs f) :
    (1 < qs.length ∧ f.header.pause.toNat < requests qs f) ↔
      st.others site out f.header.controlled_link.val f.header.priority.val = true := by
  have length := congrArg List.length after
  simp only [List.length_map] at length
  have count := congrArg (List.countP id) after
  rw [List.countP_map, Function.id_comp, List.countP_eq_length_filter (p := id)] at count
  rw [length, requests, count]
  exact elsewhere distinct present _ _

/-- Applying the usual delivery operation to the publication decision gives
    exactly the specification's optional frame, including its time, identity
    and cursor. This includes an absent plan and both silent crossings. -/
theorem send_eq {st : AdaptivePfcSpec.State} {site : Site} {out : Node} {qs : Queues}
    {plan : Option scalar.PfcFramePlan} {u : Update}
    (distinct : site.ports.Nodup) (present : out ∈ site.ports)
    (edge : plan.map request = u.record.bind Record.request)
    (after : ∀ f ∈ plan, AfterCrossing st site out qs f) (now : Nat) :
    (publishPlan qs plan).map (fun f => deliver (request f)
      (site.lane f.header.controlled_link.val) site.node site.count now st.cursor) =
      st.send site out now u := by
  rw [AdaptivePfcSpec.State.send, ← edge]
  cases plan with
  | none => rfl
  | some f =>
    simp only [publishPlan, Option.bind_some, suppressed distinct present (after f rfl)]
    cases h : st.others site out f.header.controlled_link.val f.header.priority.val <;>
      simp only [request, h, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        Option.bind_some, Option.map_none]

end AdaptiveProof.Publication
