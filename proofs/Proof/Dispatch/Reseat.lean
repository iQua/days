import Proof.Dispatch.Facts

/-! # The place of a sender at the card, after its step

After each step of a sender, `reseat` compares whether the sender waits for the card with whether it waited before, and
changes its place at the card if the answer is another one. `Attended.reseat` says that no sender is lost by this. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime CardSpec
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `reseat` reads and writes the sets of the senders alone. -/
theorem reseat_unrecorded {node : event.NodeId} {port after : Option image.HostPfcState} {class' : U8} {place : Usize}
    {waited : Bool} {g : image.FlowGeneratorState} (run : scalar.host.reseat node port class' place waited g = ok (.Ok (), after)) :
    scalar.host.reseat node (unrecorded port) class' place waited g = ok (.Ok (), unrecorded after) ∧
      recordsOf after = recordsOf port := by
  unfold scalar.host.reseat at run ⊢
  obtain ⟨waits, is, run⟩ := bound run
  rw [is, bind_ok]
  split at run
  · rename_i eq
    cases same run
    exact ⟨by rw [ite_eq_left eq], rfl⟩
  · rename_i ne
    rw [ite_eq_right ne]
    unfold scalar.card.seat at run ⊢
    cases port with
    | none => simp at run
    | some link =>
      dsimp only at run
      obtain ⟨i, cast, run⟩ := bound run
      obtain ⟨⟨set, back⟩, index, run⟩ := bound run
      rcases link with ⟨paused, waiting, _ | (_ | _ | _), next⟩ <;> dsimp only [unrecorded, uncurry] at run index ⊢ <;>
        rw [cast, bind_ok, index, bind_ok] <;> dsimp only [uncurry] <;> cases waits <;>
        simp only [ite_true, Bool.false_eq_true, ite_false] at run ⊢ <;>
        (obtain ⟨⟨_, set'⟩, write, run⟩ := bound run; rw [write, bind_ok]; cases same run; exact ⟨rfl, rfl⟩)

/-- The class of a flow, as the engine reads it. -/
theorem class_known {net : image.SimulationImage} {flow : event.FlowId} {class' : U8}
    (run : scalar.image_flow_priority net flow = ok (.Ok class')) : classOf net flow = some class'.val := by
  unfold scalar.image_flow_priority at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    simp only [classOf, flowAt, look, Result.match.ok, Option.map_some]

/-- **No sender is lost when one of them takes a step.** The sender at `place` becomes `g'`, and `reseat` sets its place at
    the card. -/
theorem Attended.reseat {net : image.SimulationImage} {l : List image.FlowGeneratorState}
    {port after : Option image.HostPfcState} {node : event.NodeId} {class' : U8} {place : Usize} {waited : Bool}
    {g g' : image.FlowGeneratorState} (old : Attended net l (waitingOf port)) (at' : l[place.val]? = some g)
    (flow : g'.flow = g.flow) (own : scalar.image_flow_priority net g.flow = ok (.Ok class'))
    (was : scalar.card.waits g = ok waited) (run : scalar.host.reseat node port class' place waited g' = ok (.Ok (), after)) :
    Attended net (l.set place.val g') (waitingOf after) ∧ ∀ n, turnsOf n port = true → turnsOf n after = true := by
  unfold scalar.host.reseat at run
  obtain ⟨waits, is, run⟩ := bound run
  by_cases eq : waits = waited
  · rw [ite_eq_left eq] at run
    cases Completion.same run
    refine ⟨old.same (set_view at' standing ?_), fun _ round => round⟩
    simp only [standing, is, was, eq, flow]
  · rw [ite_eq_right eq] at run
    cases port with
    | none => unfold scalar.card.seat at run; simp at run
    | some link =>
      obtain ⟨inside, sets, rfl, seated', made⟩ := seated old.1 run
      refine ⟨⟨seated', fun k p => ?_⟩, fun _ round => round⟩
      have mine := class_known own
      have there := old.2 k p
      have mem : p ∈ members (sets.val[k.val]'(by simp)) ↔ p ∈ (card { link with waiting := sets }).waiting k := by simp [card]
      have mem' : p ∈ members (link.waiting.val[k.val]'(by simp)) ↔ p ∈ (card link).waiting k := by simp [card]
      rw [mem, made]
      change p ∈ members (link.waiting.val[k.val]'(by simp)) ↔ _ at there
      rw [mem'] at there
      have fits := (List.getElem?_eq_some_iff.mp at').1
      by_cases here : p = place.val
      · subst here
        have new : (∃ h, (l.set place.val g')[place.val]? = some h ∧ scalar.card.waits h = ok true ∧ classOf net h.flow = some k.val) ↔
            waits = true ∧ class'.val = k.val := by
          simp [List.getElem?_set_self fits, is, flow, mine]
        have before : place.val ∈ (card link).waiting k ↔ waited = true ∧ class'.val = k.val := by
          rw [there]; simp [at', was, mine]
        rw [new]
        cases waits <;> cases waited <;> simp at eq
        · simp only [Bool.false_eq_true, ite_false, Card.leave, false_and, iff_false]
          by_cases own' : k = ⟨class'.val, inside⟩
          · subst own'; simp
          · rw [Function.update_of_ne own', before]
            exact fun both => own' (Fin.ext both.2.symm)
        · simp only [ite_true, Card.join, true_and]
          by_cases own' : k = ⟨class'.val, inside⟩
          · subst own'; simp
          · rw [Function.update_of_ne own', before]
            simp only [Bool.false_eq_true, false_and, false_iff]
            exact fun is => own' (Fin.ext is.symm)
      · rw [List.getElem?_set_ne (Ne.symm here), ← there]
        cases waits
        · simp only [Bool.false_eq_true, ite_false, Card.leave]
          by_cases own' : k = ⟨class'.val, inside⟩
          · subst own'; simp [here]
          · rw [Function.update_of_ne own']
        · simp only [ite_true, Card.join]
          by_cases own' : k = ⟨class'.val, inside⟩
          · subst own'; simp [here]
          · rw [Function.update_of_ne own']

end DispatchProof.HostArm
