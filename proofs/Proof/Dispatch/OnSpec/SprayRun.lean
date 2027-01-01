import Proof.Dispatch.OnSpec.SprayDraw
import Proof.Dispatch.Occurs

/-! # From an injection to the path of the run

The run agrees with each injection at its origin. Outside Adaptive it agrees over the entire path. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x y : Rust} {s t : MachineState Rows}

/-- What the run's invariant says of its state. -/
theorem during_of_sync (sync : Synced r.image r.shape x s) : r.During x s := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  exact inv.2.2.2.2.2.2.2

theorem ordinary_mode {net : image.SimulationImage} {plan : spray.SprayImage}
    (has : net.spray = some plan) (off : plan.config.mode ≠ .Adaptive) : Routing.adaptive net = false :=
  Routing.adaptive_off fun _ there => by cases has.symm.trans there; exact off

/-- A fixed path is the path of the whole run. -/
theorem fixed_path (on : r.SPRAY = true) (off : Routing.adaptive r.net = false) (sync : Synced r.image r.shape y t) {d : image.PacketDescriptor}
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets y d.id.val = some e) (alike : Alike e.descriptor d) {way : spray.DecodedPath}
    (run : decodes true y d = ok (some way)) : pathsOf r.values.chosen d.id = some way := by
  have here : chosenPath r.SPRAY y d.id.val = some (some way) := by
    have : decodes true y e.descriptor = ok (some way) := by
      unfold decodes at run ⊢
      rw [alike.path y]; exact run
    rw [on, chosenPath, stored, Option.bind_some, this]; simp
  obtain ⟨u, chosen, agrees⟩ := (during_of_sync sync).chosen _ _ here
  have same := Trip.unchanged off agrees
  unfold pathsOf
  rw [show r.values.chosen d.id.val = some u from chosen, ← same]; rfl

/-- **The path of each injected packet is the one of the specification.** A call of a sprayed run leads from `x` to `y`, and it injects
    the packets `ps`, whose ids were not issued before, or they arrive now at their source. Then the path of the run for the `i`-th
    packet is the one of the choice that the specification draws for the next ordinal of its flow. For a flow with PLB this is the label that the flow has
    in `x`. For a flow without PLB the entry of the image gives the same selection. In the mode `Feedback`
    only flows with PLB have their individual choice fixed by the entry (`Fixes`). -/
theorem injected_paths (on : r.SPRAY = true) {plan : spray.SprayImage} (woven : Woven r.net plan) (has : r.net.spray = some plan)
    (before : Synced r.image r.shape x s) (after : Synced r.image r.shape y t)
    {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup) (injects : DrawsAll x y ps)
    (fresh : ∀ d ∈ ps, ¬Below r.image r.facts.counter s d.id.val ∨ ∃ b ∈ s.pending, Early r.image b ∧ b.payload = d.id.val)
    (stored : ∀ d ∈ ps, ∃ e, SwitchArm.packets y d.id.val = some e ∧ Alike e.descriptor d)
    {i : Nat} {d : image.PacketDescriptor} (at' : ps[i]? = some d) (sprayed : sprays r.net d = true) :
    ∃ f, entryNow x d.flow = some f ∧ (Fixes plan f → ∃ f' value way, entryOf plan d.flow = some f' ∧
      Selects r.net plan f (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length) value.val ∧
      (f.plb = none → Selects r.net plan f' (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length) value.val) ∧
      decodes true y d = ok (some way) ∧
      (plan.config.mode ≠ .Adaptive → pathsOf r.values.chosen d.id = some way) ∧ Routes r.net plan f' value (HostArm.forward d.kind) way) := by
  have there := during_of_sync before
  obtain ⟨f, here, given⟩ := injections_selected woven has distinct there.still injects
    (fun d mem noted => by
      have old := there.noted _ noted
      rcases fresh d mem with new | ⟨b, inside, early, eq⟩
      · exact new old.1
      · exact old.2 b inside early eq) i d at' sprayed
  obtain ⟨e, now, alike⟩ := stored d (List.mem_of_getElem? at')
  refine ⟨f, here, fun mode => ?_⟩
  obtain ⟨f', value, way, entry, selects, run, routes⟩ := given mode
  refine ⟨f', value, way, entry, selects, ?_, run, fun off => fixed_path on (ordinary_mode has off) after now alike run, routes⟩
  intro plain
  have still := there.still
  obtain ⟨g, found, eq⟩ := entry_aimed still.choosing still.image has (still.sprays.trans (by rw [has]; rfl)) entry
  cases found.symm.trans here
  exact selects.aimed eq.symm (((plain_aimed eq).mp plain).trans plain.symm)

end DispatchProof.OnSpec
