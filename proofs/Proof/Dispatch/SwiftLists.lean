import Proof.Dispatch.Paces
import Proof.Dispatch.SwiftResume

/-! # The lists of Swift pairs in the host store

The store lists the places of the Swift pairs of each host at the start. No call writes these lists
(`Still.lists`), and none changes the transport of a sender. So the lists are right in each state
of the run. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm

/-- Whether a sender uses Swift. -/
private def swifts (g : image.FlowGeneratorState) : Bool := match g.kind with
  | .Swift _ => true
  | _ => false

private theorem swifts_fixed {g g' : image.FlowGeneratorState} (same : fixedOf g = fixedOf g') : swifts g = swifts g' := by
  unfold swifts
  cases one : g.kind <;> cases two : g'.kind <;> first | rfl | simp [fixedOf, one, two] at same

theorem places_fixed {l l' : List image.FlowGeneratorState} (same : l.map fixedOf = l'.map fixedOf) :
    swiftPlaces l = swiftPlaces l' := by
  have count : l.length = l'.length := by simpa using congrArg List.length same
  unfold swiftPlaces
  rw [count]
  refine List.filter_congr fun i _ => ?_
  have here := congrArg (·[i]?) same
  simp only [List.getElem?_map] at here
  cases one : l[i]? with
  | none => cases two : l'[i]? with
    | none => rfl
    | some g => rw [one, two] at here; cases here
  | some g => cases two : l'[i]? with
    | none => rw [one, two] at here; cases here
    | some g' =>
      rw [one, two] at here
      exact swifts_fixed (Option.some.inj here)

/-- **The lists of Swift pairs are right in each state of the run.** -/
theorem Still.placed {net : image.SimulationImage} {x : Rust} (still : Still net x) : Placed x := by
  intro slot s l host read
  obtain ⟨h, first, gens, _⟩ := still.host_at host
  rw [still.lists.places first read, places_fixed gens]

end DispatchProof.HostArm
