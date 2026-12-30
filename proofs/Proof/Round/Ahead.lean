import Proof.Round.Telemetry
import Proof.Accept.Accepted

/-! # No record is on its way at the start

The validator accepts an image only if each table of telemetry is in the order of its packets. The start of the engine copies the tables. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Start LocalProof

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : image.SimulationImage} {last' : DispatchProof.Accept.Notes} {mode : scalar.ObservationMode} {x : LocalProof.State}

theorem linkRecords_is (e : Option image.HostPfcState) : linkRecords e = HostArm.recordsOf e := by
  rcases e with _ | ⟨_, _, _ | _ | _ | _⟩ <;> rfl

theorem portRecords_is (c : Option image.SwitchLinkControl) : portRecords c = SwitchArm.recordsOf c := by
  rcases c with _ | _ | _ | _ | _ | _ <;> rfl

/-- **At the start of an accepted run no record is on its way**, and each table is in order. -/
theorem accepted_ahead (a : DispatchProof.Accept.Accepted HPCC SPRAY SWIFT TRIM im last') (start : Starts im mode x) : Ahead (Way.start x) x x := by
  have match' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {b : β} (mem : b ∈ ys) : ∃ c ∈ xs, R c b := by
    induction h with
    | nil => cases mem
    | cons r _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, r⟩
      · obtain ⟨c, inside, r⟩ := ih mem; exact ⟨c, List.mem_cons_of_mem _ inside, r⟩
  obtain ⟨hosts, ports⟩ := a.sorted
  refine Ahead.start (fun s mem => ?_) fun s mem q queue => ?_
  · obtain ⟨h, inside, copy, _⟩ := match' start.hosts mem
    rw [copy, linkRecords_is]; exact hosts h inside
  · obtain ⟨w, inside, _, queues⟩ := match' start.switches mem
    obtain ⟨u, inside', copy⟩ := match' queues queue
    rw [portRecords_is, copy.fields.2.2.2.1, (copied_control _).2.2.1]
    exact ports w inside u inside'

end RoundProof
