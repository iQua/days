import Proof.Accept.Validated
import Proof.Accept.AdaptivePackets
import Proof.Accept.AdaptiveFlows
import Proof.Accept.SenderStates
import Proof.Accept.StagesOnSpec
import Proof.Dispatch.OnSpec.Checked
import Proof.Dispatch.OnSpec.SwiftSound

/-! # What the theorems about the steps of a run need of an accepted image

`Accepted.checked` proves each field of `OnSpec.Checked` from the rows of the validator (`Accepted`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start DispatchProof.Model DispatchProof.Completion

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- **The stages of an accepted image can start**: `Startable` follows from the checks of each stage and of each packet. -/
theorem Accepted.startable (a : Accepted HPCC SPRAY SWIFT TRIM im last) : OnSpec.Startable im := by
  obtain ⟨joined, within⟩ := a.depending.joined a.hosts a.sends a.nodup a.shaped
  exact { joined, within, staffed := a.staging.staffed, unsent := a.awake.unsent a.carded }

/-- **No number of a stage's timer is given again** (`PacketsApart`). -/
theorem Accepted.apart (a : Accepted HPCC SPRAY SWIFT TRIM im last) : OnSpec.PacketsApart im := by
  obtain ⟨_, _, _, run, _⟩ := a.positions
  exact apart_of a.numbered a.timed (a.arrivals.lanes (packet_ids_nodup a.packetIds)) (by simpa [slice_val] using flow_ids_unique a.flowIds) a.dense
    (by simpa only [slice_val] using (Placed.positions run).timer)

/-- **Only a flow of a queue pair has cut packets** (`selective::packet`, which reads the sender of the flow). -/
theorem Accepted.uncut (a : Accepted HPCC SPRAY SWIFT TRIM im last) : OnSpec.Uncut im := by
  intro q mq cut s ms g mg c kind flow
  obtain ⟨h, is⟩ : ∃ h, q.kind = .RoceTrimmed h := by
    cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
  obtain ⟨t, mt, g', mg', own, _, _, _, _, _, run⟩ := a.trimmed.choose_spec.cuts q mq h is
  obtain ⟨_, rfl⟩ := sender_once a.lone ms mt mg mg' (flow.trans own.symm)
  unfold validate.selective.packet at run
  rw [kind] at run
  exact nomatch Start.same run

/-- Each selective receiver passed its check against the sender of its flow. -/
theorem Attended.sound (a : Attended im) : OnSpec.ReceiversFit im := by
  intro h mh state has p mp
  obtain ⟨h', mh', g, mg, r, s, _, kind, look, run⟩ := a h mh state has p mp
  exact ⟨h', mh', g, mg, r, s, kind, look, run⟩

/-- **The checks of the senders, the receivers and the stages**, as the theorems about the steps of a run ask for them. -/
theorem Accepted.checked (a : Accepted HPCC SPRAY SWIFT TRIM im last) : OnSpec.Checked im :=
  { a with
    fabric := fun plan has mode =>
      let woven := a.spraying.woven _ has
      ⟨(a.sprayed plan has).uses a.flows.routed woven mode, fun off => eligible off a.replied woven mode⟩
    nsccRows := fun h mh g mg r s _ kind row _ => by
      obtain ⟨o, search⟩ := HostArm.record_search_ends h.roce_selective g.flow
      obtain rfl := (HostArm.recordFor_of search).symm.trans row
      have asked := a.asked h mh g mg
      simp only [Questioned, kind] at asked
      obtain ⟨state, _, _, _, _, timer⟩ := asked _ search
      obtain ⟨_, okTimer⟩ := timed_pair timer
      exact ((SelectiveProof.state_spec state).inv okTimer).1
    senders := senders_of a.bound a.carded a.rested a.constants a.asked
    rings := a.vetted.rings fun s ms g mg q kind => by
      have := a.asked s ms g mg
      simp only [Questioned, kind] at this; exact this.1
    receivers := a.received.sound, silent := a.staging.notices, numbered := a.apart, uncut := a.uncut, stages := a.startable }

end DispatchProof.Accept
