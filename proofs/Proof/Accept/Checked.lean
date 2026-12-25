import Proof.Accept.Accepted
import Proof.Accept.SenderStates
import Proof.Accept.StagesOnSpec
import Proof.Dispatch.OnSpec.Checked
import Proof.Dispatch.OnSpec.SwiftSound

/-! # What the theorems about the steps of a run need of an accepted image

`Accepted.checked` proves each field of `OnSpec.Checked` from the rows of the validator (`Accepted`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start DispatchProof.Model DispatchProof.Completion

variable {HPCC SPRAY SWIFT : Bool} {im : Image} {last : Notes}

/-- **The stages of an accepted image can start**: `Startable` follows from the checks of each stage and of each packet. -/
theorem Accepted.startable (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Startable im := by
  obtain ⟨joined, within⟩ := a.depending.joined a.hosts a.sends a.nodup a.shaped
  exact { joined, within, staffed := a.staging.staffed, unsent := a.awake.unsent a.carded }

/-- **No number of a stage's timer is given again** (`PacketsApart`). -/
theorem Accepted.apart (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.PacketsApart im := by
  obtain ⟨_, _, _, run, _⟩ := a.positions
  exact apart_of a.numbered a.timed (a.arrivals.lanes (packet_ids_nodup a.packetIds)) (by simpa [slice_val] using flow_ids_unique a.flowIds) a.dense
    (by simpa only [slice_val] using (Placed.positions run).timer)

/-- Each selective receiver passed its check against the sender of its flow. -/
theorem Attended.sound (a : Attended im) : OnSpec.ReceiversFit im := by
  intro h mh state has p mp
  obtain ⟨h', mh', g, mg, r, s, _, kind, look, run⟩ := a h mh state has p mp
  exact ⟨h', mh', g, mg, r, s, kind, look, run⟩

/-- **The checks of the senders, the receivers and the stages**, as the theorems about the steps of a run ask for them. -/
theorem Accepted.checked (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Checked im :=
  { a with
    senders := senders_of a.bound a.carded a.rested a.rates a.constants a.asked
    rings := a.vetted.rings fun s ms g mg q kind => by
      have := a.asked s ms g mg (by simp [openLoop, kind])
      simp only [Questioned, kind] at this; exact this.1
    receivers := a.received.sound, silent := a.staging.notices, numbered := a.apart, stages := a.startable }

end DispatchProof.Accept
