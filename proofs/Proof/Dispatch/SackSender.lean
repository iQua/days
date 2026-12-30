import Proof.Dispatch.Start

/-! # The segments that go to the ledger of sent segments

A sender with a SACK row keeps its own scoreboard. `seed_image` and the loader of the workers ask the shipped `sack_sender` for this row, and put
only the segments of the other senders into the ledger. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime

/-- The sender of the flow has a SACK row in the image. -/
def sacked (im : image.SimulationImage) (flow : event.FlowId) : Bool :=
  match (im.sack_sender flow).match with
  | .ok (some _) => true
  | _ => false

theorem sacked_read {im : image.SimulationImage} {flow : event.FlowId} {o : Option sack.SackSender} (run : im.sack_sender flow = ok o) :
    sacked im flow = o.isSome := by
  unfold sacked; rw [run]; cases o <;> rfl

/-- The packet is a segment of a sender without a SACK row. -/
def seeding (im : image.SimulationImage) (p : image.PacketDescriptor) : Bool := isTcpData p && !sacked im p.flow

/-- Without a SACK row it is each segment. -/
theorem seeding_plain {im : image.SimulationImage} {p : image.PacketDescriptor} (plain : sacked im p.flow = false) : seeding im p = isTcpData p := by
  unfold seeding; rw [plain]; simp

end DispatchProof.Start
