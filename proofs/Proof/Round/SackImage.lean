import Proof.Accept.Sack
import Proof.Round.Multicore

/-! # An image with SACK meets the premises about the image

The image is that of `configs/tcp_sack.toml`. Its hosts and switch ports have tables of SACK blocks. So `accepted_multicore` and the theorems after it speak of runs with SACK. -/

namespace DispatchProof.Accept.Sack

open RustTime RoundProof DispatchProof.Small

/-- **The premises of `accepted_multicore` about the image hold for an image with SACK.** The validator accepts it, and each of its tables of SACK blocks is in ascending order. The last two parts say
    that a host and a switch port have such a table. -/
theorem sack_covered : (∃ last, Accepted false false false true compiled last) ∧ SackOrdered compiled ∧
    (∃ h ∈ compiled.host_states.val, ∃ table, h.tcp_receivers = .WithSack table) ∧ ∃ s ∈ compiled.switch_states.val, ∃ q ∈ s.queues.val, ∃ port, q.pfc = some (.Sack port) := by
  refine ⟨image_accepted, ?_, ?_, ?_⟩
  · look [SackOrdered, LocalProof.hostRows, LocalProof.portRows, HostArm.optionsOf, SwitchArm.optionsOf]
  · look []
  · look []

end DispatchProof.Accept.Sack
