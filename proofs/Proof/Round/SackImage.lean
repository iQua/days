import Proof.Accept.Sack
import Proof.Round.Multicore

/-! # The multicore theorems speak of runs with SACK

The image is that of `configs/tcp_sack.toml`. Its hosts and switch ports have tables of SACK blocks. So `accepted_multicore` and the theorems after it speak of runs with SACK. -/

namespace DispatchProof.Accept.Sack

open RustTime RoundProof DispatchProof.Small

/-- **The premise of `accepted_multicore` about the image holds for an image with SACK**: the validator accepts it. The last two parts say
    that a host and a switch port have such a table. -/
theorem sack_covered : (∃ last, Accepted false false false true compiled last) ∧
    (∃ h ∈ compiled.host_states.val, ∃ table, h.tcp_receivers = .WithSack table) ∧ ∃ s ∈ compiled.switch_states.val, ∃ q ∈ s.queues.val, ∃ port, q.pfc = some (.Sack port) := by
  refine ⟨image_accepted, ?_, ?_⟩
  · look []
  · look []

end DispatchProof.Accept.Sack
