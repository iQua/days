import Proof.Accept.Together
import Proof.Accept.BbrChecks
import Proof.Accept.BbrDelays

/-! # An accepted image with a flow that uses BBR

`image_accepted` is the theorem. The image is that of `tests/accept/Bbr.toml`. The checks for BBR are in [BbrChecks](BbrChecks.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

list_premises
extra_premises
links_premise
unlabelled_premise
/-- The calls of `sack::validate` for the scoreboard of the flow and for the row of its receiver. -/
theorem sacked : Sacked compiled where
  options := ⟨_, _, _, _, _, _, checked⟩
  scan _ plain := absurd ⟨_, rfl⟩ (plain hosts[1] (by look []))
  senders h mh table is g mg s b kind row := by
    rw [show b = freshSender from (rows h mh table is).2 _ row]
    exact senders h mh g mg s (by simp [Sack.tcpOf, kind])
  receivers := by
    each []
    all_goals
      intro table is
      cases is <;> (look [HostArm.receiversOf, HostArm.tcpRows]; try exact ⟨by scalar_tac, receivers⟩)
  ordered := by
    each []
    all_goals
      intro table is i flow at'
      cases is <;> (rcases i with _ | _ | _ | _ <;> look [] at at' <;> (subst at'; compute [validate.senders.ascends]))
  keys h mh table is := ⟨(rows h mh table is).1, by
    revert h
    each []
    all_goals
      intro is
      cases is <;> simp⟩
  uncredited _ := by compute
answered_premise
table_premises 12#u64
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : Accepted false false false true compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Bbr
