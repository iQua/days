import Proof.Accept.Concrete
import Proof.Accept.Together
import Proof.Accept.SackShortChecks

/-! # The accepted TCP SACK image that stops at 499 ns -/

open DispatchProof.Accept.Sack (tcpOf receivers)
open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
links_premise
untrimmed_premise
unlabelled_premise
/-- **The calls of `sack::validate`**, for the scoreboard of each sender and for each row of the receivers. -/
theorem sacked : Sacked compiled where
  options := ⟨_, _, _, _, _, _, checked⟩
  scan _ plain := absurd ⟨_, rfl⟩ (plain hosts[0] (by look []))
  senders h mh table is g mg s b kind row := by
    rw [show b = freshSender from (rows h mh table is).2 _ row]
    exact senders h mh g mg s (by simp [tcpOf, kind])
  receivers := by
    each []
    all_goals
      intro table is
      cases is
      look [HostArm.receiversOf, HostArm.tcpRows]
    exact ⟨by scalar_tac, receivers⟩
  ordered := by
    each []
    all_goals
      intro table is i flow at'
      cases is
      rcases i with _ | _ <;> look [] at at'
    subst at'
    compute [validate.senders.ascends]
  keys h mh table is := ⟨(rows h mh table is).1, by
    revert h
    each []
    all_goals
      intro is
      cases is
      simp⟩
  uncredited _ := by compute
answered_premise
table_premises 6#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise
/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64), ((2#u64, 0#u64), 40#u64),
    ((5#u64, 2#u64), 40#u64), ((1#u64, 5#u64), 40#u64), ((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64), (4#u64, 1#u64),
    (3#u64, 4#u64), (0#u64, 3#u64)]

notes_are written
table_checks

image_tables_at 499#u64

theorem accepts : Accepted false false false true compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.SackShort
