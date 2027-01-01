import Proof.Accept.Together
import Proof.Accept.SackChecks

/-! # Table and port checks for the Sack image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Sack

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
      try exact ⟨by scalar_tac, receivers⟩
  ordered := by
    each []
    all_goals
      intro table is i flow at'
      cases is
      rcases i with _ | _ | _ | _ <;> look [] at at' <;> (subst at'; compute [validate.senders.ascends])
  keys h mh table is := ⟨(rows h mh table is).1, by
    revert h
    each []
    all_goals
      intro is
      cases is
      simp⟩
  uncredited _ := by compute
answered_premise
table_premises 16#u64
notes_premise

end DispatchProof.Accept.Sack
