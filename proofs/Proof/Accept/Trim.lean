import Proof.Accept.Together
import Proof.Accept.TrimChecks

/-! # The image Trim is accepted

`image_accepted` is the theorem. The image is that of `configs/roce/trim.toml`. The calls for trimming are in [TrimChecks](TrimChecks.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Trim

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
links_premise
unsacked_premise
unlabelled_premise
theorem trimmed : ∃ config, Trimmed compiled config :=
  ⟨some config, .whole trims all_alike (fun _ is => Option.some.inj is ▸ admits) no_marks (by look [])⟩
/-- The high queues are empty. -/
theorem queued : Queued compiled := by
  unfold Queued
  each []
  all_goals
    intro port is
    simp only [image.SwitchQueueState.trim_state, ok.injEq, Option.some.injEq] at is
    subst is
    compute
answered_premise
table_premises 14#u64
/-- The third loop notes the hops of a cut packet. -/
theorem noted : ∃ last, Noted compiled last := by
  refine ⟨?last, Unit, Unit, Unit, answers _ _ (.Ok ()), answers _ _ (alloc.vec.Vec.new _), (), (), ?first, ?second, some config, by simp [compiled], ?one, ?two, trims, ?three⟩
  note_loops
  case three =>
    compute [answers, noting, Notes.put, note, leastAt, config]
    rfl
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false true compiled last := by accepted

end DispatchProof.Accept.Trim
