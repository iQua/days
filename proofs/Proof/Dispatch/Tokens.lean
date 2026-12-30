import Proof.Dispatch.TokenKind
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Sizes

/-! # The token of a queue pair

The timers of a queue pair name a packet of the image, its token, which no handler makes or ends. This file has what the
arms need of it, and the two ways in which the generated code holds the senders of a host. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

/-- A sender table as the host stores it. -/
def keptSenders (gens : stage_index.ProbedTable image.FlowGeneratorState) : alloc.vec.Vec image.FlowGeneratorState :=
  ⟨gens.items⟩

/-- The sender table that the host lends. -/
def lentSenders (gens : alloc.vec.Vec image.FlowGeneratorState) : stage_index.ProbedTable image.FlowGeneratorState :=
  ⟨gens.slice⟩

end DispatchProof.HostArm
