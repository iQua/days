import Proof.Accept.Images.SwiftShort
import Proof.Round.RenoRounds
import Proof.Round.Setup.Workers

/-! # The premises about the image of the run with Swift

The image is that of [SmallSwiftImage.lean](../../Dispatch/SmallSwiftImage.lean) with an earlier stop ([SwiftShort.lean](../../Accept/Images/SwiftShort.lean)): two hosts, each at its
own switch, and one Swift flow. The checks of the validator return for it. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- **The image passes the checks of its Swift receiver.** -/
theorem vetted : OnSpec.Vetted compiled := by
  constructor
  each [HostArm.receiversOf]
  refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_self, _, ?_, rfl, some packets[1], 0#usize, 0#usize, ?_, ?_⟩
  · rfl
  · rintro _ ⟨⟩; look []
  · swift_check [compiled, packets]

theorem received : DispatchProof.Accept.Attended compiled := by unfold DispatchProof.Accept.Attended; look []
carded_premise
theorem rates : OnSpec.RatesAll compiled := rates_of (by look [])

theorem constants : OnSpec.ConstantsAll compiled := by
  apply constants_of
  each [List.zipIdx_cons, List.zipIdx_nil]
  left; look []

replies_premise

theorem flag : scalar.image_has_hpcc compiled = ok false := by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem sequenced : Sequenced compiled := by
  constructor
  · each []
    all_goals
      intro same'
      simp
  · look []
theorem bound : Bound compiled := by
  refine ⟨⟨?echoes, ?heard, ?pairs, ?rated, ?windows⟩, ?segments, ?paused, ?ascending⟩
  case segments => look [kindOf]
  case echoes =>
    apply echoes_of
    each []
    intro t kind; simp at kind
  case heard => look []
  case pairs =>
    each []
    intro r kind; simp at kind
  case rated => look []
  case paused =>
    each [pfcOf]
    all_goals
      intro p which
      simp at which
  case ascending => exact carded.ascending
  case windows => look []

list_premises
extra_premises
table_premises 6#u64
path_premises
sender_premises
durations_premise

end DispatchProof.Accept.Swift.Whole
