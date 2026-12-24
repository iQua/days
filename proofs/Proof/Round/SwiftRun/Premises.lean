import Proof.Accept.Images.SwiftShort
import Proof.Dispatch.OnSpec.StageSwiftRun
import Proof.Round.RenoRounds
import Proof.Round.Setup.Workers

/-! # The premises about the image of the run with Swift

The image is that of [SmallSwiftImage.lean](../../Dispatch/SmallSwiftImage.lean) with an earlier stop ([SwiftShort.lean](../../Accept/Images/SwiftShort.lean)): two hosts, each at its
own switch, and one Swift flow. The checks of the validator return for it, as in [StageSwiftWitness.lean](../../Dispatch/OnSpec/StageSwiftWitness.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole
open DispatchProof.OnSpec

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The bound of a time in the checks for Swift. -/
theorem shifted : (1#u64 <<< 56#i32 : Result U64) = ok 72057594037927936#u64 := rfl

/-- Evaluate a check of the Swift group (`Proof/Swift/Funs.lean`). `evaluate` unfolds the functions of the scalar engine only. -/
local macro "check" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  run [RustSwift.validate.swift.validate_receiver_ring_loop, RustSwift.swift.isqrt_u64_domain_loop]
    [RustSwift.validate.swift.validate_receiver_state, RustSwift.validate.swift.validate_receiver_drain,
     RustSwift.validate.swift.validate_receiver_ring, RustSwift.validate.swift.validate_receiver_config_and_pools,
     RustSwift.validate.swift.validate_sender_timers, RustSwift.validate.swift.validate_sender_state,
     RustSwift.validate.swift.validate_sender_status, RustSwift.validate.swift.validate_sender_windows,
     RustSwift.validate.swift.validate_sender_sequences, RustSwift.validate.swift.validate_sender_config,
     RustSwift.validate.senders.timer_token, RustSwift.event.FlowId.Insts.CoreCmpPartialEqFlowId.eq,
     RustSwift.image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, RustSwift.swift.effective_cwnd_q16,
     RustSwift.swift.rx_service_ns, RustSwift.swift.div_ceil_u128, RustSwift.swift.aligned, RustSwift.swift.sqrt_scale,
     RustSwift.swift.isqrt_u64_domain, RustSwift.swift.SWIFT_Q16, RustSwift.swift.SWIFT_NS_PER_SECOND,
     RustSwift.swift.SWIFT_MAX_RX_PACKETS, RustSwift.swift.SWIFT_MAX_TIME_NS, RustSwift.swift.SWIFT_NIC_DECREASE,
     RustSwift.swift.SWIFT_MAX_RX_LEVEL, RustSwift.swift.SWIFT_MAX_CWND_PACKETS, RustSwift.event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
     image.GeneratorStatus.read_discriminant, compiled, shifted, packets, $ls,*])

theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  each []
  unfold Asked
  refine ⟨50000#u64, ?_⟩; compute [shifted]

/-- **The image passes the checks of its Swift pair.** -/
theorem vetted : OnSpec.Vetted compiled := by
  constructor
  · each []
    intro q kind
    cases kind
    refine ⟨3#u32, false, some packets[0], 1#usize, 0#u64, 0#u64, ?_, ?_, ?_⟩
    · check []
    · check []; with_unfolding_all rfl
    · check []
  · each [HostArm.receiversOf]
    refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_self, _, ?_, rfl, some packets[1], 0#usize, 0#usize, ?_, ?_⟩
    · rfl
    · rintro _ ⟨⟩; look []
    · check []

theorem received : DispatchProof.Accept.Attended compiled := by unfold DispatchProof.Accept.Attended; look []
parking_premise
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
  refine ⟨⟨?echoes, ?heard, ?pairs, ?rated, ?windows⟩, ?segments, ?paused, ?waits⟩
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
  case waits => exact parking.sound asked
  case windows => look []

list_premises
extra_premises
table_premises 6#u64
path_premises
sender_premises asked
durations_premise

end DispatchProof.Accept.Swift.Whole
