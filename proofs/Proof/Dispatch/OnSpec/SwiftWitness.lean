import Proof.Dispatch.OnSpec.SwiftRun
import Proof.Dispatch.SwiftImageWitness

/-! # One compiled image meets the premises of the theorem about a run with Swift

The image is the one of [SwiftImageWitness.lean](../SwiftImageWitness.lean): the compiler makes it from
`tests/swift_image_witness.toml`, one Swift pair between two hosts. Here the four checks of the validator run on its sender
and on its receiver, and each returns `Ok`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Small.Swift

/-- Decide a fact about the lists of the image. -/
local macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [compiled, vec_val, slice_val', nodes,
    hosts, switches, flows, packets, links, channels, events, $ls,*] $[$loc]?)

attribute [local congr] lazy
set_option maxHeartbeats 400000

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

/-- **The image passes the checks of its Swift pair.** The counts are those of the image: three hops, one pacing event at
    time 0, no timeout and no drain event. -/
theorem vetted : OnSpec.Vetted compiled := by
  constructor
  · intro s ms g mg q kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
    refine ⟨3#u32, false, some packets[0], 1#usize, 0#u64, 0#u64, ?_, ?_, ?_⟩
    · check []
    · check []; with_unfolding_all rfl
    · check []
  · intro s ms r mr
    look [] at ms
    rcases ms with rfl | rfl <;> look [HostArm.receiversOf] at mr
    subst mr
    refine ⟨hosts[0], by look [], _, by look [hosts]; rfl, _, ?_, rfl, some packets[1], 0#usize, 0#usize, ?_, ?_⟩
    · rfl
    · rintro _ ⟨⟩; look []
    · check []

/-- **The premises of `swift_run_on_spec` about the image hold together.** -/
theorem spec_premises : SwiftApproved compiled ∧ OnSpec.Checked compiled ∧ OnSpec.HpccFree compiled := by
  have none' : ∀ h ∈ compiled.host_states.val, ∀ g ∈ h.generators.val, (∀ c, g.kind ≠ .Constant c) ∧ ∀ r, g.kind ≠ .Rate r := by look []
  exact ⟨approved, {
    recovery := .bare fun h mem => by look [] at mem; rcases mem with rfl | rfl <;> rfl
    hpcc := fun on => absurd (approved.flag.symm.trans on) (by simp)
    vetted := vetted
    constants := ⟨fun h mh i g at' _ c is => absurd is ((none' h mh g (List.mem_of_getElem? at')).1 c),
      fun _ _ h mh i g at' _ c is => absurd is ((none' h mh g (List.mem_of_getElem? at')).1 c)⟩
    numbered := .of (by decide +kernel)
    rates := fun h mh g mg r is => absurd is ((none' h mh g mg).2 r)
    stages := .flat (by look [])
    silent := by unfold OnSpec.Silent; look [] }, by unfold OnSpec.HpccFree; look []⟩

end DispatchProof.Small.Swift
