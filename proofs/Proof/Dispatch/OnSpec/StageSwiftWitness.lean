import Proof.Accept.Together
import Proof.Accept.Images.StagesSwift
import Proof.Dispatch.OnSpec.StageWitness
import Proof.Dispatch.OnSpec.StageSwiftRun
import Proof.Dispatch.SwiftImageWitness

/-! # A compiled image with stages and a Swift sender

[StagesSwift.toml](../../../../tests/accept/StagesSwift.toml) has a broadcast over three hosts with RoCE, and one Swift flow. The middle
host forwards the data, so its pair waits for them, and the same host has the Swift sender. `image_accepted` says that the validator accepted the image, and
`resting_run` that no shipped run from it has a packet of a pair that waits. No rate source is in the image, so `rates_all` holds for it because
there is nothing to check. No whole run is evaluated. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.StagesSwift
open DispatchProof.OnSpec

attribute [local congr] lazy
set_option maxHeartbeats 4000000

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
     image.GeneratorStatus.read_discriminant, compiled, Small.Swift.shifted, packets, $ls,*])

theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  each []
  all_goals
    unfold Asked
    first
      | (refine ⟨fun _ _ => ?_, fun s back found => ?_⟩
         · compute
         · simp [scalar.selective.find_sender_mut] at found; done)
      | (refine ⟨50000#u64, ?_⟩; compute [Small.Swift.shifted]; done)

/-- **The image passes the checks of its Swift pair.** -/
theorem vetted : OnSpec.Vetted compiled := by
  constructor
  · each []
    all_goals
      intro q kind
      first
        | (cases kind; done)
        | (cases kind
           refine ⟨3#u32, false, some packets[1], 1#usize, 0#u64, 0#u64, ?_, ?_, ?_⟩
           · check []
           · check []; with_unfolding_all rfl
           · check [])
  · each [HostArm.receiversOf]
    all_goals
      refine ⟨hosts[1], List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self, _, ?_, rfl, some packets[2], 0#usize, 0#usize, ?_⟩
      · rfl
      · check []

theorem recovery : OnSpec.Recovery compiled := by apply OnSpec.Recovery.bare; look []
theorem rates : OnSpec.Rates compiled := rates_of (by look [])

theorem constants : OnSpec.Constants compiled := by
  apply constants_of
  each []
  all_goals left; look []

theorem answered : ∀ s ∈ compiled.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
    ∃ t ∈ compiled.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf compiled g.flow = some f →
      ∃ bytes caused, validate.packets.reply (reads (replyBytes compiled)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
  apply answered_of
  each [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded]
  all_goals
    look [replyBytes, HostArm.receiversOf, HostArm.recorded]
    try compute [reads, replyBytes, HostArm.receiversOf, HostArm.recorded]

theorem flag : scalar.image_has_hpcc compiled = ok false := by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem heard : Heard compiled := by
  unfold Heard
  each [HostArm.receiversOf]
  all_goals
    try intro same'
    first
      | exact absurd same' (by decide)
      | exact ⟨0#u64, by compute⟩
      | (compute; done)
theorem sequenced : Sequenced compiled := by
  constructor
  · each []
    all_goals
      intro same'
      first
        | exact absurd same' (by decide)
        | (simp; done)
        | (refine .inr ⟨⟨_, rfl⟩, sequenced_of (im := compiled) ?_ ?_⟩
           · look [segmentsOf]
           · compute [segmentsOf, TcpProof.Bank.Model.iterator])
  · look []
theorem bound : Bound compiled := by
  constructor
  · look [kindOf]
  · apply echoes_of
    each []
    all_goals
      intro t kind
      first
        | (simp at kind; done)
        | (cases kind; look []; try compute)
  · look []
    try compute
  · each []
    all_goals
      intro r kind
      first
        | (simp at kind; done)
        | (cases kind
           refine ⟨?_, ?_, ?_⟩
           · first
               | (simp [validate.qp.mode, not_none]; done)
               | (compute [none_none, Dcqcn.one, lit_sat, last_u64]; done)
           · compute [Dcqcn.times, Dcqcn.one, lit_sat]
           · unfold validate.dcqcn.controller_state
             simp only [Dcqcn.scale]
             compute [Dcqcn.one, lit_sat])
  · look []
  · look []
  · each [pfcOf]
    all_goals
      intro p which
      first
        | (simp at which; done)
        | (cases which
           refine quiet_port ?_ (by look [Small.eight])
           each []
           all_goals
             intro i h
             have cases8 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
             rcases cases8 with e | e | e | e | e | e | e | e <;> simp [PfcControl.Threshold.Valid, PfcControl.Threshold.monitor, Small.eight, e])
  · each []
    all_goals
      intro l has
      first
        | (simp at has; done)
        | (cases has
           exact quiet_link (by look [Small.eight]) (by look [Small.eight]) (by look []))

/-- No host has a Swift receiver and a sender of its flow. -/
theorem sided : HostArm.OneSided compiled := by unfold HostArm.OneSided; look [HostArm.receiversOf]

theorem drained : Drained compiled := by unfold Drained; look [HostArm.receiversOf]

theorem ticks : false = false ∧ false = false ∧ (∀ d ∈ compiled.initial_packets.val, d.kind ≠ .HpccPacingTimer) ∧ HostArm.OneSided compiled ∧
    Drained compiled := ⟨rfl, rfl, by look [], sided, drained⟩

list_premises
extra_premises
table_premises 10#u64
notes_premise
path_premises
staging_premise
startable_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false true compiled last := by accepted
/-- The image has no rate source, so there is nothing to check. -/
theorem rates_all : OnSpec.RatesAll compiled := fun h inS g inG r kind =>
  absurd kind ((by look [] : ∀ h ∈ compiled.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind ≠ .Rate r) h inS g inG r)

/-- **No state of a shipped run from this image has a packet of a pair that waits for its stage.** -/
theorem resting_run {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {x final : Rust}
    {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} (start : Start.Starts compiled mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides compiled x log).setting.image}
    (o : Driven (Start.first false false c d sides compiled x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first false false c d sides compiled x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, OnSpec.Resting (Start.first false false c d sides compiled x log).setting s ∧ f.parent ∈ s.pending ∧
      f.input = s.localState f.node := by
  obtain ⟨_, a⟩ := image_accepted
  obtain ⟨_, _, p⟩ := a.premises.1
  intro f mem
  obtain ⟨s, rests, _, rest⟩ := OnSpec.swift_resting p a.recovery startable start o run f mem
  exact ⟨s, rests, rest⟩

end DispatchProof.Accept.StagesSwift
