import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.SwiftDrain
import Proof.Dispatch.Vouched
import Proof.Swift.Validate

/-! # What the specification of Swift asks of a receiver, in the whole run

The theorems about a step of a Swift receiver need the receiver in a valid state (`RingInv`). The checks of the validator (`Vetted`) give
it for the first state, and the shipped steps keep the configuration of the receiver (`on_data_setup`, `on_drain_setup`). The state of a
Swift sender is a case of `PairStands`, as for each queue pair. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv RingInv senderConfigOf senderStateOf receiverConfigOf receiverStateOf)

/-- **The checks of the validator put each Swift receiver in a valid state**: the check of the receiver (`Vetted`) and the one of the
    configuration of the sender. -/
theorem Vetted.rings {im : image.SimulationImage} (vetted : Vetted im)
    (config : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind = .Swift q →
      ∃ hops, RustSwift.validate.swift.validate_sender_config q hops im.stop_time_ns = ok (.Ok ())) :
    ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).swift, RingInv r := by
  intro s host r mem
  obtain ⟨h, inH, g, inG, q, _, kind, _, _, _, _, state⟩ := vetted.receivers s host r mem
  obtain ⟨_, config⟩ := config h inH g inG q kind
  obtain ⟨valid, _⟩ := SwiftProof.validate_sender_config_sound q _ _ config
  unfold SwiftSpec.validSenderConfig at valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact (SwiftProof.validate_receiver_state_sound q _ r _ _ _ _ ⟨valid.2.1, valid.2.2.1⟩ valid.2.2.2.1 state).2.2.1

/-- What a Swift receiver never changes: its flow, its configuration and the packet of its drain timer. -/
def setup (r : image.SwiftReceiverState) : event.FlowId × SwiftSpec.ReceiverConfig × event.PayloadId :=
  (r.flow, receiverConfigOf r, r.drain_timer_payload)

/-- **The Swift receiver `r` of a run is in a valid state**, and the image gave it its configuration. -/
def Ringed (net : image.SimulationImage) (r : image.SwiftReceiverState) : Prop :=
  RingInv r ∧ ∃ s ∈ net.host_states.val, ∃ r₀ ∈ (receiversOf s).swift, setup r = setup r₀

/-- Data does not change the configuration of the receiver. -/
theorem on_data_setup {r : image.SwiftReceiverState} {stop now size : U64} {header : image.SwiftDataHeader} :
    Sizes.Holds (swift.on_data r stop now size header) fun v => setup v.2 = setup r := by
  have one : Sizes.Holds (swift.reserve_rx_pool r stop now size) fun v => setup v.2 = setup r := by
    unfold swift.reserve_rx_pool; dsimp only; unwind; all_goals rfl
  have two : ∀ (r : image.SwiftReceiverState) psn, Sizes.Holds (swift.apply_gbn_receive r now psn size)
      fun v => setup v.2 = setup r := by
    intro r psn; unfold swift.apply_gbn_receive; unwind; all_goals rfl
  unfold swift.on_data
  unwind
  all_goals first
    | rfl
    | exact one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›
    | (have last := ‹(ite _ (ok _) (ok _) : Result image.SwiftReceiverState) = ok _›
       split at last <;> (cases same last
                          exact (two _ _ _ ‹swift.apply_gbn_receive _ _ _ _ = ok _›).trans
                            (one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›)))

/-- A drain does not change the configuration of the receiver. -/
theorem on_drain_setup {r : image.SwiftReceiverState} {stop now : U64} :
    Sizes.Holds (swift.on_drain r stop now) fun v => setup v.2 = setup r := by
  unfold swift.on_drain
  dsimp only
  unwind
  all_goals rfl

end DispatchProof.OnSpec
