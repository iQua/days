import Proof.Dispatch.Facts
import Proof.Swift.Validate

/-! # What the validator says of the sources and receivers of an image

The theorems about the steps of a run need facts about the first states of the sources and receivers. Each definition here says that the
checks of the validator returned `Ok` for each of them. `Accept` lists these definitions among the rows of the validator, and `OnSpec`
takes them as premises. The file has no theorem, so neither folder needs the other one for it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open Completion HostArm

/-- **The sender at the place `i` belongs to no stage.** -/
def Unstaged (stages : List (Option image.CollectiveStage)) (i : Nat) : Prop := ∀ w, stages[i]? ≠ some (some w)

/-- **The checks of the validator for the constant sources of the image.** `validate_generators` makes them for each constant source without
    a stage. It checks a compute interval and a message by other rules, and a compute interval does not meet `constant_shape`. `whole` is
    about the data packets of the image, each of which has the size of its source. -/
structure ConstantsAll (im : image.SimulationImage) : Prop where
  checked : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → Unstaged s.stages.val i → ∀ c, g.kind = .Constant c →
    validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining g c = ok (.Ok left) ∧
      ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
        (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (arrivals : T) (active : Bool),
        validate.source.constant_emission read count g c left im.stop_time_ns packets arrivals = ok (.Ok active)
  whole : ∀ q ∈ im.initial_packets.val, ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g →
    Unstaged s.stages.val i → ∀ c, g.kind = .Constant c → g.flow = q.flow →
      validate.source.full_packet q c.packet_size_bytes = ok true

/-- **The checks of the validator for the rate sources of the image**, which `validate_packets` makes (`source::rate`). -/
def RatesAll (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Rate r →
  ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
    (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (ticks : T) (active : Bool),
    validate.source.rate read count g r im.stop_time_ns packets ticks = ok (.Ok active)

/-- **What the validator checks for a run with HPCC.** -/
structure HpccChecked (im : image.SimulationImage) : Prop where
  /-- `validate_hpcc_state` calls the check for each host with Go-back-N receivers, also for those of RoCE. -/
  receivers : ∀ s ∈ im.host_states.val, ∀ rows, s.roce_receivers = some rows → validate.hpcc.wrong_receiver rows = ok none

/-- **What the validator checks of the Swift receivers** (`validate_swift_generator`): each passed its check, against the sender of its flow. -/
structure Vetted (im : image.SimulationImage) : Prop where
  receivers : ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).swift, ∃ h ∈ im.host_states.val, ∃ g ∈ h.generators.val,
    ∃ q, g.flow = r.flow ∧ g.kind = .Swift q ∧ ∃ (token : Option image.PacketDescriptor) (ticks head : Usize),
      (∀ d, token = some d → d ∈ im.initial_packets.val ∧ d.id = r.drain_timer_payload) ∧
      RustSwift.validate.swift.validate_receiver_state q g.bytes_emitted r im.stop_time_ns token ticks head = ok (.Ok ())

/-- The image has no sender with HPCC. -/
def HpccFree (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Hpcc q

/-- The image has no Swift sender. -/
def SwiftFree (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Swift q

end DispatchProof.OnSpec
