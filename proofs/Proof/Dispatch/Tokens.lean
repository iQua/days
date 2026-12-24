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

/-- The token in the part of a sender that no call changes. -/
def tokenIn : event.FlowId × Transport → Option event.PayloadId
  | (_, .roce token _ _) => some token
  | (_, .hpcc token _ _ _) => some token
  | (_, .swift token ..) => some token
  | _ => none

/-- **The timer of a queue pair carries its token.** It is a fact about the image. -/
def Tokens (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenIn (fixedOf g) = some token →
    (image.packetIdentity token.val).kind = .rocePacingTimer

/-- The fixed part of a sender is that of a sender of the image. -/
theorem from_image {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {h : RustTime.image.HostState}
    (host : h ∈ states x.hosts) {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) :
    ∃ h0 ∈ net.host_states.val, ∃ g0 ∈ h0.generators.val, fixedOf g0 = fixedOf g := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  exact ⟨h0, first, g0, there, eq⟩

/-- A pair keeps its token, so this holds in every state that the run reaches. -/
theorem Tokens.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (tokens : Tokens image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : (image.packetIdentity token.val).kind = .rocePacingTimer := by
  obtain ⟨h0, first, g0, there, eq⟩ := from_image still host sender
  exact tokens h0 first g0 there token (eq ▸ is)

/-- **The image names the token of each queue pair**, so no new packet has the id of a token. -/
def Pinned (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenIn (fixedOf g) = some token →
    token.val ∈ initialPayloadIds image

theorem Pinned.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (pinned : Pinned image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : token.val ∈ initialPayloadIds image := by
  obtain ⟨h0, first, g0, there, eq⟩ := from_image still host sender
  exact pinned h0 first g0 there token (eq ▸ is)

end DispatchProof.HostArm
