import Proof.Dispatch.Facts

/-! # The immutable sender fields that name a timer packet -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime DaysExecutor
open Model Completion SwitchArm

/-- The token in the part of a sender that no call changes. -/
def tokenIn : event.FlowId × Transport → Option event.PayloadId
  | (_, .roce token _ _) => some token
  | (_, .hpcc token _ _ _) => some token
  | (_, .swift token ..) | (_, .falcon token ..) => some token
  | _ => none

/-- **The timer of a queue pair carries its token, and so does the departure event of a sender with BBR.** It is a fact about the image. -/
structure Tokens (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop where
  pairs : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenIn (fixedOf g) = some token →
    (image.packetIdentity token.val).kind = .rocePacingTimer
  departs : ∀ h ∈ net.host_states.val, ∀ e ∈ tickersOf (scores h.tcp_receivers), (image.packetIdentity e.2.val).kind = .rocePacingTimer

/-- The senders with BBR of a host are those of the image. -/
theorem Still.departing {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {h : RustTime.image.HostState}
    (host : h ∈ states x.hosts) : ∃ h0 ∈ net.host_states.val, tickersOf (scores h0.tcp_receivers) = tickersOf (scores h.tcp_receivers) := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp host
  have here := congrArg (·[i]?) still.tickers
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at here
  obtain ⟨h0, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
  exact ⟨h0, List.mem_of_getElem? there, eq⟩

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
  exact tokens.pairs h0 first g0 there token (eq ▸ is)

theorem Tokens.departing {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (tokens : Tokens image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {e : event.FlowId × event.PayloadId}
    (is : e ∈ tickersOf (scores h.tcp_receivers)) : (image.packetIdentity e.2.val).kind = .rocePacingTimer := by
  obtain ⟨h0, first, eq⟩ := still.departing host
  exact tokens.departs h0 first e (eq ▸ is)

/-- **The image names the token of each queue pair and of each sender with BBR**, so no new packet has the id of a token. -/
structure Pinned (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop where
  pairs : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenIn (fixedOf g) = some token →
    token.val ∈ initialPayloadIds image
  departs : ∀ h ∈ net.host_states.val, ∀ e ∈ tickersOf (scores h.tcp_receivers), e.2.val ∈ initialPayloadIds image

theorem Pinned.departing {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (pinned : Pinned image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {e : event.FlowId × event.PayloadId}
    (is : e ∈ tickersOf (scores h.tcp_receivers)) : e.2.val ∈ initialPayloadIds image := by
  obtain ⟨h0, first, eq⟩ := still.departing host
  exact pinned.departs h0 first e (eq ▸ is)

theorem Pinned.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (pinned : Pinned image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : token.val ∈ initialPayloadIds image := by
  obtain ⟨h0, first, g0, there, eq⟩ := from_image still host sender
  exact pinned.pairs h0 first g0 there token (eq ▸ is)

end DispatchProof.HostArm
