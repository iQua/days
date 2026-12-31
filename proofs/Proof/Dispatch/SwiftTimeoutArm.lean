import Proof.Dispatch.SwiftTokens
import Proof.Dispatch.TcpTimeoutArm

/-! # The host timeout in a run with Swift

The Swift dispatcher takes the timer of a Swift pair first and sends every other timer to the
common dispatcher. The arm has two parts. A timer with the packet of a queue pair renews that pair.
Any other timer goes to the TCP handler, which looks for its sender by the id of the timer and
never reads the packet. That packet may be gone. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open TcpTimeout (timeouts)

variable {sentBits : SentBits}

/-- The timer has the packet of a queue pair. -/
def Paired (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) (a : Raw) : Prop :=
  Ticks image a ∧ ∃ u, loaded a.payload.val = some u ∧ (u.2.kind = .SwiftPacingTimer ∨ Token false u.2.kind)

/-- **What a host timeout does in a run with Swift.** -/
abbrev SwiftTimeout (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) : Body (family (Role Kept)) :=
  Split (fun _ a _ => Paired image loaded a) (Alarms image (Renews (tokenFlow image) anyQp)) (Queues image timeouts)

/-- **The arm of `HostRetransmissionTimeout` in a run with Swift**, which may also have RoCE and TCP.
    It admits no HPCC. -/
theorem swift_host_timeouts {SPRAY TRIM : Bool} {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (tokens : Tokens image net) (sprayer : Sprayer SPRAY net)
    (nodes : net.nodes.val.length = image.nodes.length)
    (enters : Into.Enters d (Into.swiftly SPRAY TRIM))
    (start : SwiftLoaded image fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (listed : Listed image fix.identity)
    (spares : ∀ {net flow sel position g a new}, anyQp net flow sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (one : OneSender net) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun (d.only fun _ _ a => ¬TimedBy image fix.loaded .FalconPacingTimer a) image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout (SwiftTimeout image fix.loaded) reached)
    (buf : TimerBuffer (d.only fun _ _ a => ¬TimedBy image fix.loaded .FalconPacingTimer a) (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (SwiftTimeout image fix.loaded) fix.marks .HostRetransmissionTimeout := by
  have common : Into.RoutesFor d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false SPRAY) Into.Common :=
    Into.commonly enters Into.timeout
  refine Arm.split (on := fun _ _ a => Paired image fix.loaded a) (fun _ _ _ _ => .rfl) ?_ ?_
  · refine queue_pair_timeouts owned ids oracle distinct tokens (fun {x _ _ _ _ _ _} there live due real host ran => ?_) listed spares
      (run.only fun _ _ on call => .inl ⟨on, call⟩) (buf.only _) held rest'
    obtain ⟨⟨ticks, u, loaded, kind⟩, ran⟩ := Driver.only_ran ran
    obtain ⟨_, ran⟩ := Driver.only_ran ran
    obtain ⟨u', e, loaded', stored, eq, _⟩ := start.token away run there ticks
    obtain rfl := Option.some.inj (loaded.symm.trans loaded')
    rw [← eq] at kind
    rcases kind with swift | token
    · exact ⟨_, x, rfl, ⟨e, stored, by simp [swift, kindOf]⟩, .refl x,
        .swift (Into.swift_timeout enters (hosted_by host.symm) due real.store stored swift ran)⟩
    · obtain ⟨blank, empty, ran⟩ := common (.timeout due real.store fun e' stored' => by
        obtain rfl := Option.some.inj (stored.symm.trans stored')
        rcases token with kind | ⟨_, kind⟩ <;> simp [kind]) ran
      obtain ⟨z, same, ran⟩ := dispatched real stored token (run.still there).plain (by simp) ran
      exact ⟨blank, z, empty, ⟨e, stored, by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf]⟩, same, ran⟩
  · refine tcp_timeouts owned ids oracle distinct listed tokens nodes (fun {x _ _ _ a _ _} there _ due real ran => ?_) sprayer
      (fun there => has_table (run.still there).form) one small filled starts sized (run.only fun _ _ off call => .inr ⟨off, call⟩)
      (buf.only _) held rest'
    obtain ⟨off, ran⟩ := Driver.only_ran ran
    obtain ⟨outside, ran⟩ := Driver.only_ran ran
    -- A stored packet of a pair is a timer packet of the image, so it is the loaded one.
    have other : ∀ e, packets x a.payload.val = some e → ¬(e.descriptor.kind = .SwiftPacingTimer ∨ Token false e.descriptor.kind) := by
      intro e stored pair
      have ticks : (image.packetIdentity a.payload.val).kind = .rocePacingTimer := by
        rw [listed.packet (run.known there _ _ (identity_whole stored (by rcases pair with kind | kind | ⟨_, kind⟩ <;> rw [kind] <;> decide)))]
        rcases pair with kind | kind | ⟨_, kind⟩ <;> simp [factsOf, kind, kindOf]
      obtain ⟨u, e', loaded, stored', eq, _⟩ := start.token away run there ticks
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      exact off ⟨ticks, u, loaded, eq ▸ pair⟩
    obtain ⟨blank, empty, ran⟩ := common (.timeout due real.store fun e stored =>
      ⟨fun is => other e stored (.inl is), fun is => by
        have ticks : Ticks image a := by
          unfold Ticks
          rw [listed.packet (run.known there _ _ (identity_whole stored (by rw [is]; decide)))]
          simp [factsOf, is, kindOf]
        obtain ⟨u, e', loaded, stored', eq, _⟩ := start.token away run there ticks
        obtain rfl := Option.some.inj (stored.symm.trans stored')
        exact outside ⟨ticks, u, loaded, eq ▸ is⟩⟩) ran
    exact ⟨blank, empty, dispatched_tcp real (HPCC := false) (fun e stored token => other e stored (.inr token)) ran⟩

/-- What the scheduling results need of this arm. -/
theorem swift_host_timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {loaded : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (SwiftTimeout image loaded) :=
  (timeouts_lawful machine).split (tcp_timeouts_lawful machine)

end DispatchProof.HostArm
