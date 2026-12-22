import Proof.Dispatch.Open
import Proof.Dispatch.StartSwift
import Proof.Dispatch.SwiftArrivals
import Proof.Dispatch.SwiftPacingArm
import Proof.Dispatch.SwiftReady
import Proof.Dispatch.SwiftTimeoutArm

/-! # The nine arms of a run with Swift

The driver of a run with Swift sends most calls to the common dispatcher (`Into.Common`). On these
calls it is a `Worker`, so each arm of a run without Swift holds for them. Four handlers have calls
of Swift too: the arrival at a host, its two timers, and its transmitter, which stamps a Swift
packet. `swiftBodies` are the bodies of the nine arms, and `SwiftOpen.proves` proves them. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- The bodies of the nine arms in a run with Swift. Five are those of a run without it. -/
noncomputable def swiftBodies (r : Setting HeapT M A Y) : model.TransitionHandler → Body Rows
  | .HostTxReady => Serves r.image (writing stamped r.port)
  | .HostRemoteArrival => Answers r.image (swiftReplies r.values.content r.values.carried)
  | .HostRetransmissionTimeout => SwiftTimeout r.image r.values.loaded
  | .HostPacingTimer => Queues r.image (SwiftPaces r.image r.values.timed)
  | h => bodies r h

/-- **What a run with Swift needs of the arms.** -/
structure SwiftOpen (m : Machine r) (t : Tables r.d r.image) : Prop extends Shared m t where
  enters : Into.Enters r.d Into.swiftly
  hpcc : r.HPCC = false
  tokens : SwiftLoaded r.image r.values.loaded
  /-- The token of each Swift pair is a timer packet of the image. -/
  pairs : SwiftTokens r.image r.net
  /-- So is the packet of each drain timer. -/
  drains : DrainTokens r.image r.During
  /-- No host sends the flow of its own Swift receiver. -/
  apart : OneSided r.net
  relayed : Relayed r.image r.net
  /-- No packet has a chosen path. -/
  unsprayed : ∀ p, Wiring.chosen (pathsOf r.values.chosen) p = none

/-- **The driver of a Swift run is a worker** on the common calls. -/
noncomputable def SwiftOpen.worker {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) : Worker r where
  d := r.d.only Into.Common
  routed := by rw [o.hpcc, o.packetArrival.plain.spray]; exact fun without => Into.common_routes o.enters without
  buffer := m.buffer.only Into.Common
  held := rfl
  rest := rfl

/-- **An arm whose calls are all common** is the arm of a run without Swift. -/
theorem SwiftOpen.common {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) {choice : Choice Rows}
    {arm : model.TransitionHandler} {body : Body Rows} (one : Shares r choice arm body)
    (every : ∀ {x n a}, handler arm = ((descriptor n).kind, kind a.kind) → Into.Common x n a) : Proves m choice arm body :=
  ⟨one.protocol, one.lawful, fun run => by
    have part : HandlesAt (m.buffer.only Into.Common) r.image body r.values.marks arm :=
      one.handles o.worker (run.only fun _ _ _ call => call)
    intro x shown before n h a old children slot
    exact HandlesCase.all (HandlesAt.part part fun _ _ _ _ call => call) fun _ _ _ role => every role⟩

/-- A switch has only common calls. -/
theorem switch_common {x : Rust} {n : RustTime.image.NodeDescriptor} {a : Raw} {k : EventKind}
    (role : (NodeKind.switch, k) = ((descriptor n).kind, kind a.kind)) : Into.Common x n a := by
  refine .switch ?_
  have is := (Prod.mk.inj role).1
  change _ = EventProof.role n.kind at is
  cases k : n.kind with
  | Switch => rfl
  | Host => rw [k] at is; cases is

/-- A pending packet timer has no course. -/
theorem Mapped.away {t : Tables r.d r.image} (o : Mapped r t) (p : Nat) (ticks : (r.image.packetIdentity p).kind = .rocePacingTimer) :
    r.course p = [] := by
  rw [o.course]; unfold Wiring.courseOf; rw [ticks]

/-- **The transmitter of a host**, which stamps a Swift packet. -/
theorem SwiftOpen.ready {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) :
    Proves m r.port.choice .HostTxReady (Serves r.image (writing stamped r.port)) := by
  refine ⟨Serves.protocol m.ids m.oracle, Serves.lawful (port := writing stamped r.port) s, fun run => ?_⟩
  have wired := wired o.declared m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.mapped.wiring (o.covered (stored run))
  have lone : Lone r.image r.course r.values.sent r.During :=
    { first := fun declared host next => by
        rw [o.mapped.course] at next ⊢; exact o.relayed.first o.unsprayed declared host next
      filled := fun there => o.accepted.filled (run.still there) }
  have hpcc := o.hpcc
  have spray := o.packetArrival.plain.spray
  have enters := o.enters
  have listed := o.listed
  clear o
  obtain ⟨c, d, image, net, HPCC, SPRAY, fits, good, course, x₀, events, log⟩ := r
  change HPCC = false at hpcc
  change SPRAY = false at spray
  subst hpcc spray
  intro x shown before n h a old children slot
  exact swift_ready_handles m.owned m.ids m.distinct enters lone wired listed run m.buffer rfl rfl

/-- **The arrival of a packet at a host.** -/
theorem SwiftOpen.arrival {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) {choice : Choice Rows} :
    Proves m choice .HostRemoteArrival (Answers r.image (swiftReplies r.values.content r.values.carried)) := by
  refine ⟨Answers.protocol m.ids m.oracle, Answers.lawful swiftReplies_once, fun run => ?_⟩
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have shared := remote_arrival m (choice := choice) o.accepted o.listed o.mapped o.remoteArrival
  have replies : r.replies = hostReplies false r.values.content r.values.carried := by unfold Setting.replies; rw [o.hpcc]
  rw [replies] at shared
  have common : HandlesAt (m.buffer.only Into.Common) r.image (Answers r.image (hostReplies false r.values.content r.values.carried))
      r.values.marks .HostRemoteArrival := shared.handles o.worker (run.only fun there call on part =>
    foreign_answers run there call.least.1 call.role on part)
  have fits : Fits r.image r.net r.During := ⟨o.accepted.arenas,
    fun h host g sender q kind => o.accepted.steady h host g sender _ (by simp only [tokenOf, fixedOf, kind]),
    fun h host g sender q kind => o.accepted.steady h host g sender _ (by simp only [tokenOf, fixedOf, kind]),
    OneSender.lone o.accepted.one⟩
  have returns := o.mapped.returns o.accepted o.listed
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.packetArrival.plain.spray]
  rw [facts] at run
  intro x shown before n h a old children slot
  refine swift_arrivals run m.buffer common ?_ ?_ ?_ ?_
  · exact swift_data_arrival m.owned m.ids m.distinct o.enters o.listed returns o.remoteArrival.sized
      swiftReplies.data run fits o.drains m.buffer rfl rfl
  · exact swift_feedback_arrival m.owned m.ids m.distinct o.enters (fun there => (still there).scaled)
      swiftReplies.feedback swiftReplies_once o.listed o.remoteArrival.armed run fits o.pairs m.buffer rfl rfl
  · exact swift_pause_frame (base := hostReplies false r.values.content r.values.carried) m.owned m.ids m.distinct o.enters o.listed
      swiftReplies.reopened run fits o.accepted.steady o.pairs m.buffer rfl rfl fun does => ⟨.pause, does⟩
  · exact swift_credit_return (base := hostReplies false r.values.content r.values.carried) m.owned m.ids m.distinct o.enters o.listed
      swiftReplies.reopened run fits o.accepted.steady o.pairs m.buffer rfl rfl fun does => ⟨.credit, does⟩

/-- **The timeout of a host.** -/
theorem SwiftOpen.expiry {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) {choice : Choice Rows} :
    Proves m choice .HostRetransmissionTimeout (SwiftTimeout r.image r.values.loaded) := by
  refine .of_arm ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)) (swift_host_timeouts_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.packetArrival.plain.spray]
  rw [facts] at run
  exact swift_host_timeouts m.owned m.ids m.oracle m.distinct o.accepted.count o.enters o.tokens o.mapped.away o.listed any_spares
    o.accepted.one o.accepted.small (fun there => o.accepted.filled (still there)) (fun there => o.mapped.sender o.listed (still there))
    o.timeout.sized run m.buffer rfl rfl

/-- **The pacing timers of a host.** -/
theorem SwiftOpen.ticking {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) {choice : Choice Rows} :
    Proves m choice .HostPacingTimer (Queues r.image (SwiftPaces r.image r.values.timed)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (swift_pacing_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.packetArrival.plain.spray]
  rw [facts] at run
  exact swift_pacing_arm m.owned m.ids m.oracle m.distinct o.listed o.accepted.count o.accepted.small o.enters o.tokens o.mapped.away o.apart
    (fun there at' one two same => (OneSender.still o.accepted.one (still there) at' at' one two same).2) o.accepted.steady o.staffed
    o.pacing.ways (fun there => o.mapped.opener o.listed (still there)) (fun there => o.accepted.filled (still there)) o.accepted.one
    o.pacing.timers o.pacing.sized run m.buffer rfl rfl

/-- **The nine arms of a run with Swift.** -/
theorem SwiftOpen.proves {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) :
    ∀ h, Proves m r.port.choice h (swiftBodies r h)
  | .HostTxComplete => o.common (o.arms s .HostTxComplete nofun nofun) fun role => .done (by
      have := (Prod.mk.inj role).2; rename_i a; cases k : a.kind <;> simp [k, kind] at this ⊢)
  | .HostPacketArrival => o.common (o.arms s .HostPacketArrival nofun nofun) fun role => .source (by
      have := (Prod.mk.inj role).2; rename_i a; cases k : a.kind <;> simp [k, kind] at this ⊢)
  | .SwitchTxComplete => o.common (o.arms s .SwitchTxComplete nofun nofun) switch_common
  | .SwitchTxReady => o.common (o.arms s .SwitchTxReady nofun nofun) switch_common
  | .SwitchRemoteArrival => o.common (o.arms s .SwitchRemoteArrival nofun nofun) switch_common
  | .HostTxReady => o.ready s
  | .HostRemoteArrival => o.arrival
  | .HostRetransmissionTimeout => o.expiry s
  | .HostPacingTimer => o.ticking s

/-- **The run of the shipped driver with Swift, from its nine arms.** -/
theorem SwiftOpen.assembled {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image r.port.choice (Dispatched (swiftBodies r)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Assembly.assembled m (o.proves s) w

end DispatchProof.Assembly
