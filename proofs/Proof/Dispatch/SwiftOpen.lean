import Proof.Dispatch.SwiftBodies
import Proof.Dispatch.OnSpec.Prefix

/-! # The nine arms of a run with Swift

The driver of a run with Swift sends most calls to the common dispatcher (`Into.Common`). On these
calls it is a `Worker`, so each arm of a run without Swift holds for them. Four handlers have calls
of Swift too: the arrival at a host, its two timers, and its transmitter, which stamps a Swift
packet. `swiftBodies` are the bodies of the nine arms, and `SwiftOpen.proves` proves them. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Facts used only at the current call, supplied from the checked
    initial image and the prefix that ends at that call. -/
structure FalconReady (r : Setting HeapT M A Y) : Prop where
  alarms : ∀ {s}, Prior r (swiftBodies r) s → AlarmSupport r.image r.net r.values.marks r.values.loaded r.d.cut s
  frames : ∀ {s}, Prior r (swiftBodies r) s → Supported r.image r.net r.values.marks r.d.cut s
  feedback : ∀ {s}, Prior r (swiftBodies r) s → ReplySupport r.image r.values.marks r.d.cut s
  due : ∀ {s}, Prior r (swiftBodies r) s → AckSupport r.image r.net s

/-- **What a run with Swift needs of the arms.** -/
structure SwiftOpen (m : Machine r) (t : Tables r.d r.image) : Prop extends Shared m t where
  enters : Into.Enters r.d (Into.swiftly r.SPRAY r.TRIM)
  hpcc : r.HPCC = false
  stop : r.image.stopTimeNs = r.net.stop_time_ns.val
  pins : FalconPins r.net r.values.loaded
  acks : AckTokens r.image r.During
  falcon : FalconReady r
  tokens : SwiftLoaded r.image r.values.loaded
  /-- The packet of each drain timer is a timer packet of the image. -/
  drains : DrainTokens r.image r.During
  relayed : Relayed r.image r.net
  /-- The paths that the hosts choose go over switches. -/
  steers : ChosenRelayed r.image r.net (pathsOf r.values.chosen)

/-- **The driver of a Swift run is a worker** on the common calls. -/
noncomputable def SwiftOpen.worker {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) : Worker r where
  d := r.d.only Into.Common
  routed := by rw [o.hpcc]; exact fun without => Into.common_routes o.enters without
  common := .inr (by
    intro x n a old y out e role ran stored
    have due := arrives role
    cases (Driver.only_ran ran).1 with
    | switch here => have := hosted_by (Prod.mk.inj role).1; rw [here] at this; cases this
    | arrival _ carries =>
      obtain ⟨_, e', stored', free⟩ := carries
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      cases k : e.descriptor.kind <;> simp [k, Into.Foreign, falconPacket, kindOf] at free ⊢
    | source due' | done due' | timer due' | timeout due' => rw [due] at due'; cases due')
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

/-- **The transmitter of a host**, which stamps a Swift packet. -/
theorem SwiftOpen.ready {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) :
    Guarded m (wakeChoice r.port) (swiftBodies r) .HostTxReady := by
  have picks : wakeChoice (writing stamped r.port) = wakeChoice r.port := by
    unfold wakeChoice
    congr 1
    funext n a input
    simp only [Port.choice]
    cases input.privateState.layout <;> rfl
  refine ⟨Wakes.protocol m.ids m.oracle, picks ▸ Wakes.lawful (port := writing stamped r.port) stamped_writes s, fun run => ?_⟩
  have first : Lone r.image r.course r.values.sent r.During :=
    { first := fun declared host next => by
        rw [o.mapped.course] at next ⊢; exact o.relayed.first o.steers declared host next
      filled := fun there => o.accepted.filled (run.still there) }
  intro x₁ x₂ s₁ n₁ h₁ a₁ old₁ children₁ slot₁
  exact wake_handles (HPCC := r.HPCC) m.owned m.ids m.oracle m.distinct stamped_writes (by rw [o.hpcc]; exact nofun)
    first (by rw [o.hpcc]; exact swift_ready_routes o.enters) (o.wired m) o.listed o.accepted.count o.accepted.small
    o.accepted.steady o.accepted.one o.packetArrival.sprayer o.packetArrival.sized (fun there => o.accepted.filled (run.still there)) o.falcon.frames run
    m.buffer rfl rfl

/-- **The arrival of a packet at a host.** -/
theorem SwiftOpen.arrival {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) {choice : Choice Rows} :
    Guarded m choice (swiftBodies r) .HostRemoteArrival := by
  refine ⟨Answers.protocol m.ids m.oracle, Answers.lawful (swiftReplies_once falconAnswers_once), fun run => ?_⟩
  have shared := remote_arrival m (choice := choice) o.accepted o.listed o.mapped o.remoteArrival
  have replies : r.replies = hostReplies false r.values.content r.values.carried := by unfold Setting.replies; rw [o.hpcc]
  rw [replies] at shared
  have common : HandlesAt (m.buffer.only Into.Common) r.image (Answers r.image (hostReplies false r.values.content r.values.carried))
      r.values.marks .HostRemoteArrival := shared.handles o.worker (run.only fun there call on part =>
    foreign_answers run there call.least.1 call.role on part)
  have fits : Fits r.image r.net r.During := ⟨o.accepted.arenas,
    fun h host g sender q kind => o.accepted.steady.pairs h host g sender _ (by simp only [tokenIn, fixedOf, kind]),
    fun h host g sender q kind => o.accepted.steady.pairs h host g sender _ (by simp only [tokenIn, fixedOf, kind]),
    OneSender.lone o.accepted.one⟩
  have returns := o.mapped.returns o.accepted o.listed
  have begin' := o.remoteArrival.starting o.accepted o.listed o.mapped run
  intro x₁ x₂ s₁ n₁ h₁ a₁ old₁ children₁ slot₁
  refine swift_arrivals (falcon := falconRepliesOf r) run m.buffer common ?_ ?_ ?_
  · exact swift_data_arrival m.owned m.ids m.distinct o.enters o.packetArrival.sprayer o.listed returns o.remoteArrival.sized
      swiftReplies.data run fits o.drains m.buffer rfl rfl
  · exact swift_feedback m.owned m.ids m.distinct o.enters swiftReplies.feedback (swiftReplies_once falconAnswers_once) o.listed o.remoteArrival.armed
      run fits begin' o.remoteArrival.sized m.buffer rfl rfl
  · intro x y before n h a old children slot prior eq step sync wf live mem owner role call read ran
    obtain ⟨e, stored, ⟨header, data⟩ | ⟨said, header, word⟩⟩ := step
    · exact falcon_data_arrival m.owned m.ids m.distinct o.enters o.packetArrival.sprayer o.listed returns begin'
        o.remoteArrival.sized swiftReplies.falcon_data run fits o.acks m.buffer rfl rfl
        eq ⟨e, header, stored, data⟩ sync wf live mem owner role call read ran
    · exact falcon_feedback o.falcon.feedback o.stop m.owned m.ids m.distinct o.enters swiftReplies.falcon_reply
        (swiftReplies_once falconAnswers_once) o.listed o.remoteArrival.armed run fits begin' o.remoteArrival.sized m.buffer rfl rfl
        prior eq ⟨e, said, header, stored, word⟩ sync wf live mem owner role call read ran

/-- **The timeout of a host.** -/
theorem SwiftOpen.expiry {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) {choice : Choice Rows} :
    Guarded m choice (swiftBodies r) .HostRetransmissionTimeout := by
  refine ⟨(Alarms.protocol m.ids m.oracle).split ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)),
    (falcon_rings_lawful s).split (swift_host_timeouts_lawful s), fun run => ?_⟩
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  intro x₁ x₂ s₁ n₁ h₁ a₁ old₁ children₁ slot₁
  refine HandlesFrom.split (p := TimedBy r.image r.values.loaded .FalconPacingTimer) ?_ ?_
  · exact falcon_rings_arm (timer := .RetransmissionTimeout) (.inr ⟨rfl, rfl⟩)
      m.owned m.ids m.distinct o.accepted.steady o.stop o.enters (fun c => Driver.only_ran c) o.tokens o.mapped.away
      o.listed o.falcon.alarms (run.only fun _ _ on called => .inl ⟨on, called⟩) (m.buffer.only _) rfl rfl
  · exact HandlesAt.from_any (swift_host_timeouts m.owned m.ids m.oracle m.distinct o.accepted.steady o.packetArrival.sprayer
      o.accepted.count o.enters o.tokens o.mapped.away o.listed any_spares o.accepted.one o.accepted.small
      (fun there => o.accepted.filled (still there)) (fun there => o.mapped.sender o.listed (still there))
      o.timeout.sized (run.only fun _ _ off called => .inr ⟨off, called⟩) (m.buffer.only _) rfl rfl).handles

/-- **The pacing timers of a host.** -/
theorem SwiftOpen.ticking {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) {choice : Choice Rows} :
    Guarded m choice (swiftBodies r) .HostPacingTimer := by
  refine ⟨(Retimes.protocol m.ids m.oracle).split (((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle)).split
      ((Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle))),
    (departures_lawful s).split (((falcon_rings_lawful s).split (Queues.lawful falconAck_once s)).split (swift_pacing_lawful s)), fun run => ?_⟩
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  intro x₁ x₂ s₁ n₁ h₁ a₁ old₁ children₁ slot₁
  refine HandlesFrom.split (p := TimedBy r.image r.values.loaded .TcpPacingTimer) ?_ ?_
  · exact HandlesAt.from_any (departures m.owned m.ids m.oracle m.distinct o.listed o.accepted.steady o.accepted.count o.pacing.departing o.mapped.away
      (fun ran => (Driver.only_ran ran).1) (fun due _ real stored kind ran => Into.commonly o.enters Into.pacing
        (.timer due ⟨real.store, _, stored, by rw [kind]; trivial⟩) (Driver.only_ran ran).2)
      o.packetArrival.sprayer o.accepted.one o.accepted.small (fun there => o.accepted.filled (still there))
      (fun there => o.mapped.sender o.listed (still there)) o.pacing.sized
      (run.only fun _ _ on called => .inl ⟨on, called⟩) (m.buffer.only _) rfl rfl).handles
  have run := run.only (part := Split (fun _ a _ => FalconTimed r.image r.values.loaded a)
      (Split (fun _ a _ => TimedBy r.image r.values.loaded .FalconPacingTimer a) (FalconRings r.image) (FalconAcks r.image))
      (SwiftPacing r.image r.values.loaded r.values.timed))
    (on := fun _ _ a => ¬TimedBy r.image r.values.loaded .TcpPacingTimer a) fun _ _ off called => .inr ⟨off, called⟩
  intro x₂ y₂ s₂ n₂ h₂ a₂ old₂ children₂ slot₂
  refine HandlesFrom.split (p := FalconTimed r.image r.values.loaded) ?_ ?_
  · refine HandlesFrom.split (p := TimedBy r.image r.values.loaded .FalconPacingTimer) ?_ ?_
    · exact falcon_rings_arm (timer := .PacingTimer) (.inl ⟨rfl, rfl⟩) m.owned m.ids m.distinct o.accepted.steady o.stop
        o.enters (fun c => ⟨(Driver.only_ran c).1, (Driver.only_ran (Driver.only_ran (Driver.only_ran c).2).2).2⟩) o.tokens o.mapped.away
        o.listed o.falcon.alarms ((run.only fun _ _ on called => .inl ⟨on, called⟩).only fun _ _ on called => .inl ⟨on, called⟩)
        (((m.buffer.only _).only _).only _) rfl rfl
    · refine falcon_ack_arm m.owned m.ids m.oracle m.distinct o.listed (o.mapped.returns o.accepted o.listed)
        o.stop o.enters ?_ o.tokens o.mapped.away o.packetArrival.sprayer o.accepted.one
        (fun there => o.mapped.opener o.listed (still there)) o.falcon.due
        (fun there => o.accepted.filled (still there)) o.pacing.sized
        ((run.only fun _ _ on called => .inl ⟨on, called⟩).only fun _ _ off called => .inr ⟨off, called⟩)
        (((m.buffer.only _).only _).only _) rfl rfl
      intro x n a old y out c
      obtain ⟨off, c⟩ := Driver.only_ran c
      obtain ⟨on, c⟩ := Driver.only_ran c
      obtain ⟨_, c⟩ := Driver.only_ran c
      exact ⟨on.resolve_left off, c⟩
  · exact HandlesAt.from_any (swift_pacing_arm m.owned m.ids m.oracle m.distinct o.listed o.accepted.count o.accepted.small
      o.enters (fun ran => ⟨(Driver.only_ran ran).1, (Driver.only_ran (Driver.only_ran ran).2).1, (Driver.only_ran (Driver.only_ran ran).2).2⟩)
      o.tokens o.pins o.mapped.away
      (fun there at' one two same => (OneSender.still o.accepted.one (still there) at' at' one two same).2)
      o.packetArrival.sprayer o.accepted.steady o.staffed o.pacing.ways (fun there => o.mapped.opener o.listed (still there))
      (fun there => o.accepted.filled (still there)) o.accepted.one o.pacing.timers o.pacing.sized
      (run.only fun _ _ off called => .inr ⟨off, called⟩) ((m.buffer.only _).only _) rfl rfl).handles

/-- **The nine arms of a run with Swift.** -/
theorem SwiftOpen.proves {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) (s : MachineState Rows) :
    ∀ h, Guarded m (wakeChoice r.port) (swiftBodies r) h
  | .HostTxComplete => Guarded.of_proves <| o.common (o.arms s .HostTxComplete nofun nofun nofun) fun role => .done (by
      have := (Prod.mk.inj role).2; rename_i a; cases k : a.kind <;> simp [k, kind] at this ⊢)
  | .HostPacketArrival => Guarded.of_proves <| o.common (o.arms s .HostPacketArrival nofun nofun nofun) fun role => .source (by
      have := (Prod.mk.inj role).2; rename_i a; cases k : a.kind <;> simp [k, kind] at this ⊢)
  | .SwitchTxComplete => Guarded.of_proves <| o.common (o.arms s .SwitchTxComplete nofun nofun nofun) switch_common
  | .SwitchTxReady => Guarded.of_proves <| o.common (o.arms s .SwitchTxReady nofun nofun nofun) switch_common
  | .SwitchRemoteArrival => Guarded.of_proves <| o.common (o.arms s .SwitchRemoteArrival nofun nofun nofun) switch_common
  | .HostTxReady => o.ready s
  | .HostRemoteArrival => o.arrival
  | .HostRetransmissionTimeout => o.expiry s
  | .HostPacingTimer => o.ticking s

/-- **The run of the shipped driver with Swift, from its nine arms.** -/
theorem SwiftOpen.assembled {m : Machine r} {t : Tables r.d r.image} (o : SwiftOpen m t) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (init : InitialMachine r.image s) (w : Whole r q last y final s) :
    Lawful r.image (wakeChoice r.port) (Dispatched (swiftBodies r)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Guarded.assembled (o.proves s) init w

end DispatchProof.Assembly
