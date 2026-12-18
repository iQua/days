import DaysExecutor.Proofs

namespace DaysExecutor.TimerProbe

/-!
ACK and timeout projection of `roce_trace_timeout_executor_accept.sender.csv:47`.
The input key, LP, flow and deadlines are from the trace. The 64-byte reply
comes from the matching receiver row 2. Payload and timer sequence numbers
label the carriers. The synthetic stop puts the old deadline inside the cut
and its replacement beyond it. Other generator and pacing traffic is projected away.
-/

private abbrev Sender : StateFamily := fun _ => Option ArmedTimer
private def host : NodeDescriptor := ⟨2, .host, 0⟩
private def peer : NodeDescriptor := ⟨9, .host, 1⟩
private def ack : Event := ⟨⟨544048, 0, 9, 2⟩, 2, .remoteArrival, 1, false⟩
private def timeout (deadline seq : Nat) (token : PayloadId := 0) : Event :=
  ⟨⟨deadline, 1, 2, seq⟩, 2, .retransmissionTimeout, token, false⟩
private def old : ArmedTimer := ⟨.roce 0, 1507000⟩
private def newArm : ArmedTimer := ⟨.roce 0, 1544048⟩
private def stale := timeout old.deadlineNs 1
private def replacement := timeout newArm.deadlineNs 2
private def state {kind : NodeKind} (arm : Option ArmedTimer) : RoleState Sender kind :=
  ⟨arm, [], [], []⟩
private def packet (p : PayloadId) : PacketIdentity :=
  if p = 0 then ⟨p, 1, 0, .rocePacingTimer⟩ else ⟨p, 1, 64, .feedback⟩
private def image : SimulationImage Sender :=
  { stopTimeNs := 1519999, nodes := [host, peer]
    stateArena := fun | .host => [state (some old), state none] | .switch => []
    links := [], channels := [], initialEvents := [ack, stale]
    initialNextOriginSeq := fun id => if id = 2 then 2 else 3
    packetIdentity := packet, payloadBytes := fun p => (packet p).sizeBytes
    pinnedPayloads := fun id => if id = host.id then [0] else []
    initialPacketStore := fun id =>
      if id = 2 then [⟨packet 1, [.pendingEvent ack.key]⟩] else []
    armedTimers := fun _ s => s.privateState.toList.map (fun timer => (1, timer)) }

private def feedback {kind : NodeKind} (previous next : Option ArmedTimer)
    (children : List Event) : TransitionResult Sender kind :=
  { nextState := state next, children, supersededTimer := previous
    packetReferenceIncrements := [], packetReferenceConsumptions := eventPacketReferences image ack
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := []
    decisions := [] }

/- Record the ACK before retiring the timeout (scalar.rs:4982–4983,7323–7387). -/
private def response {kind : NodeKind} : TransitionResult Sender kind :=
  { feedback (some old) (some newArm) [replacement] with
    summaryDelta := { RunSummary.zero with feedbackPackets := 1, feedbackBytes := 64 }
    observedPackets := [(packet ack.payload).toDescriptor false]
    arrivals := [⟨ack.key, ⟨ack.payload, ack.key.timeNs, .feedback⟩⟩] }

private def transition : TransitionRelation Sender := fun node event before result =>
  node = host ∧ event = ack ∧ before = state (some old) ∧ result = response

private theorem replayAssumptions : ReplayAssumptions image transition := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold UniqueNodeIds
    decide
  · intro p
    exact ⟨by simp [image, packet]; split <;> simp_all, rfl⟩
  · rintro n e s left right ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
    rfl
  · rintro n e s result ⟨_, _, _, rfl⟩ child hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨host, by decide, rfl, trivial⟩
  · rintro n e s result ⟨_, rfl, _, rfl⟩ child hm
    obtain rfl := List.mem_singleton.mp hm
    decide
  · rintro n e s result ⟨rfl, _, _, rfl⟩
    decide
  · rintro n e s result ⟨rfl, rfl, _, rfl⟩
    decide

private def initial : MachineState Sender :=
  { localState := fun n => state (if n = host then some old else none)
    packetStore := fun n => image.initialPacketStore n.id
    pending := [ack, stale], summary := RunSummary.zero
    observedPackets := [], departures := [], arrivals := []
    nextOriginSeq := image.initialNextOriginSeq
    allocatedKeys := [ack.key, stale.key], emissions := [] }

private def finalMachine := materializeScalarResult image host ack response initial
private def start : RoundState Sender := ⟨initial, fun _ => [], []⟩
private def finish : RoundState Sender := ⟨finalMachine, fun _ => [], [stale]⟩
private def bounds : BoundFamily := fun _ => 1520000
private def cut (event : Event) := event = ack

private local instance (k : NodeKind) (e : EventKind) : Decidable (roleSupports k e) := by
  cases k <;> cases e <;> unfold roleSupports <;> infer_instance

private theorem start_valid : PostExchangeStart image start := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · unfold MachineWellFormed CanonicalPending DescriptorStoreCoherent DescriptorStoreSorted
      DescriptorListCoherent
    decide
  · unfold RoundReferencesHeld
    decide

private theorem finish_valid : PostExchangeStart image finish := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · unfold MachineWellFormed CanonicalPending DescriptorStoreCoherent DescriptorStoreSorted
      DescriptorListCoherent
    decide
  · unfold RoundReferencesHeld
    decide

private theorem dispatch : LocalRoundStep image transition bounds host start ack finish := by
  refine ⟨by decide, ?_, response, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
    finish_valid.2.1.2.2.2.2.1 host (by decide), ?_, rfl, rfl, finish_valid.2.2,
    [], ?_, rfl, fun _ _ _ => rfl, rfl⟩
  · refine ⟨by decide, ⟨rfl, by decide⟩, ?_⟩
    intro e he _
    rcases List.mem_cons.mp he with rfl | ht
    · exact EventKey.le_refl _
    · obtain rfl := List.mem_singleton.mp ht
      decide
  · unfold FreshEventKeys
    decide
  · refine ⟨⟨rfl, rfl, trivial⟩, by decide, by decide, rfl, rfl, ?_⟩
    intro origin hne
    simp [finish, finalMachine, materializeScalarResult, hne, start]
  · refine ⟨rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide⟩
    intro other ho hne
    rcases List.mem_cons.mp ho with h | ht
    · exact False.elim (hne (congrArg NodeDescriptor.id h))
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨rfl, rfl⟩
  · unfold ChildDescriptorsAvailable
    decide
  · trivial

private def edges := [(ack, replacement)]

private theorem drained :
    DrainedConsistentCut edges [ack, stale] [ack] bounds cut [stale] := by
  have live : LiveReachableEvent edges [ack, stale] [stale] ack :=
    (liveReachableEvent_iff ..).mpr ⟨.seed (by decide), by decide⟩
  have casesLive : ∀ e, LiveReachableEvent edges [ack, stale] [stale] e →
      e = ack ∨ e = replacement := by
    intro e he
    obtain ⟨hr, hn⟩ := (liveReachableEvent_iff ..).mp he
    cases hr with
    | seed hm => exact .inl ((List.mem_cons.mp hm).resolve_right hn)
    | child _ he => exact .inr (congrArg Prod.snd (List.mem_singleton.mp he))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro e (rfl : e = ack)
    exact live
  · rintro later (rfl : later = ack) earlier he _ hlt
    rcases casesLive _ he with h | rfl
    · exact h
    · exact False.elim ((by decide : ¬ replacement.key < ack.key) hlt)
  · intro parent child hc _
    cases hc with
    | direct he | tail he _ => exact congrArg Prod.fst (List.mem_singleton.mp he)
  · intro e
    exact List.mem_singleton
  · intro e
    constructor
    · rintro (rfl : e = ack)
      exact ⟨live, by decide⟩
    · rintro ⟨he, hb⟩
      rcases casesLive _ he with h | rfl
      · exact h
      · exact False.elim ((by decide : ¬ belowBound bounds replacement) hb)

private theorem round : SafeHorizonRound image transition bounds cut start [ack] finish := by
  refine ⟨start_valid, ?_, fun _ => ⟨ack, by decide, by decide⟩, ?_,
    finish, ?_, edges, rfl, drained, ?_, finish_valid⟩
  · rintro _ e ⟨_, parent, _, ⟨n, s, result, ⟨_, rfl, _, rfl⟩, hc⟩, hne⟩
    obtain rfl := List.mem_singleton.mp hc
    exact False.elim (hne rfl)
  · unfold BoundFamilyWithinStop
    decide
  · have done (node : NodeDescriptor) :
        SequentialDrainLP image transition bounds node finish [] finish := by
      apply SequentialDrainLP.done
      intro e he h
      obtain rfl := List.mem_singleton.mp (show e ∈ [replacement] from he)
      exact (by decide : ¬ belowBound bounds replacement) h.2
    exact ⟨[host.id, peer.id], .refl _,
      .cons (by decide) (.step dispatch (done host))
        (.cons (by decide) (done peer) (.nil _))⟩
  · exact ⟨[], .refl _, .nil, by simp, by decide, fun _ _ => ⟨rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, finish_valid.2.2, finish_valid.1⟩

/-- The actual round and the least-key scalar execution both discharge the in-bound
timeout without processing it. Only the replacement remains pending. Its
token stays pinned independently of the packetless timeout. -/
theorem roce_ack_rearms_timeout :
    SafeHorizonRound image transition bounds cut start [ack] finish ∧
      CanonicalSerialThroughStop image transition initial [ack] finalMachine ∧
      belowBound bounds stale ∧
      (projectRunResult image finalMachine).pendingEvents = [replacement] ∧
      finalMachine.packetStore host = [] ∧
      (projectRunResult image finalMachine).residentPackets = [(packet 0).toDescriptor false] := by
  refine ⟨round, ⟨.step ⟨?_, ?_⟩ (.refl _), ?_⟩, by decide, by decide, by decide⟩
  · unfold IsLeastEligible
    decide
  · obtain ⟨_, _, result, ⟨_, _, _, rfl⟩, _, halloc,
      ⟨hstate, _, _, hout, hcons, hinc, ht⟩, hstore, _⟩ := dispatch
    refine ⟨by decide, host, by decide, response, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, halloc,
      ⟨hstate, rfl, ?_, hout, hcons, hinc, ht⟩, hstore, ?_, rfl, rfl⟩
    · unfold FreshEventKeys
      decide
    · intro other ho hne
      rcases List.mem_cons.mp ho with h | hm
      · exact False.elim (hne (congrArg NodeDescriptor.id h))
      · obtain rfl := List.mem_singleton.mp hm
        exact ⟨rfl, rfl⟩
    · unfold ChildReferencesAvailableAtTargets
      decide
  · unfold NoEligibleEvent
    decide

/-- Instantiate both public replay results on the same retirement. The cut
excludes the stale seed and the through-stop run records exactly one ACK.
The projection only needs this handler, since the next timeout is beyond stop. -/
theorem roce_ack_replay :
    (∃ order scalar,
      CanonicalSerialRestricted image transition cut initial order scalar ∧
      (∀ e, e ∈ order ↔ e = ack) ∧ SameMachineResult image scalar finalMachine) ∧
    (∃ order scalar,
      CanonicalSerialThroughStop image transition initial order scalar ∧
      SameMachineResult image scalar finalMachine ∧
      (projectRunResult image scalar).pendingEvents = [replacement] ∧
      (projectRunResult image scalar).summary.feedbackPackets = 1 ∧
      (projectRunResult image scalar).summary.feedbackBytes = 64 ∧
      (projectRunResult image scalar).observedPackets = [(packet 1).toDescriptor false] ∧
      (projectRunResult image scalar).arrivals = [⟨1, 544048, .feedback⟩]) := by
  have hinit : InitialMachine image initial := by
    refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, start_valid.2.1⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | ht
    · exact ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨rfl, rfl⟩
  have hstop : StoppedThroughInclusiveStop image finish := roce_ack_rearms_timeout.2.1.2
  obtain ⟨order, scalar, canonical, membership, same⟩ :=
    (roundSerializability_proved image transition).1 replayAssumptions _ _ _ _ _ round
  refine ⟨⟨order, scalar, canonical, fun e => (membership e).trans List.mem_singleton, same⟩, ?_⟩
  obtain ⟨trace, endpoint, throughStop, equal⟩ := runComposition_proved image transition
    replayAssumptions start [bounds] finish hinit start_valid (.step round (.refl _)) hstop
  refine ⟨trace, endpoint, throughStop, equal, ?_⟩
  rw [equal.2.2]
  decide

/-- TCP permits several carriers of the same executable identity. The earliest
alone is retired (executor/src/validate.rs:4892–4903, scalar.rs:1245–1268). -/
theorem imported_residue :
    let tcp : ArmedTimer := ⟨.tcp 0, old.deadlineNs⟩
    let duplicate := timeout old.deadlineNs 3
    let foreign := { stale with target := 9, key := ⟨1507000, 1, 9, 4⟩, payload := 9 }
    let orphan := timeout 1600000 5
    let pending := [ack, stale, duplicate, foreign, orphan]
    cancelledTimer ack (some tcp) pending = some stale ∧
      dispatchResidue ack (some tcp) pending = [duplicate, foreign, orphan] ∧
      dispatchResidue ack none pending = [stale, duplicate, foreign, orphan] := by
  decide

/-- A RoCE pacing tick can share the token and deadline with its unique timeout
(executor/src/validate.rs:2115–2136, scalar.rs:5305–5334). -/
theorem pacing_tick_survives :
    let tick := { timeout old.deadlineNs 0 with kind := .pacingTimer }
    dispatchResidue ack (some old) [ack, tick, stale] = [tick] := by
  decide

private abbrev Senders : StateFamily := fun _ => List (FlowId × ArmedTimer)

private def stages (parent : Option ArmedTimer) (released : Bool) : RoleState Senders .host :=
  { privateState := parent.toList.map (fun timer => (1, timer)) ++
      if released then [(2, ⟨.tcp 4, newArm.deadlineNs⟩), (3, ⟨.tcp 6, newArm.deadlineNs⟩)]
      else []
    serviceQueue := if released then [4, 6] else []
    committedService := [] }

private def stageImage : SimulationImage Senders :=
  { stopTimeNs := image.stopTimeNs, nodes := image.nodes
    stateArena := fun | .host => [stages (some old) false, stages none false] | .switch => []
    links := [], channels := [], initialEvents := image.initialEvents
    initialNextOriginSeq := image.initialNextOriginSeq, initialPacketStore := image.initialPacketStore
    pinnedPayloads := image.pinnedPayloads
    packetIdentity := fun p => if p ≤ 1 then packet p else ⟨p, p / 2, 64, .data⟩
    payloadBytes := image.payloadBytes
    armedTimers := fun _ s => s.privateState }

/-- The final ACK releases two gated TCP stages. Each arms its first timeout.
Only the first claims the idle egress (executor/src/scalar.rs:2204–2238,
2316–2318,5171–5199,7233–7275). Neither timer can replace the parent's own arm. -/
theorem completing_ack_releases_tcp_stages :
    let first := timeout newArm.deadlineNs 2 4
    let ready : Event := ⟨⟨ack.key.timeNs, 2, host.id, 3⟩, host.id, .txReady, 4, false⟩
    let second := timeout newArm.deadlineNs 4 6
    let release : TransitionResult Senders .host :=
      { nextState := stages none true, children := [first, ready, second], supersededTimer := some old
        packetReferenceIncrements := [4, 6].map (ownedQueueReference stageImage host.id)
        packetReferenceConsumptions := eventPacketReferences stageImage ack
        summaryDelta := { RunSummary.zero with
          sourcedPackets := 2, sourcedBytes := 128, feedbackPackets := 1, feedbackBytes := 64 }
        observedPackets := [], arrivals := [], departures := []
        decisions := [] }
    let valid := fun r => TimerUpdateValid stageImage host ack (stages (some old) false) r [ack, stale]
    let keep := fun next => TimerUpdateValid stageImage host ack (stages (some old) true)
      { release with nextState := next, children := [], supersededTimer := none }
      [ack, stale, first, second]
    let imported := timeout newArm.deadlineNs 0 6
    let checkpoint := { stageImage with initialEvents := [ack, stale, imported] }
    let withImport := fun r => TimerUpdateValid checkpoint host ack (stages (some old) false)
      r checkpoint.initialEvents
    valid release ∧
      WireEffectsValid stageImage host ack (stages (some old) false) release ∧
      stageImage.stopTimeNs < first.key.timeNs ∧
      insertEvents release.children (dispatchResidue ack release.supersededTimer [ack, stale]) =
        [ready, first, second] ∧
      withImport release ∧
      insertEvents release.children
        (dispatchResidue ack release.supersededTimer checkpoint.initialEvents) =
          [ready, imported, first, second] ∧
      ¬ withImport { release with children := [first, ready] } ∧
      ¬ valid { release with children := [first, ready] } ∧
      ¬ valid { release with nextState := { stages none true with
        privateState := [(2, ⟨.tcp 4, newArm.deadlineNs⟩)] } } ∧
      ¬ valid { release with children := [ready] } ∧
      ¬ valid { release with children := [] } ∧
      ¬ valid { release with children := [], nextState := { stages none true with serviceQueue := [] } } ∧
      ¬ valid { release with
        children := [], nextState := stages (some old) true, supersededTimer := none } ∧
      keep (stages (some old) true) ∧
      ¬ keep (stages (some old) false) ∧
      ¬ keep { stages (some old) true with
        privateState := [(1, old), (2, ⟨.tcp 4, old.deadlineNs⟩), (3, ⟨.tcp 6, newArm.deadlineNs⟩)] } ∧
      ¬ valid { release with nextState := stages (some newArm) true } ∧
      ¬ valid { release with children := [first, ready, timeout newArm.deadlineNs 4 4] } ∧
      ¬ valid { release with children := [first, ready, timeout old.deadlineNs 4 6] } ∧
      ¬ valid { release with nextState := { stages none true with serviceQueue := [4] } } := by
  unfold host
  decide

/-- A TCP arm can move to a fresh attempt or be discharged entirely. A RoCE
re-arm with the same deadline still retires the old key (scalar.rs:5040–5052). -/
theorem feedback_cases :
    let tcp : ArmedTimer := ⟨.tcp 0, old.deadlineNs⟩
    let retry : ArmedTimer := ⟨.tcp 4, newArm.deadlineNs⟩
    let attempt := fun p => if p = ack.payload then packet p else ⟨p, 1, 1000, .data⟩
    let tcpImage := { image with
      stateArena := fun | .host => [state (some tcp), state none] | .switch => []
      pinnedPayloads := fun _ => []
      packetIdentity := attempt, payloadBytes := fun p => (attempt p).sizeBytes }
    let tcpBefore := { initial with
      localState := fun n => state (if n = host then some tcp else none) }
    let moved := timeout retry.deadlineNs 2 4
    let fresh := timeout old.deadlineNs 2
    let move := feedback (kind := .host) (some tcp) (some retry) [moved]
    let discharge := feedback (kind := .host) (some tcp) none []
    let rearm := feedback (kind := .host) (some old) (some old) [fresh]
    let unchanged := feedback (kind := .host) none (some old) []
    TimerUpdateValid tcpImage host ack (state (some tcp)) move tcpBefore.pending ∧
      (materializeScalarResult tcpImage host ack move tcpBefore).pending = [moved] ∧
    TimerUpdateValid tcpImage host ack (state (some tcp)) discharge tcpBefore.pending ∧
      (materializeScalarResult tcpImage host ack discharge tcpBefore).pending = [] ∧
    TimerUpdateValid image host ack (state (some old)) rearm initial.pending ∧
      (materializeScalarResult image host ack rearm initial).pending = [fresh] ∧
    TimerUpdateValid image host ack (state (some old)) unchanged initial.pending ∧
      (materializeScalarResult image host ack unchanged initial).pending = [stale] := by
  unfold host
  decide

theorem invalid_cancellation_rejected :
    let mapped := fun arms => senderTimersValid stageImage host
      { stages none false with privateState := arms }
    mapped [(2, ⟨.tcp 4, old.deadlineNs⟩), (2, ⟨.tcp 5, newArm.deadlineNs⟩)] = false ∧
    mapped [(2, ⟨.tcp 4, old.deadlineNs⟩), (3, ⟨.tcp 4, newArm.deadlineNs⟩)] = false ∧
    ¬ TimerUpdateValid { image with
      packetIdentity := stageImage.packetIdentity, pinnedPayloads := fun _ => [0, 4] }
      host ack (state (some ⟨.tcp 4, old.deadlineNs⟩))
      (feedback (some ⟨.tcp 4, old.deadlineNs⟩) none []) [ack, timeout old.deadlineNs 1 4] ∧
    ¬ TimerUpdateValid image host ack (state none)
      (feedback none (some newArm) [replacement]) [ack] ∧
    ¬ TimerUpdateValid image host ack (state (some ⟨.tcp 0, old.deadlineNs⟩))
      (feedback (some ⟨.tcp 0, old.deadlineNs⟩) none []) [ack, stale] ∧
    ¬ TimerUpdateValid image host ack (state (some old))
      (feedback (some old) (some ⟨.roce 0, ack.key.timeNs⟩)
        [timeout ack.key.timeNs 2]) [ack, stale] ∧
    ¬ TimerUpdateValid image host ack (state none) response [ack, stale] ∧
    ¬ TimerUpdateValid { image with pinnedPayloads := fun _ => [] } host ack
      (state (some old)) response [ack, stale] ∧
    ¬ TimerUpdateValid image host ack (state (some old)) response [ack] ∧
    ¬ TimerUpdateValid image host ack (state (some old)) response [ack, { stale with target := 9 }] ∧
    ¬ TimerUpdateValid image host ack (state (some old)) response [ack, { stale with payload := 4 }] ∧
    ¬ TimerUpdateValid image host ack (state (some old)) response
      [ack, { stale with kind := .pacingTimer }] ∧
    ¬ TimerUpdateValid image host ack (state (some old)) response [ack, timeout 1507001 1] ∧
    ¬ TimerUpdateValid image host ack (state (some ⟨.roce 0, 1⟩))
      (feedback (some ⟨.roce 0, 1⟩) none []) [timeout 1 1, ack] ∧
    ¬ TimerUpdateValid image host ack (state (some old))
      (feedback none (some newArm) [replacement]) [ack, stale] ∧
    ¬ TimerUpdateValid image host ack (state (some old))
      (feedback (some old) (some newArm) []) [ack, stale] ∧
    ¬ TimerUpdateValid image host ack (state (some old))
      (feedback (some old) (some ⟨.roce 4, newArm.deadlineNs⟩)
        [timeout newArm.deadlineNs 2 4]) [ack, stale] := by
  decide

end DaysExecutor.TimerProbe
