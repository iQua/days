import DaysExecutor.ScalarMaterialization

namespace DaysExecutor.TimerProbe

/-!
ACK and timeout projection of `roce_trace_timeout_executor_accept.sender.csv:47`.
The input key, LP, flow and deadlines are from the trace. Payload and timer sequence
numbers label the carriers. The synthetic stop puts the old deadline inside the cut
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
private def packet (p : PayloadId) : PacketIdentity := ⟨p, 1, 64, .feedback⟩
private def image : SimulationImage Sender :=
  { stopTimeNs := 1519999, nodes := [host, peer]
    stateArena := fun _ => [state (some old), state none]
    links := [], channels := [], initialEvents := [ack, stale]
    initialNextOriginSeq := fun id => if id = 2 then 2 else 3
    packetIdentity := packet, payloadBytes := fun _ => 64
    initialPacketStore := fun id =>
      if id = 2 then [⟨packet 1, [.pendingEvent ack.key]⟩] else []
    armedTimer := fun _ localState flow => if flow = 1 then localState.privateState else none }

private def feedback {kind : NodeKind} (previous next : Option ArmedTimer)
    (children : List Event) : TransitionResult Sender kind :=
  { nextState := state next, children, supersededTimer := previous
    packetReferenceIncrements := [], packetReferenceConsumptions := eventPacketReferences image ack
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := []
    decisions := [] }

private def response {kind : NodeKind} : TransitionResult Sender kind :=
  feedback (some old) (some newArm) [replacement]

private def transition : TransitionRelation Sender := fun node event before result =>
  node = host ∧ event = ack ∧ before = state (some old) ∧ result = response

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
timeout without processing it. Only the replacement survives in the result. -/
theorem roce_ack_rearms_timeout :
    SafeHorizonRound image transition bounds cut start [ack] finish ∧
      CanonicalSerialThroughStop image transition initial [ack] finalMachine ∧
      belowBound bounds stale ∧
      (projectRunResult image finalMachine).pendingEvents = [replacement] ∧
      (projectRunResult image finalMachine).residentPackets = [] := by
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

/-- The earliest matching carrier alone is retired. Same-identity duplicates,
other deadlines, foreign timeouts and a pacing tick with the same token survive. -/
theorem imported_residue :
    let duplicate := timeout old.deadlineNs 3
    let foreign := { stale with target := 9, key := ⟨1507000, 1, 9, 4⟩ }
    let tick := { timeout 545000 0 with kind := .pacingTimer }
    let orphan := timeout 1600000 5
    let pending := [ack, tick, stale, duplicate, foreign, orphan]
    cancelledTimer ack (some old) pending = some stale ∧
      dispatchResidue ack (some old) pending = [tick, duplicate, foreign, orphan] ∧
      dispatchResidue ack none pending = [tick, stale, duplicate, foreign, orphan] := by
  decide

/-- A TCP arm can move to a fresh attempt or be discharged entirely. A RoCE
re-arm with the same deadline still retires the old key (scalar.rs:5003–5015). -/
theorem feedback_cases :
    let tcp : ArmedTimer := ⟨.tcp 0, old.deadlineNs⟩
    let retry : ArmedTimer := ⟨.tcp 4, newArm.deadlineNs⟩
    TimerUpdateValid image host ack (state (some tcp))
      (feedback (some tcp) (some retry) [timeout retry.deadlineNs 2 4]) [ack, stale] ∧
    TimerUpdateValid image host ack (state (some tcp))
      (feedback (some tcp) none []) [ack, stale] ∧
    TimerUpdateValid image host ack (state (some old))
      (feedback (some old) (some old) [timeout old.deadlineNs 2]) [ack, stale] ∧
    TimerUpdateValid image host ack (state (some old))
      (feedback none (some old) []) [ack, stale] := by
  decide

theorem invalid_cancellation_rejected :
    ¬ TimerUpdateValid image host ack (state none) response [ack, stale] ∧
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
