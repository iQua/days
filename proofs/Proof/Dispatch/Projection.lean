import Proof.Dispatch.Capture
import Proof.Dispatch.Run

/-! # Two consecutive dispatches in the TCP cut's host-0 projection

Keep the old service pair, queued packet, sender timeout and destination.
Other ports and counters unrelated to this interval are omitted. This
checks the actual port operations and the emitted vectors. It does not
assert that projecting out parallel peers preserves every execution.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof
open DispatchSpec FelProof FelProof.Live Lists FelProof.Witness
open PfcControl PhysicalQueue Reception

abbrev Ports : StateFamily := fun _ => Bool × Nat
def source : NodeDescriptor := ⟨0, .host, 0⟩
def peer : NodeDescriptor := ⟨19, .switch, 0⟩
def port {k : NodeKind} (q busy : List Nat) (wake : Bool) (departed : Nat) : RoleState Ports k :=
  ⟨(wake, departed), q, busy, []⟩
def packet (p : Nat) : PacketIdentity := ⟨p, 0, 1460, .data⟩
def old := FelProof.Witness.timeout 0
def initial := [tx 0, remote 0, old]
def channel : RustTime.image.RemoteChannel :=
  ⟨line.source, send.target, line.id, .RemoteArrival, 1001#u64⟩
def network : SimulationImage Ports :=
  { stopTimeNs := captured.stop, nodes := [source, peer]
    stateArena := fun | .host => [port [96] [0] false 0] | .switch => [port [] [] false 0]
    links := [TimeProof.link line], channels := [TimeProof.serviceChannel channel]
    initialEvents := initial, initialNextOriginSeq := fun i => if i = 0 then 5 else 0
    packetIdentity := packet, payloadBytes := fun p => (packet p).sizeBytes
    pinnedPayloads := fun _ => []
    initialPacketStore := fun i =>
      if i = 0 then [⟨packet 0, [.pendingEvent (tx 0).key, .inService 0 0]⟩,
        ⟨packet 96, [.queueEntry 0 96]⟩]
      else [⟨packet 0, [.pendingEvent (remote 0).key]⟩]
    armedTimers := fun n _ => if n = source then [(0, timer)] else [] }

def firstState : MachineState Ports :=
  { localState := fun n =>
      if n = source then port [96] [0] false 0 else port [] [] false 0
    packetStore := fun n => network.initialPacketStore n.id
    pending := initial, summary := RunSummary.zero
    observedPackets := [], departures := [], arrivals := []
    nextOriginSeq := network.initialNextOriginSeq
    allocatedKeys := initial.map Event.key, emissions := [] }

def completed : TransitionResult Ports .host :=
  { nextState := port [96] [] true 1, children := [wire ready false]
    packetReferenceIncrements := []
    packetReferenceConsumptions :=
      [ownedEventReference network (tx 0), ownedInServiceReference network 0 0]
    summaryDelta := { RunSummary.zero with departedPackets := 1, departedBytes := 1460 }
    observedPackets := [(packet 0).toDescriptor false], arrivals := []
    departures := [⟨(tx 0).key, 0, 117⟩], decisions := [] }

def served : TransitionResult Ports .host :=
  { nextState := port [] [96] false 1, children := [nextTx 0, nextArrival 0]
    packetReferenceIncrements := [ownedInServiceReference network 0 96]
    packetReferenceConsumptions :=
      [ownedEventReference network (wire ready false), ownedQueueReference network 0 96]
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := []
    decisions := [⟨0, (wire ready false).key, 96, true⟩] }

def secondState := materializeScalarResult network source (tx 0) completed firstState
def finalState := materializeScalarResult network source (wire ready false) served secondState
def completionFrame : Frame Ports := ⟨source, tx 0, port [96] [0] false 0, completed⟩
def serviceFrame : Frame Ports := ⟨source, wire ready false, port [96] [] true 1, served⟩

/-- The two observed role calls. The sequence, service payload, timer
    request and successful emission are part of each body. -/
inductive Fired : model.TransitionHandler → (n : NodeDescriptor) → Raw → Bool →
    RoleState Ports n.kind → U64 → List Recorded → Option scalar.SupersededTimer →
    TransitionResult Ports n.kind → Prop
  | complete {out}
      (reserve : scalar.pfc.host.complete ops OrderedSet.ops read flows parent waiting
        (some parent.payload) false 0#u64 none [] [] = ok (.Ok true, none, true, 1#u64))
      (send : scalar.pfc.host.Completion.issue true parent (.Ok ()) 5#u64 blank =
        ok (.Ok (), 6#u64, out)) :
      Fired .HostTxComplete source parent false (port [96] [0] false 0) 5#u64
        [Host.wake parent 5#u64] none completed
  | serve {rest out}
      (head : scalar.pfc.host.ready ops OrderedSet.ops read flows ready.target line.id
        waiting none true none [] [] = ok (.Ok (some (line.id, send.payload)),
          rest, some send.payload, false, none))
      (dequeued : rest.val = [])
      (time : Sent send blank 234#u64 1234#u64 7#u64 8#u64 out)
      (emit : scalar.pfc.egress.Suffix.emit (.Service send.payload 234#u64 1234#u64 (.Ok send.target))
        ready 6#u64 blank = ok (.Ok (), 8#u64, out)) :
      Fired .HostTxReady source ready false (port [96] [] true 1) 6#u64
        (send.pair 234#u64 1234#u64 7#u64) none served

private local instance (k : NodeKind) (e : EventKind) : Decidable (roleSupports k e) := by
  cases k <;> cases e <;> unfold roleSupports <;> infer_instance

private theorem created (l : RustTime.image.LinkDescriptor) (target bytes delay : U64)
    (rate : l.rate_bps.val ≠ 0)
    (fits : serializationTimeNs bytes.val l.rate_bps.val ≤ U64.max)
    (bound : linkDelayNs (TimeProof.link l) bytes.val ≤ U64.max)
    (value : delay.val = linkDelayNs (TimeProof.link l) bytes.val) :
    RustTime.image.RemoteChannel.for_packet_link_to l target bytes =
      ok (.Ok ⟨l.source, target, l.id, .RemoteArrival, delay⟩) := by
  have h := TimeProof.channel_to_refines l target bytes
  unfold TimeProof.ChannelResult at h
  rw [ite_eq_right rate, ite_eq_right (Nat.not_lt.mpr fits),
    ite_eq_right (Nat.not_lt.mpr bound)] at h
  obtain ⟨t, run, eq⟩ := h
  have time : t = delay := UScalar.eq_of_val_eq (eq.trans value.symm)
  rwa [time] at run

theorem channel_created :
    capture.channel =
      [channel.source.val, channel.target.val, channel.link.val, channel.min_delay_ns.val] ∧
    RustTime.image.RemoteChannel.for_packet_link_to line send.target 1#u64 = ok (.Ok channel) := by
  exact ⟨rfl, created line send.target 1#u64 1001#u64 (by decide)
    (by change 1 ≤ U64.max; scalar_tac) (by change 1001 ≤ U64.max; scalar_tac) (by decide)⟩

theorem laws : Laws network Fired := by
  refine ⟨by unfold UniqueNodeIds; decide, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro n e s r ⟨a, mark, b, rfl, h⟩
    have called := h.called
    generalize b.handler = handler at called
    generalize b.start = seq at called
    generalize b.records = rows at called
    generalize b.request = req at called
    cases called <;> decide
  · rintro n e s r ⟨a, mark, b, rfl, h⟩
    have called := h.called
    generalize b.handler = handler at called
    generalize b.start = seq at called
    generalize b.records = rows at called
    generalize b.request = req at called
    cases called <;> decide

def api : Containers L L Unit :=
  ⟨store, fun _ => false, storage (fun _ _ _ => fail .panic), bit_scan _, search,
    allocate, (), allocates _⟩
def deadline : Raw :=
  ⟨⟨1000000000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 96#u64⟩
def queue (a : Raw) : Queue L L := .Small ⟨[a, Sample.rawRemote 0], [deadline]⟩
def residual : Queue L L := .Small ⟨[Sample.rawRemote 0], [deadline]⟩

theorem initial_rep : Represents api network (queue parent) firstState := by
  have wf : MachineWellFormed network firstState := by
    unfold MachineWellFormed CanonicalPending DescriptorStoreCoherent DescriptorStoreSorted
      DescriptorListCoherent
    decide
  have sh : Shape (store.small api.marks ⟨[parent, Sample.rawRemote 0], [deadline]⟩) := by
    refine ⟨by unfold FelProof.Ordered; decide, by unfold FelProof.Ordered; decide, ?_, ?_, ?_⟩
    · intro a ha
      change a ∈ [tx 0, remote 0] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨by decide, .inl rfl⟩
      · obtain rfl := List.mem_singleton.mp ha
        exact ⟨by decide, .inl rfl⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨rfl, Nat.zero_le _⟩
    · intro _ h; contradiction
  exact ⟨wf, ⟨_, rfl, sh, wf.1, .refl _, by decide, fun _ => by decide⟩,
    by change 3 ≤ Usize.max; scalar_tac⟩

private theorem guard {q : Queue L L} {s : MachineState Ports} {b : Bool}
    (rep : Represents api network q s)
    (time : (headTime s.pending).any (within network.stopTimeNs (some 118)) = b) :
    Check api q network.stopTimeNs (some 118) b := by
  obtain ⟨t, call, head⟩ := peek_min_time api.store api.marks api.storage api.scan _ _
    rep.model rep.size
  rw [← head] at time
  exact ⟨t, call, by cases t <;> exact time⟩

private theorem remove (a : Raw) (later : ¬ key deadline.key < key a.key)
    (different : key deadline.key ≠ key a.key)
    (distinct : key (Sample.rawRemote 0).key ≠ key a.key) : Pop api (queue a) a residual := by
  simp [Pop, api, queue, residual, store, heap, timers, fel.ScalarFutureEvents.pop_hot,
    fel.FutureEvents.pop_hot, fel.pop_heads, fel.take_min, lt_refines, later, key_eq_refines,
    different, distinct, core.option.Option.map,
    fel.take_min.closure.Insts.CoreOpsFunctionFnOnceTuplePendingEvent.call_once]

private theorem append_wake : Drain api residual [ready] (queue ready) := by
  refine .cons ?_ (.nil _)
  unfold residual
  rw [fel.ScalarFutureEvents.insert_with,
    needs_promotion api.store api.marks ⟨[Sample.rawRemote 0], [deadline]⟩ ready
      (by change 1 ≤ Usize.max; scalar_tac), bind_ok]
  have plain : kind ready.kind ≠ .retransmissionTimeout := by decide
  simp [needsPromotion, Store.small, api, store, fel.FutureEvents.insert, Live.timeout,
    plain, heap, queue]
  rfl

private def firstReply (out : Children) : Reply :=
  ⟨.HostTxComplete, 5#u64, blank, [Host.wake parent 5#u64], 6#u64, out, none⟩

private def secondReply (out : Children) : Reply :=
  ⟨.HostTxReady, 6#u64, blank, send.pair 234#u64 1234#u64 7#u64, 8#u64, out, none⟩

private theorem first_tick :
    ∃ out, Dispatch api network Fired (some 118) (queue parent) firstState parent residual
      (firstReply out) completionFrame ∧ out.val = [ready] := by
  obtain ⟨_, _, _, selected, reserve, out, issue, written, batch⟩ := completion
  refine ⟨out, ⟨guard initial_rep rfl, trivial, remove _ (by decide) (by decide) (by decide), ?_, ?_, ?_⟩, written⟩
  · refine ⟨by decide, rfl, rfl, rfl, ?_, ?_⟩
    · exact ⟨rfl, selected, .complete reserve issue, rfl, batch, rfl, trivial⟩
    · intro row mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · change 2 + out.val.length ≤ Usize.max
    rw [written]; change 2 + 1 ≤ Usize.max; scalar_tac

private theorem second_tick (rep : Represents api network (queue ready) secondState) :
    ∃ out, Dispatch api network Fired (some 118) (queue ready) secondState ready residual
      (secondReply out) serviceFrame := by
  obtain ⟨selected, ⟨rest, head, waiting⟩, out, sent, emit, _⟩ := service_pair
  obtain ⟨_, _, _, _, remote⟩ :=
    service_batch sent none (.nil ..) channel_created.2 network false
      (by exact List.mem_cons_self) rfl rfl rfl (by exact List.mem_cons_self)
      (by decide) source rfl served rfl (by simp)
  refine ⟨out, guard rep rfl, trivial, remove _ (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨by decide, rfl, rfl, rfl, ?_, ?_⟩
    · exact ⟨rfl, selected, .serve head waiting sent emit, rfl, sent.2.2, rfl, trivial⟩
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · obtain rfl := List.mem_singleton.mp mem
        rfl
  · exact ⟨by decide, by decide, by decide, by decide, by decide, remote⟩
  · change 2 + out.val.length ≤ Usize.max
    rw [(sent_result sent).2.2.2.2]
    change 2 + 2 ≤ Usize.max
    scalar_tac

/-- Two iterations, including the first output becoming the next parent
    ahead of the remote packet, and the excluded next completion. -/
theorem two_calls :
    ∃ q, Loop api network Fired (some 118) (queue parent) firstState
      [completionFrame, serviceFrame] q finalState := by
  obtain ⟨out, tick, wrote⟩ := first_tick
  have drain : Drain api residual (firstReply out).output.val (queue ready) := by
    change Drain api residual out.val _
    rw [wrote]
    exact append_wake
  have rep := (iteration laws initial_rep tick (show Retire api residual
    (firstReply out).request residual from rfl) drain).2
  have one : commit network firstState (firstReply out) completionFrame = secondState :=
    committed tick.call
  rw [one] at rep
  obtain ⟨next, tick'⟩ := second_tick rep
  obtain ⟨_, mid, q, retired, pushed, done⟩ := dispatch laws rep tick'
  have two : commit network secondState (secondReply next) serviceFrame = finalState :=
    committed tick'.call
  rw [two] at done
  refine ⟨q, .next tick (show Retire api residual (firstReply out).request residual from rfl)
    drain ?_⟩
  rw [one]
  refine .next tick' retired pushed ?_
  rw [two]
  exact .stop (guard done rfl)

/-- The host's actual contribution to the captured cut. The peer's old
    packet and the timeout survive. The queue and in-service tags for
    payload 96 change even though the wake named payload 0. -/
theorem tcp_projection :
    Run network (graph Fired) (some 118) firstState [completionFrame, serviceFrame] finalState ∧
    finalState.pending = [nextTx 0, remote 0, nextArrival 0, old] ∧
    finalState.emissions = [(tx 0, wire ready false), (wire ready false, nextTx 0),
      (wire ready false, nextArrival 0)] ∧
    (finalState.localState source).committedService = capture.after.busy.toList ∧
    (finalState.localState source).serviceQueue = capture.after.queue ∧
    (finalState.localState source).privateState = (capture.after.ready, capture.after.departed) ∧
    finalState.nextOriginSeq 0 = capture.after.cursor ∧
    finalState.summary.departedBytes = capture.size ∧
    finalState.departures.map (fun r => [r.departure.payload, r.departure.timeNs]) =
      capture.after.trace.take 1 ∧
    (finalState.pending.map fields) =
      [capture.after.pending[0]!, capture.after.pending[16]!, capture.after.pending[32]!,
        capture.after.pending[48]!] ∧
    ownedReferenceCount (ownedInServiceReference network 0 96) (finalState.packetStore source) = 1 ∧
    ownedReferenceCount (ownedQueueReference network 0 96) (finalState.packetStore source) = 0 ∧
    ownedReferenceCount (ownedEventReference network (nextArrival 0)) (finalState.packetStore peer) = 1 := by
  obtain ⟨_, loop⟩ := two_calls
  exact ⟨(run laws initial_rep loop).1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DispatchProof.Tcp
