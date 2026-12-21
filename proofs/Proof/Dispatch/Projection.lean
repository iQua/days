import Proof.Dispatch.Capture
import Proof.Dispatch.Plain
import Proof.Dispatch.Arena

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

open Plain (Ports port)
def source : NodeDescriptor := { id := 0, kind := .host, stateSlot := 0 }
def peer : NodeDescriptor := { id := 19, kind := .switch, stateSlot := 0 }
/-- The cable endpoint is distinct from the LP receiving the arrival. -/
def physical : NodeDescriptor := { id := 16, kind := .switch, stateSlot := 1 }
def packet (p : Nat) : PacketIdentity := ⟨p, 0, 1460, .data⟩
def old := FelProof.Witness.timeout 0
def initial := [tx 0, remote 0, old]
def channel : RustTime.image.RemoteChannel :=
  { source := line.source, target := send.target, link := line.id,
    event_kind := .RemoteArrival, min_delay_ns := 1001#u64 }
def network : SimulationImage Ports :=
  { stopTimeNs := captured.stop, nodes := [source, peer, physical]
    stateArena := fun
      | .host => [port [96] [0] false 0]
      | .switch => [port [] [] false 0, port [] [] false 0]
    physicalSwitch := fun i => if i = peer.id then physical.id else i
    links := [TimeProof.link line], channels := [TimeProof.serviceChannel channel]
    initialEvents := initial, initialNextOriginSeq := fun i => if i = 0 then 5 else 0
    packetIdentity := packet, payloadBytes := fun p => (packet p).sizeBytes
    pinnedPayloads := fun _ => []
    initialPacketStore := fun i =>
      if i = 0 then [⟨packet 0, [.pendingEvent (tx 0).key, .inService 0 0]⟩,
        ⟨packet 96, [.queueEntry 0 96]⟩]
      else if i = peer.id then [⟨packet 0, [.pendingEvent (remote 0).key]⟩] else []
    armedTimers := fun n _ => if n = source then [(0, timer)] else [] }

def fallback (n : NodeDescriptor) : RoleState Ports n.kind := port [] [] false 0

def firstState := prepared network fallback

def completionFrame : Frame Ports :=
  Egress.finishFrame network source (false, 0) (true, 1) [96] [] parent 5#u64 true false
def serviceFrame : Frame Ports :=
  Egress.startFrame network source (true, 1) (false, 1) [] [] send 234#u64 1234#u64 7#u64
def completed : TransitionResult Ports .host := completionFrame.result
def served : TransitionResult Ports .host := serviceFrame.result

def secondState := materializeScalarResult network source (tx 0) completed firstState
def finalState := materializeScalarResult network source (wire ready false) served secondState

abbrev Fired := Plain.Fired network

private local instance (k : NodeKind) (e : EventKind) : Decidable (roleSupports k e) := by
  cases k <;> cases e <;> unfold roleSupports <;> infer_instance

private theorem created (l : RustTime.image.LinkDescriptor) (target bytes delay : U64)
    (rate : l.rate_bps.val ≠ 0)
    (fits : serializationTimeNs bytes.val l.rate_bps.val ≤ U64.max)
    (bound : linkDelayNs (TimeProof.link l) bytes.val ≤ U64.max)
    (value : delay.val = linkDelayNs (TimeProof.link l) bytes.val) :
    RustTime.image.RemoteChannel.for_packet_link_to l target bytes =
      ok (.Ok { source := l.source, target := target, link := l.id,
                event_kind := .RemoteArrival, min_delay_ns := delay }) := by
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

theorem laws : Laws network Fired :=
  Plain.laws (by unfold UniqueNodeIds; decide) (fun _ => ⟨rfl, rfl⟩)

theorem route : Plain.Route network send :=
  ⟨rfl, List.mem_cons_self, ⟨peer, by decide, rfl⟩, rfl, rfl,
    1#u64, channel, channel_created.2, List.mem_cons_self, by decide⟩

def api : Containers L L Unit :=
  ⟨store, fun _ => false, storage (fun _ _ _ => fail .panic), bit_scan _, search,
    allocate, (), allocates _⟩
def deadline : Raw :=
  { key := { time_ns := 1000000000#u64, phase := 1#u16, origin_node := 0#u64,
             origin_seq := 1#u64 },
    target := 0#u64, kind := .RetransmissionTimeout, payload := 96#u64 }
def queue (a : Raw) : Queue L L :=
  .Small { heap := [a, Sample.rawRemote 0], timers := [deadline] }
def residual : Queue L L :=
  .Small { heap := [Sample.rawRemote 0], timers := [deadline] }

theorem initial_rep : Represents api network (queue parent) firstState := by
  have wf : MachineWellFormed network firstState := by
    unfold MachineWellFormed CanonicalPending DescriptorStoreCoherent DescriptorStoreSorted
      DescriptorListCoherent
    decide
  have sh : Shape (store.small api.marks
      { heap := [parent, Sample.rawRemote 0], timers := [deadline] }) := by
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
    needs_promotion api.store api.marks
      { heap := [Sample.rawRemote 0], timers := [deadline] } ready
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
  refine ⟨out, Plain.tick laws.oracle (guard initial_rep rfl) trivial
    (remove _ (by decide) (by decide) (by decide)) ?_ ?_, written⟩
  · refine ⟨by decide, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨rfl, selected, ?_, rfl, batch, rfl, trivial⟩
      exact Plain.Fired.complete (n := source) (a := parent) (q := waiting)
        (pending := false) (reserve := true) (flag := true) (mark := false)
        (departed := 0#u64) (count := 1#u64) (marks := [])
        List.mem_cons_self rfl rfl rfl (by decide) (by decide) (by simp [LocalMarksValid, port])
        rfl rfl rfl (by change 5 < U64.max; scalar_tac) reserve issue
    · intro row mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
  · change 2 + out.val.length ≤ Usize.max
    rw [written]; change 2 + 1 ≤ Usize.max; scalar_tac

private theorem second_tick (rep : Represents api network (queue ready) secondState) :
    ∃ out, Dispatch api network Fired (some 118) (queue ready) secondState ready residual
      (secondReply out) serviceFrame := by
  obtain ⟨selected, ⟨rest, head, popped⟩, out, sent, emit, _⟩ := service_pair
  refine ⟨out, Plain.tick laws.oracle (guard rep rfl) trivial
    (remove _ (by decide) (by decide) (by decide)) ?_ ?_⟩
  · refine ⟨by decide, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨rfl, selected, ?_, rfl, sent.2.2, rfl, trivial⟩
      have op := Plain.Fired.serve (image := network) (n := source) (s := send)
        (q := waiting) (rest := rest) (pending := true) (departed := 1) (marks := [])
        List.mem_cons_self rfl rfl rfl (by rw [popped]; rfl)
        (by simp [Plain.contentsOf, popped]) (by simp [LocalMarksValid, port]) rfl
        route head (show Plain.ServiceCalls send blank 234#u64 1234#u64 7#u64 8#u64 out from
          ⟨rfl, by decide, by change 6 + 2 ≤ U64.max; scalar_tac,
            rfl, rfl, sent.1, sent.2.1, emit⟩)
      rw [show Plain.contentsOf rest = [] by simp [Plain.contentsOf, popped]] at op
      exact op
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · obtain rfl := List.mem_singleton.mp mem
        rfl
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
