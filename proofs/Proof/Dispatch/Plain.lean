import Proof.Dispatch.Egress
import Proof.Dispatch.Run
import Proof.Pfc.PhysicalQueue
import Proof.Pfc.PortStateOrdered

/-! # The successful, non-credit FIFO host port

The private projection keeps the pending wake and departure counter.
The slice gives the front-to-back queue contents under the existing
deque contract. Without PFC the queue calls never consult the packet
or flow closures. Their inputs are empty in this instantiation.
A successful lookup of the selected packet, link and next LP, and a
successful intervening departure on completion, are caller obligations.
-/

namespace DispatchProof.Plain

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof
open DispatchSpec FelProof.Live PfcControl PhysicalQueue Reception

abbrev Ports : StateFamily := fun _ => Bool × Nat

def contentsOf (q : Slice event.PayloadId) := q.val.map UScalar.val

def port {k : NodeKind} (q busy : List Nat) (wake : Bool) (departed : Nat)
    (marks : List Nat := []) : RoleState Ports k :=
  ⟨(wake, departed), q, busy, marks⟩

/-- Static bindings for the service. The next LP may be different from
    the physical cable endpoint. -/
structure Route (image : SimulationImage Ports) (s : Service) : Prop where
  source : s.link.source = s.parent.target
  declared : TimeProof.link s.link ∈ image.links
  peer : ∃ peer ∈ image.nodes, s.target.val = peer.id
  bytes : image.payloadBytes s.payload.val = s.bytes.val
  lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service
  path : ∃ minimum channel,
    RustTime.image.RemoteChannel.for_packet_link_to s.link s.target minimum = ok (.Ok channel) ∧
    TimeProof.serviceChannel channel ∈ image.channels ∧ minimum.val ≤ s.bytes.val

/-- The host reads the arrival clock, subtracts propagation and
    publishes with the same cursor. No batch certificate is an input. -/
structure ServiceCalls (s : Service) (before : Children) (d a next last : U64) (out : Children) :
    Prop where
  phase : s.parent.key.phase.val = 2
  size : 0 < s.bytes.val
  room : s.seq.val + 2 ≤ U64.max
  advance : next.val = s.seq.val + 1
  empty : before.val = []
  arrival : s.link.arrival_time_ns s.start s.bytes = ok (.Ok a)
  departure : U64.checked_sub a s.link.propagation_ns = some d
  emit : scalar.pfc.egress.Suffix.emit (.Service s.payload d a (.Ok s.target))
    s.parent s.seq before = ok (.Ok (), last, out)

theorem ServiceCalls.sent {s : Service} {before out : Children} {d a next last : U64}
    (calls : ServiceCalls s before d a next last out) :
    Sent s before d a next last out := by
  have space : before.val.length + 2 ≤ Usize.max := by
    rw [calls.empty]; change 0 + 2 ≤ Usize.max; scalar_tac
  obtain ⟨i, cursor, buf, batch⟩ := (pair_iff s before d a calls.phase).mpr
    ⟨calls.room, space, (time_order s d a calls.arrival calls.departure).2.2.mpr calls.size⟩
  have checked : Sent s before d a i cursor buf := ⟨calls.arrival, calls.departure, batch⟩
  have index : i = next :=
    UScalar.eq_of_val_eq ((sent_result checked).2.2.1.trans calls.advance.symm)
  subst i
  cases ok_injective (calls.emit.symm.trans (service_suffix checked))
  exact checked

def idleResult (image : SimulationImage Ports) (n : NodeDescriptor) (a : Raw) (departed : Nat) :
    TransitionResult Ports n.kind :=
  { nextState := port [] [] false departed
    children := [], packetReferenceIncrements := []
    packetReferenceConsumptions := [ownedEventReference image (wire a false)]
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := []
    decisions := [] }

def blank : Children := alloc.vec.Vec.from [] (by simp)
def emptyQueue : Slice event.PayloadId := Slice.from [] (by simp)

/-- Successful plain port operations, prior to the caller inserting the
    returned vector. The committed and selected packet can be marked.
    A wake is never marked. -/
inductive Fired (image : SimulationImage Ports) :
    model.TransitionHandler → (n : NodeDescriptor) → Raw → Bool → RoleState Ports n.kind →
    U64 → List Recorded → Option scalar.SupersededTimer → TransitionResult Ports n.kind → Prop
  | idle {n : NodeDescriptor} {a : Raw} {pending : Bool} {departed : Nat} {seq link : U64}
      (member : n ∈ image.nodes) (host : n.kind = .host)
      (kind : a.kind = .TxReady) (owner : n.id = a.target.val)
      (call : scalar.pfc.host.ready ops OrderedSet.ops read kinds a.target link
        emptyQueue none pending none none [] [] = ok (.Ok none, emptyQueue, none, false, none)) :
      Fired image .HostTxReady n a false (port [] [] pending departed) seq [] none
        (idleResult image n a departed)
  | complete {n : NodeDescriptor} {a : Raw} {pending reserve flag mark : Bool}
      {q : Slice event.PayloadId} {departed count seq last : U64} {blank out : Children}
      {marks : List Nat}
      (member : n ∈ image.nodes) (host : n.kind = .host)
      (kind : a.kind = .TxComplete) (owner : n.id = a.target.val)
      (unique : (contentsOf q).Nodup) (absent : a.payload.val ∉ contentsOf q)
      (valid : LocalMarksValid image
        (port (k := n.kind) (contentsOf q) [a.payload.val] pending departed.val marks))
      (snapshot : marks.contains a.payload.val = mark)
      (empty : blank.val = []) (phase : a.key.phase.val = 1) (room : seq.val < U64.max)
      (call : scalar.pfc.host.complete ops OrderedSet.ops read kinds a q
        (some a.payload) pending departed none [] [] = ok (.Ok reserve, none, flag, count))
      (issue : scalar.pfc.host.Completion.issue reserve a (.Ok ()) seq blank =
        ok (.Ok (), last, out)) :
      Fired image .HostTxComplete n a mark
        (port (contentsOf q) [a.payload.val] pending departed.val marks) seq
        (if reserve then [Host.wake a seq] else []) none
        (Egress.finishFrame image n (pending, departed.val) (flag, count.val) (contentsOf q)
          marks a seq reserve mark).result
  | serve {n : NodeDescriptor} {s : Service} {pending : Bool} {departed : Nat}
      {q rest : Slice event.PayloadId} {d a next last : U64} {blank out : Children}
      {marks : List Nat}
      (member : n ∈ image.nodes) (host : n.kind = .host)
      (kind : s.parent.kind = .TxReady) (owner : n.id = s.parent.target.val)
      (head : q.val = s.payload :: rest.val)
      (unique : (contentsOf rest).Nodup)
      (valid : LocalMarksValid image
        (port (k := n.kind) (s.payload.val :: contentsOf rest) [] pending departed marks))
      (snapshot : marks.contains s.payload.val = s.marked) (route : Route image s)
      (call : scalar.pfc.host.ready ops OrderedSet.ops read kinds s.parent.target s.link.id
        q none pending none none [] [] = ok (.Ok (some (s.link.id, s.payload)),
          rest, some s.payload, false, none))
      (time : ServiceCalls s blank d a next last out) :
      Fired image .HostTxReady n s.parent false
        (port (s.payload.val :: contentsOf rest) [] pending departed marks) s.seq
        (servicePair s d a next) none
        (Egress.startFrame image n (pending, departed) (false, departed) (contentsOf rest)
          marks s d a next).result

variable {image : SimulationImage Ports} {n : NodeDescriptor} {e : Event}
    {input : RoleState Ports n.kind} {r : TransitionResult Ports n.kind}

/-- The extracted branch calls suffice to construct a return, including
    resolution, the ordered batch and the absence of retirement. -/
theorem returned {h p ce seq rows req}
    (call : Fired image h n p ce input seq rows req r) :
    ∃ blank last out,
      Returned (Fired image) n p ce input r ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  cases call with
  | idle member host kind owner _ =>
    refine ⟨blank, seq, blank, owner, ?_, keep, rfl, .nil .., rfl, trivial⟩
    rw [host, kind]
    rfl
  | @complete _ a pending reserve flag mark q departed count seq last blank out marks
      member host kind owner unique absent valid snapshot empty phase room complete issue =>
    obtain ⟨_, _, ran, batch⟩ := Host.issue p seq blank reserve phase (fun _ => room)
      (by rw [empty]; change 0 < Usize.max; scalar_tac)
    cases ok_injective (issue.symm.trans ran)
    refine ⟨blank, last, out, owner, ?_, keep, empty, batch, ?_, trivial⟩
    · rw [host, kind]; rfl
    · cases reserve <;> rfl
  | @serve _ s pending departed q rest d a next last blank out marks member host kind owner
      head unique valid snapshot route ready time =>
    refine ⟨blank, last, out, owner, ?_, keep, time.empty, pair_batch time.sent, rfl, trivial⟩
    rw [host, kind]
    rfl

/-- In this projection the six behavioral obligations are theorems. -/
theorem effects (oracle : DescriptorOracleWellFormed image)
    (tr : graph (Fired image) n e input r) (machine : MachineState Ports) :
    Effects image machine ⟨n, e, input, r⟩ := by
  obtain ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ := tr
  have op : Fired image h n p ce input seq rows req r := returned.called
  cases op with
  | idle _ _ kind _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [idleResult, port, ReferenceIncrementsValid, stateReferenceIncrements,
        stateReferenceConsumptions, ownedRoleStateReferences, listBagDifference,
        eventPacketReferences, TimerUpdateValid, FeedbackTimerEffect, cancelledTimer,
        WireEffectsValid, EventMarkValid, LocalMarksValid, RoleState.wireCopies,
        RemoteChildrenCertified, wire, kind, EventProof.kind]
  | complete _ _ kind owner unique absent valid snapshot _ _ =>
    exact Egress.finished image _ _ _ _ _ _ _ _ _ kind owner unique absent valid snapshot
      (oracle _).1 machine
  | serve _ _ kind owner _ unique valid snapshot route _ time =>
    obtain ⟨minimum, channel, made, present, size⟩ := route.path
    exact (Egress.started image _ _ _ _ _ _ time.sent kind owner unique valid snapshot made
      route.declared route.source route.bytes route.lane present size machine).1

theorem laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Fired image) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    have op : Fired image h n p ce input seq rows req r := returned.called
    cases op with
    | idle => simp [idleResult]
    | complete member host _ owner =>
      intro child mem
      simp only [Egress.finishFrame] at mem
      split at mem
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨n, member, owner.symm, by rw [host]; trivial⟩
      · contradiction
    | serve member host _ owner _ _ _ _ route =>
      intro child mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨n, member, owner.symm, by rw [host]; trivial⟩
      · obtain rfl := List.mem_singleton.mp mem
        obtain ⟨peer, here, target⟩ := route.peer
        exact ⟨peer, here, target, by cases peer.kind <;> trivial⟩
  · rintro n e input r ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    have op : Fired image h n p ce input seq rows req r := returned.called
    have keyId := fun i => (oracle i).1
    cases op <;> simp [idleResult, Egress.finishFrame, Egress.startFrame, ownedEventReference,
      ownedInServiceReference, ownedQueueReference, keyId]

theorem observations (image : SimulationImage Ports) :
    TransitionObservationsUseEventKey (graph (Fired image)) := by
  rintro n e input r ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
  have op : Fired image h n p ce input seq rows req r := returned.called
  cases op <;> simp [ObservationRecordsUseEventKey, idleResult, Egress.finishFrame, Egress.startFrame]

variable {H M A : Type} {c : Containers H M A} {s popped : Queue H M}
    {before : MachineState Ports} {b : Reply} {f : Frame Ports} {a : Raw} {cut : Option Nat}

/-- A plain port call needs no separate release, acquisition, next owner,
    timer, wire, or channel premise to run the queue transition. -/
theorem tick (oracle : DescriptorOracleWellFormed image)
    (check : Check c s image.stopTimeNs cut true) (setup : Configured c s)
    (pop : Pop c s a popped)
    (call : Called image (Fired image) c.marks before a b f)
    (room : (dispatchResidue f.parent f.result.supersededTimer before.pending).length +
      b.output.val.length ≤ Usize.max) :
    Dispatch c image (Fired image) cut s before a popped b f := by
  have tr := call.transition
  rw [← call.input] at tr
  exact ⟨check, setup, pop, call, effects oracle tr before, room⟩

/-- An empty FIFO clears the wake flag and emits nothing. The wake
    payload need not designate an extant queued packet. -/
theorem idle {p : Raw} (member : n ∈ image.nodes) (host : n.kind = .host)
    (kind : p.kind = .TxReady) (owner : n.id = p.target.val)
    (pending : Bool) (departed : Nat) (seq link : U64) :
    Fired image .HostTxReady n p false (port [] [] pending departed) seq [] none
      (idleResult image n p departed) :=
  .idle (link := link) member host kind owner (by
    simp [scalar.pfc.host.ready, ops, emptyQueue, core.option.Option.is_some])

/-- A successful raw port operation on a popped event determines a valid
    next state and a successful insertion of exactly the emitted vector.
    No handler return certificate or post-state property is assumed. -/
theorem invoke {h} {seq : U64} {rows : List Recorded} (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (initial : Represents c image s before)
    (check : Check c s image.stopTimeNs cut true) (setup : Configured c s)
    (pop : Pop c s a popped)
    (cursor : seq.val = before.nextOriginSeq n.id)
    (op : Fired image h n a (c.marks a) (before.localState n) seq rows none r)
    (marks : ∀ x ∈ rows, c.marks x.event = x.marked)
    (room : (dispatchResidue (project c.marks a) r.supersededTimer before.pending).length +
      rows.length ≤ Usize.max) :
    let f : Frame Ports := ⟨n, project c.marks a, before.localState n, r⟩
    ∃ b out, b.handler = h ∧ b.records = rows ∧ b.request = none ∧
      Dispatch c image (Fired image) cut s before a popped b f ∧
      Drain c popped b.output.val out ∧
      Step image (graph (Fired image)) cut before f (commit image before b f) ∧
      Represents c image out (commit image before b f) := by
  intro f
  have member : n ∈ image.nodes := by
    have sub : ∀ {p ce input seq rows req h},
        Fired image h n p ce input seq rows req r → n ∈ image.nodes := by
      intro p ce input seq rows req h fired
      cases fired <;> assumption
    exact sub op
  obtain ⟨buf, last, out, ret⟩ := returned op
  let b : Reply := ⟨h, seq, buf, rows, last, out, none⟩
  have call : Called image (Fired image) c.marks before a b f :=
    ⟨member, rfl, rfl, cursor, ret, marks⟩
  have length : b.output.val.length = rows.length := by
    obtain ⟨_, _, emitted⟩ := batch_result call.returned.batch
    rw [emitted, call.returned.empty, List.nil_append, List.length_map]
  have turn := tick oracle check setup pop call (by rw [length]; exact room)
  obtain ⟨step, mid, final, retire, drain, after⟩ := dispatch (laws ids oracle) initial turn
  change mid = popped at retire
  subst mid
  exact ⟨b, final, rfl, rfl, rfl, turn, drain, step, after⟩

end DispatchProof.Plain
