import Proof.Dispatch.Model
import Proof.Dispatch.Fresh
import Proof.Dispatch.Clock

/-! # The body of the two `tx_ready` arms

`host_tx_ready` and `switch_tx_ready` spend the ready token. When the port has
a packet it may serve, that packet leaves the queue for the wire, and the call
sends its completion and its arrival at the next LP. `Serves` states this for
a packet at any position of the queue, so a discipline or a PFC pause may pass
over the head. A control frame ahead of the service is not covered. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open ServiceProof TimeProof

/-- What the rows supply to the body, as functions of the private state. -/
structure Port (R : NodeKind → Type) where
  /-- The queue position of the packet that leaves, if one may leave. -/
  pick : (k : NodeKind) → R k → Raw → List Nat → List Seen → Option Nat
  /-- The link out of the port, and the next LP of a packet. -/
  path : (k : NodeKind) → R k → image.PacketDescriptor → Option (Hop × U64)
  /-- The discipline's own step for the packet at a position. -/
  start : (k : NodeKind) → R k → List Seen → Nat → Raw → R k
  /-- What the packet brings to the next LP besides itself, from the state
      before the service. HPCC's record is the only case. -/
  hands : (k : NodeKind) → R k → List Seen → Nat → Service → Prop := fun _ _ _ _ _ => True

variable {X : Type} {R : NodeKind → Type}

section Frame

variable (image : SimulationImage (family R)) (n : NodeDescriptor)

/-- The private state after a token that serves nothing. -/
def spent {T : Type} (p : Private T) : Private T := { p with wake := false }

/-- The private state after the packet at position `i` starts service. -/
def started {T : Type} (p : Private T) (rest : T) (i seq : Nat) : Private T :=
  { p with wake := false, cursor := seq + 2, waiting := p.waiting.eraseIdx i
           serving := p.waiting[i]?.toList, rest := rest }

/-- Nothing may leave: the call only spends the token. -/
def idleFrame (p : Private (R n.kind)) (q marks : List Nat) (a : Raw) : Frame (family R) :=
  let e := wire a false
  ⟨n, e, ⟨p, q, [], marks⟩,
    { nextState := ⟨spent p, q, [], marks⟩, children := [], packetReferenceIncrements := []
      packetReferenceConsumptions := [ownedEventReference image e], summaryDelta := RunSummary.zero
      observedPackets := [], arrivals := [], departures := [], decisions := [] }⟩

/-- The marks follow the wire copies in order, and the served packet is now
    the last of them. -/
def remark (marks : List Nat) (id : Nat) : List Nat :=
  marks.filter (· != id) ++ (if marks.contains id then [id] else [])

/-- The packet `s.payload` leaves position `i` of the queue. -/
def serveFrame (p new : Private (R n.kind)) (q marks : List Nat) (i : Nat) (s : Service)
    (d arr next : U64) : Frame (family R) :=
  let e := wire s.parent false
  let id := s.payload.val
  ⟨n, e, ⟨p, q, [], marks⟩,
    { nextState := ⟨new, q.eraseIdx i, [id], remark marks id⟩
      children := (servicePair s d arr next).map Recorded.wire
      packetReferenceIncrements := [ownedInServiceReference image n.id id]
      packetReferenceConsumptions := [ownedEventReference image e, ownedQueueReference image n.id id]
      summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := []
      decisions := [⟨n.id, e.key, id, true⟩] }⟩

end Frame

/-- **A declared channel covers a packet of `bytes` bytes on the link `l` to `t`**: its
    delay is at most the packet's. -/
def Declares (image : SimulationImage (family R)) (l : RustTime.image.LinkDescriptor) (t bytes : Nat) : Prop :=
  ∃ c ∈ image.channels, c.eventKind = .remoteArrival ∧ c.lane = .service ∧ c.link = l.id.val ∧
    c.source = l.source.val ∧ c.target = t ∧ c.minDelayNs ≤ linkDelayNs (link l) bytes

/-- What the image must say about a packet that goes on a link: the link is
    declared and leaves this LP, the packet has its declared size and uses the
    service lane, and a channel to the next LP covers it. -/
structure Routed (image : SimulationImage (family R)) (s : Service) : Prop where
  source : s.link.source = s.parent.target
  declared : TimeProof.link s.link ∈ image.links
  peer : ∃ peer ∈ image.nodes, s.target.val = peer.id
  bytes : image.payloadBytes s.payload.val = s.bytes.val
  lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service
  path : Declares image s.link s.target.val s.bytes.val

/-- The declared channel certifies the arrival at the next LP. The completion is local. -/
theorem Routed.certified {image : SimulationImage (family R)} {s : Service} (routed : Routed image s)
    {before out : Children} {d a next last : U64} (sent : Sent s before d a next last out) (mark : Bool)
    {node : NodeDescriptor} (owner : node.id = s.parent.target.val)
    (result : TransitionResult (family R) node.kind)
    (children : result.children = (servicePair s d a next).map Recorded.wire) :
    RemoteChildrenCertified image node (wire s.parent mark) result := by
  intro child mem remote
  rw [children] at mem
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (remote owner.symm).elim
  · obtain ⟨c, declared, event, lane, link', source, target, delay⟩ := routed.path
    refine ⟨c, declared, ⟨?_, target, event, by rw [lane]; exact routed.lane.symm⟩, ?_⟩
    · rw [source, owner, routed.source]
    · unfold ChannelAdvance
      rw [lane]
      refine ⟨link s.link, routed.declared, link', source.symm, ?_, ?_⟩
      · change _ ≤ linkDelayNs _ (image.payloadBytes s.payload.val)
        rw [routed.bytes]; exact delay
      · have arrival := ((arrival_iff _ _ _ _).mp sent.1).2
        change s.parent.key.time_ns.val + c.minDelayNs ≤ a.val
        exact arrival ▸ Nat.add_le_add_left delay _

/-- The service `s` is the one that the port starts for position `i`. -/
structure Leaves {k : NodeKind} (image : SimulationImage (family R)) (port : Port R)
    (a : Raw) (seq : U64) (p : Private (R k)) (q marks : List Nat) (i : Nat) (s : Service)
    (d arr next : U64) : Prop where
  parent : s.parent = a
  first : s.seq = seq
  hop : s.hop = 0
  at' : q[i]? = some s.payload.val
  packet : ∃ stamp packet, p.waiting[i]? = some (some (stamp, packet)) ∧
    s.bytes = packet.size_bytes ∧ port.path k p.rest packet = some (s.link, s.target)
  marked : marks.contains s.payload.val = s.marked
  sent : ∃ last out, Sent s Plain.blank d arr next last out
  routed : Routed image s
  handed : port.hands k p.rest p.waiting i s := by trivial

/-- **The body of `host_tx_ready` and `switch_tx_ready`.** -/
def Serves (image : SimulationImage (family R)) (port : Port R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ (p : Private (R n.kind)) (q marks : List Nat),
      n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .TxReady ∧ handler h = (n.kind, .txReady) ∧
      a.key.phase.val = 2 ∧ mark = false ∧ input = ⟨p, q, [], marks⟩ ∧ q.Nodup ∧
      LocalMarksValid image input ∧ req = none ∧
      match port.pick n.kind p.rest a q p.waiting with
      | none => rows = [] ∧ r = (idleFrame image n p q marks a).result
      | some i => ∃ s d arr next, Leaves image port a seq p q marks i s d arr next ∧
          rows = servicePair s d arr next ∧
          r = (serveFrame image n p (started p (port.start n.kind p.rest p.waiting i a) i seq.val)
            q marks i s d arr next).result

section Effects

variable {image : SimulationImage (family R)} {n : NodeDescriptor}

theorem mem_remark {marks : List Nat} {id m : Nat} : m ∈ remark marks id ↔ m ∈ marks := by
  by_cases h : marks.contains id = true <;> by_cases e : m = id
  · subst e; simpa [remark, h] using List.contains_iff_mem.mp h
  · simp [remark, h, e]
  · subst e; simpa [remark, h] using fun mem => h (List.contains_iff_mem.mpr mem)
  · simp [remark, h, e]

theorem nodup_remark {marks : List Nat} {id : Nat} (unique : marks.Nodup) :
    (remark marks id).Nodup := by
  unfold remark
  split
  · refine List.nodup_append.mpr ⟨unique.filter _, by simp, ?_⟩
    intro a mem b here eq
    obtain rfl := List.mem_singleton.mp here
    simp [eq] at mem
  · simpa using unique.filter _

private theorem erased {q : List Nat} {i p : Nat} (at' : q[i]? = some p) :
    q.Perm (p :: q.eraseIdx i) := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact (List.getElem_cons_eraseIdx_perm fits).symm

private theorem distinct (p q : Nat) :
    ownedQueueReference image n.id p ≠ ownedInServiceReference image n.id q := by
  intro same
  cases congrArg OwnedPacketReference.owner same

private theorem queued {q : List Nat} (unique : q.Nodup) :
    (q.map (ownedQueueReference image n.id)).Nodup := by
  apply unique.map
  intro a b h
  cases congrArg OwnedPacketReference.owner h
  rfl

private theorem exchange {ys xs : List OwnedPacketReference} {a b : OwnedPacketReference}
    (perm : ys.Perm (a :: xs)) (different : a ≠ b) :
    [a].Perm (listBagDifference ys (xs ++ [b])) ∧
    [b].Perm (listBagDifference (xs ++ [b]) ys) := by
  constructor <;> rw [List.perm_iff_count] <;> intro x <;>
    rw [count_listBagDifference, perm.count_eq] <;>
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]
  all_goals split <;> split <;> first | omega | grind

theorem served {p new : Private (R n.kind)} {q marks : List Nat} {i : Nat} {s : Service}
    {d arr next last : U64} {out : Children} (sent : Sent s Plain.blank d arr next last out)
    (ready : s.parent.kind = .TxReady) (owner : n.id = s.parent.target.val) (unique : q.Nodup)
    (at' : q[i]? = some s.payload.val)
    (valid : LocalMarksValid image (⟨p, q, [], marks⟩ : RoleState (family R) n.kind))
    (snapshot : marks.contains s.payload.val = s.marked) (routed : Routed image s)
    (machine : MachineState (family R)) :
    Effects image machine (serveFrame image n p new q marks i s d arr next) := by
  let f := serveFrame image n p new q marks i s d arr next
  have parent : f.parent.kind = .txReady := congrArg kind ready
  have perm := erased at'
  have moved := exchange (perm.map (ownedQueueReference image n.id))
    (distinct (image := image) (n := n) s.payload.val s.payload.val)
  have updated : LocalMarksValid image f.result.nextState := by
    refine ⟨nodup_remark valid.1, fun m hm => ?_⟩
    replace hm : m ∈ marks := mem_remark.mp hm
    refine ⟨?_, (valid.2 m hm).2⟩
    have mem : m ∈ q := by simpa [RoleState.wireCopies] using (valid.2 m hm).1
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | rest
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ rest
  refine ⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩
  · rw [eventPacketReferences, parent]
    simpa [f, serveFrame, stateReferenceConsumptions, ownedRoleStateReferences] using
      moved.1.cons (ownedEventReference image f.parent)
  · simpa [ReferenceIncrementsValid, f, serveFrame, stateReferenceIncrements,
      ownedRoleStateReferences] using moved.2
  · simp only [serveFrame, ownedRoleStateReferences, List.map_singleton]
    refine List.nodup_append.mpr ⟨queued (unique.sublist (List.eraseIdx_sublist ..)), by simp, ?_⟩
    intro r hr t ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact distinct m s.payload.val
  · refine ⟨by intro h; contradiction,
      fun done => absurd (parent.symm.trans done) (by decide), valid, updated, ?_, ?_,
      service_marks f.input s d arr next snapshot, by simp [serveFrame]⟩
    · intro m _ h
      refine mem_remark.mpr ?_
      simpa [serveFrame, incomingMark, wire] using h
    · intro m hm
      have hm : m ∈ marks := mem_remark.mp hm
      exact .inl (by simp [serveFrame, incomingMark, wire, hm])
  · exact routed.certified sent false owner f.result rfl

theorem idled {p : Private (R n.kind)} {q marks : List Nat} {a : Raw}
    (ready : a.kind = .TxReady) (unique : q.Nodup)
    (valid : LocalMarksValid image (⟨p, q, [], marks⟩ : RoleState (family R) n.kind))
    (machine : MachineState (family R)) : Effects image machine (idleFrame image n p q marks a) := by
  let f := idleFrame image n p q marks a
  have parent : f.parent.kind = .txReady := congrArg kind ready
  refine ⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩
  · rw [eventPacketReferences, parent, List.perm_iff_count]
    intro r
    simp [idleFrame, stateReferenceConsumptions, ownedRoleStateReferences, List.count_cons,
      count_listBagDifference]
  · simp only [idleFrame, ReferenceIncrementsValid, stateReferenceIncrements,
      ownedRoleStateReferences, List.perm_iff_count]
    intro r
    simp [count_listBagDifference]
  · simpa [idleFrame, ownedRoleStateReferences] using queued unique
  · refine ⟨by intro h; contradiction,
      fun done => absurd (parent.symm.trans done) (by decide), valid, valid, ?_, ?_, by simp [idleFrame],
      by simp [idleFrame]⟩
    · intro m _ h; simpa [idleFrame, incomingMark, wire] using h
    · intro m hm
      have hm : m ∈ marks := hm
      exact .inl (by simp [idleFrame, incomingMark, wire, hm])
  · simp [RemoteChildrenCertified, idleFrame]

end Effects

variable {image : SimulationImage (family R)} {port : Port R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

theorem Serves.advances {image : SimulationImage (family R)} {port : Port R} :
    ∀ {h n a mark input seq rows req r}, Serves image port h n a mark input seq rows req r →
      rows ≠ [] → origin r.nextState = seq.val + rows.length := by
  rintro h n a mark input seq rows req r ⟨p, q, marks, _, _, _, _, _, _, _, _, _, _, call⟩ some
  split at call
  · exact absurd call.1 some
  · obtain ⟨s, d, arr, next, _, rfl, rfl⟩ := call; rfl

/-- The result is a function of the arm's inputs and the cursor. -/
theorem Serves.determinate : Determinate (Serves image port) := by
  intro h n a mark input seq rows rows' req req' r r'
    ⟨p, q, marks, _, _, _, _, _, _, same, _, _, _, call⟩
    ⟨p', q', marks', _, _, _, _, _, _, same', _, _, _, call'⟩
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj (same.symm.trans same')
  split at call
  · rename_i none
    simp only [none] at call'
    rw [call.2, call'.2]
  · rename_i i some
    simp only [some] at call'
    obtain ⟨s, d, arr, next, one, _, rfl⟩ := call
    obtain ⟨s', d', arr', next', two, _, rfl⟩ := call'
    obtain rfl : s = s' := by
      obtain ⟨_, packet, seen, bytes, path⟩ := one.packet
      obtain ⟨_, packet', seen', bytes', path'⟩ := two.packet
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj (seen.symm.trans seen')))
      obtain ⟨link, target⟩ := Prod.mk.inj (Option.some.inj (path.symm.trans path'))
      have payload : s.payload = s'.payload :=
        UScalar.eq_of_val_eq (Option.some.inj (one.at'.symm.trans two.at'))
      have marked : s.marked = s'.marked := by rw [← one.marked, ← two.marked, payload]
      obtain ⟨⟩ := s
      obtain ⟨⟩ := s'
      simp only [Service.mk.injEq]
      exact ⟨one.parent.trans two.parent.symm, link, payload, target, bytes.trans bytes'.symm,
        one.first.trans two.first.symm, one.hop.trans two.hop.symm, marked⟩
    obtain ⟨last, out, sent⟩ := one.sent
    obtain ⟨last', out', sent'⟩ := two.sent
    obtain ⟨rfl, rfl, rfl, _⟩ := sent_unique sent sent'
    rfl

theorem Serves.effects (call : Serves image port h n a mark input seq rows req r)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, marks, _, owner, ready, _, _, rfl, rfl, unique, valid, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call; exact idled ready unique valid machine
  · obtain ⟨s, d, arr, next, one, _, rfl⟩ := call
    obtain ⟨last, out, sent⟩ := one.sent
    obtain rfl := one.parent
    exact served sent ready owner unique one.at' valid one.marked one.routed machine

/-- A service records no departure and no arrival. -/
theorem Serves.keys (call : Serves image port h n a mark input seq rows req r) :
    ObservationRecordsUseEventKey (wire a mark) r := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, _, _, _, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call; simp [ObservationRecordsUseEventKey, idleFrame]
  · obtain ⟨s, d, arr, next, _, _, rfl⟩ := call; simp [ObservationRecordsUseEventKey, serveFrame]

/-- **A ready token chooses the packet that goes into service**, and says so. -/
theorem Serves.decided (call : Serves image port h n a mark input seq rows req r) :
    Decided image n (wire a mark) input r := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call
    exact ⟨by simp [idleFrame], fun packet => by simp [SelectionIntroduced, idleFrame],
      by simp [ServiceDecisionChildrenMatch, idleFrame]⟩
  · obtain ⟨s, d, arr, next, one, _, rfl⟩ := call
    obtain rfl := one.parent
    refine ⟨by simp [serveFrame, wire, ready, kind], fun packet => ?_, ?_⟩
    · simp [SelectionIntroduced, serveFrame]
    · have lane := one.routed.lane
      simp [ServiceDecisionChildrenMatch, serveFrame, servicePair, Service.done, Service.arrival, Recorded.wire,
        wire, kind, lane]

theorem Serves.returned (call : Serves image port h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Serves image port) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, marks, _, owner, ready, branch, _, _, _, _, _, rfl, call⟩ := call
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, branch, ready]; rfl
  split at call
  · obtain ⟨rfl, rfl⟩ := call
    exact ⟨Plain.blank, seq, Plain.blank, owner, resolved, keep, rfl, .nil .., rfl, trivial⟩
  · obtain ⟨s, d, arr, next, one, rfl, rfl⟩ := call
    obtain ⟨last, out, sent⟩ := one.sent
    obtain rfl := one.parent
    obtain rfl := one.first
    exact ⟨Plain.blank, last, out, owner, resolved, keep, rfl, pair_batch sent, rfl, trivial⟩

theorem Serves.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Serves image port) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, member, owner, _, _, _, _, _, _, _, _, call⟩ := returned.called
    intro child mem
    split at call
    · obtain ⟨_, rfl⟩ := call; simp [idleFrame] at mem
    · obtain ⟨s, d, arr, next, one, _, rfl⟩ := call
      obtain rfl := one.parent
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨n, member, owner.symm, by cases n.kind <;> trivial⟩
      · obtain rfl := List.mem_singleton.mp mem
        obtain ⟨peer, here, target⟩ := one.routed.peer
        exact ⟨peer, here, target, by cases peer.kind <;> trivial⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, _, _, _, _, _, _, _, _, _, _, call⟩ := returned.called
    have keyId := fun i => (oracle i).1
    split at call
    · obtain ⟨_, rfl⟩ := call
      simp [idleFrame, ownedEventReference, keyId]
    · obtain ⟨s, d, arr, next, one, _, rfl⟩ := call
      simp [serveFrame, ownedEventReference, ownedInServiceReference, ownedQueueReference, keyId]

/-- **The protocol half of `Arm` for both `tx_ready` arms.** -/
theorem Serves.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Serves image port) where
  laws := Serves.laws ids oracle
  emit := Serves.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, marks, _, _, ready, _, _, _, _, _, _, _, call⟩ := ret.called
    refine (no_timer _ _ _ (by simp [wire, ready, kind]) ?_ []).1
    split at call
    · obtain ⟨_, rfl⟩ := call; rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := call; rfl
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Serves.effects ret.called s

/-! ## What the arm owes the machine -/

variable {s : MachineState (family R)}

/-- The wire changes in one of two ways. -/
theorem Serves.shape (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    a.kind = .TxReady ∧ (s.localState n).committedService = [] ∧
      (s.localState n).serviceQueue.Nodup ∧
      ((r.children = [] ∧ r.nextState.serviceQueue = (s.localState n).serviceQueue ∧
          r.nextState.committedService = []) ∨
        ∃ (i : Nat) (v : Service) (d arr next : U64), v.parent = a ∧
          (s.localState n).serviceQueue[i]? = some v.payload.val ∧
          r.nextState.serviceQueue = (s.localState n).serviceQueue.eraseIdx i ∧
          r.nextState.committedService = [v.payload.val] ∧
          r.children = (servicePair v d arr next).map Recorded.wire ∧
          (∃ last out, Sent v Plain.blank d arr next last out)) := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, same, unique, _, _, call⟩ := call
  refine ⟨ready, by rw [same], by rw [same]; exact unique, ?_⟩
  rw [same]
  split at call
  · obtain ⟨_, rfl⟩ := call; exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i i _
    obtain ⟨v, d, arr, next, one, _, rfl⟩ := call
    exact .inr ⟨i, v, d, arr, next, one.parent, one.at', rfl, rfl, rfl, one.sent⟩

/-- **A service sends nothing before its token.** -/
theorem Serves.later (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨_, _, _, ⟨none, _⟩ | ⟨i, v, d, arr, next, rfl, _, _, _, children, last, out, sent⟩⟩ :=
    call.shape
  · intro c mem; rw [none] at mem; cases mem
  · obtain ⟨due, dest, _⟩ := sent_result sent
    have start : v.start.val = v.parent.key.time_ns.val := rfl
    intro c mem
    rw [children] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change _ ≤ d.val; omega
    · obtain rfl := List.mem_singleton.mp mem
      change _ ≤ arr.val; omega

/-- **A service sets no timer.** -/
theorem Serves.untimed (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, c.kind ≠ .pacingTimer := by
  obtain ⟨_, _, _, ⟨none, _⟩ | ⟨i, v, d, arr, next, rfl, _, _, _, children, _⟩⟩ := call.shape
  · intro c mem; rw [none] at mem; cases mem
  · intro c mem
    rw [children] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [Service.done, Recorded.wire, wire, kind]
    · obtain rfl := List.mem_singleton.mp mem
      simp [Service.arrival, Recorded.wire, wire, kind]

/-- **Where the packet goes.** `course` lists the LPs of each packet's route. -/
theorem Serves.travels (course : Course)
    (forward : ∀ {i : Nat} {v : Service} {d arr next : U64}, v.parent = a →
      (s.localState n).serviceQueue[i]? = some v.payload.val →
      r.children = (servicePair v d arr next).map Recorded.wire →
      Next course v.payload.val n.id v.target.val)
    (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨_, idle, unique, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, next, parent, at', queue, wire', children, _⟩⟩ := call.shape
  · refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_, fun c mem => ?_, fun c mem => ?_⟩
    · rw [wire'] at mem; cases mem
    · rw [none] at mem; cases mem
    · rw [none] at mem; cases mem
  · have here := List.mem_of_getElem? at'
    have gone : v.payload.val ∉ (s.localState n).serviceQueue.eraseIdx i := fun mem =>
      (List.nodup_cons.mp ((erased at').nodup_iff.mp unique)).1 mem
    have arrival : ∀ c ∈ r.children, Arrives c → c = (v.arrival arr next).wire := by
      intro c mem came
      rw [children] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rcases came with kind | kind <;> cases kind
      · exact List.mem_singleton.mp mem
    refine ⟨fun p mem => .inl ?_, fun p mem => ?_, fun c mem came => ?_, fun c mem e mem' came came' _ => ?_⟩
    · rw [queue] at mem; exact List.mem_of_mem_eraseIdx mem
    · rw [wire', List.mem_singleton] at mem
      subst mem; exact List.mem_append_left _ here
    · obtain rfl := arrival c mem came
      exact ⟨by rw [queue]; exact gone, .inl ⟨here, forward parent at' children⟩⟩
    · rw [arrival c mem came, arrival e mem' came']

/-- **The arm keeps `Sound`.** -/
theorem Serves.keeps {course : Course} (on : OnCourse image course s)
    (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes) (owner : n.id = a.target.val)
    (travels : Travels image course s n (wire a mark) r)
    (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  have sends := travels.sends on distinct member
  obtain ⟨_, idle, unique, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, next, parent, at', queue, wire', children, _⟩⟩ := call.shape
  · have copies : r.nextState.wireCopies = (s.localState n).serviceQueue := by
      rw [RoleState.wireCopies, queue, wire', List.append_nil]
    refine ⟨copies ▸ unique, ?_, ?_, ?_, ?_, sends, ?_⟩
    · intro p mem; rw [idle] at mem; cases mem
    · intro p mem; rw [copies] at mem; exact .inl (List.mem_append_left _ mem)
    all_goals intro c mem; rw [none] at mem; cases mem
  · have perm := erased at'
    have here := List.mem_of_getElem? at'
    have copies : r.nextState.wireCopies.Perm (s.localState n).serviceQueue := by
      rw [RoleState.wireCopies, queue, wire']
      exact (List.perm_append_comm.trans perm.symm)
    have kinds : ∀ c ∈ r.children, c = ({ v.done d with marked := v.marked } : Recorded).wire ∨
        c = (v.arrival arr next).wire := by
      intro c mem; rw [children] at mem
      simpa [servicePair] using mem
    refine ⟨copies.nodup_iff.mpr unique, ?_, ?_, ?_, ?_, sends, ?_⟩
    · intro p mem; rw [idle] at mem; cases mem
    · intro p mem; exact .inl (List.mem_append_left _ (copies.mem_iff.mp mem))
    · intro c mem; rcases kinds c mem with rfl | rfl <;> rfl
    · intro c mem kind
      rcases kinds c mem with rfl | rfl
      · refine ⟨?_, by rw [wire']; exact List.mem_singleton.mpr rfl, here⟩
        exact (congrArg (fun e : Raw => e.target.val) parent).trans owner.symm
      · cases kind
    · intro c mem e mem' peers _ _
      rcases kinds c mem with rfl | rfl <;> rcases kinds e mem' with rfl | rfl
      · rfl
      · rcases peers with ⟨_, kind⟩ | ⟨kind | kind, _⟩ <;> cases kind
      · rcases peers with ⟨kind, _⟩ | ⟨_, kind | kind⟩ <;> cases kind
      · rfl

/-- Every packet that the LP holds or sends after the call waited here. -/
theorem Serves.old (call : Serves image port h n a mark (s.localState n) seq rows req r) (p : Nat)
    (used : p ∈ r.nextState.wireCopies ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) :
    p ∈ (s.localState n).serviceQueue := by
  obtain ⟨_, _, _, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, nxt, _, at', queue, wire', children, _⟩⟩ := call.shape
  · rcases used with held | ⟨c, mem, _⟩
    · rwa [RoleState.wireCopies, queue, wire', List.append_nil] at held
    · rw [none] at mem; cases mem
  · have here := List.mem_of_getElem? at'
    rcases used with held | ⟨c, mem, _, rfl⟩
    · rw [RoleState.wireCopies, queue, wire'] at held
      rcases List.mem_append.mp held with rest | same
      · exact List.mem_of_mem_eraseIdx rest
      · rw [List.mem_singleton.mp same]; exact here
    · rw [children] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact here
      · obtain rfl := List.mem_singleton.mp mem; exact here

/-- **The arm issues no packet id.** -/
theorem Serves.issues {next : Counter (family R)} (issued : Issued image next s)
    (member : n ∈ image.nodes) (grows : next (s.localState n) ≤ next r.nextState)
    (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    Issues image next s n r :=
  ⟨grows, fun p used => .inl (issued.held n member p (List.mem_append_left _ (call.old p used)))⟩

end DispatchProof.Model
