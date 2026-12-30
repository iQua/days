import Proof.Dispatch.Model
import Proof.Dispatch.Fresh
import Proof.Dispatch.Clock
import Proof.Dispatch.Ledger

/-! # The body of the two `tx_ready` arms

`host_tx_ready` and `switch_tx_ready` spend the ready token. When the port has
a packet it may serve, that packet leaves the queue for the wire, and the call
sends its completion and its arrival at the next LP. `Serves` states this for
a packet at any position of the queue, so a discipline or a PFC pause may pass
over the head. One control frame may go ahead of the service: a PFC resume
frame or a credit return (`Port.ahead`, `SentFirst`). -/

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
  /-- The control frame that the start sends first, with the cursor as its
      sequence number. A port without PFC and credits sends none. -/
  ahead : (k : NodeKind) → R k → List Seen → Nat → Raw → U64 → Option Recorded := fun _ _ _ _ _ _ => none
  /-- The selected frame may acquire CE at a switch after the byte debit. -/
  departure : (k : NodeKind) → R k → List Seen → Nat → Raw → Bool := fun _ _ _ _ _ => false
  /-- The port marks at departure, and records the packet as it leaves. -/
  notes : (k : NodeKind) → R k → List Seen → Nat → Bool := fun _ _ _ _ => false
  /-- The packet in service, from the packet that waited. A Swift host writes the time
      into its header. -/
  sends : (k : NodeKind) → List Seen → Raw → List Seen := fun _ seen _ => seen

variable {X : Type} {R : NodeKind → Type}

/-- The record of the packet `p` with the CE bit `bit`. -/
def recordOf (image : SimulationImage (family R)) (p : Nat) (bit : Bool) : PacketDescriptor :=
  { (image.packetIdentity p).toDescriptor bit with id := p }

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

/-- The service decision adds the bit once, before both emitted copies read it. -/
def atService (marks : List Nat) (id : Nat) (bit : Bool) : List Nat :=
  if bit = true ∧ id ∉ marks then id :: marks else marks

@[simp] theorem atService_old (marks : List Nat) (id : Nat) :
    atService marks id (marks.contains id) = marks := by
  simp [atService]

/-- The packet `s.payload` leaves position `i` of the queue. -/
def serveFrame (p new : Private (R n.kind)) (q marks : List Nat) (i : Nat) (s : Service)
    (d arr next : U64) (c : Option Recorded := none) (seen : List PacketDescriptor := []) : Frame (family R) :=
  let e := wire s.parent false
  let id := s.payload.val
  ⟨n, e, ⟨p, q, [], marks⟩,
    { nextState := ⟨new, q.eraseIdx i, [id], remark (atService marks id s.marked) id⟩
      children := (c.toList ++ servicePair s d arr next).map Recorded.wire
      packetReferenceIncrements := [ownedInServiceReference image n.id id]
      packetReferenceConsumptions := [ownedEventReference image e, ownedQueueReference image n.id id]
      summaryDelta := RunSummary.zero, observedPackets := seen, arrivals := [], departures := []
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
  bytes : ∀ a next, image.wireBytes (s.arrival a next).wire = s.bytes.val
  lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service
  path : Declares image s.link s.target.val s.bytes.val

/-- The declared channel certifies the arrival at the next LP. The completion is local.
    A control frame that goes ahead has a channel of its own. -/
theorem Routed.certified {image : SimulationImage (family R)} {s : Service} (routed : Routed image s)
    {before out : Children} {d a next last : U64} (sent : Sent s before d a next last out)
    (frame : Option Recorded) (mark : Bool)
    {node : NodeDescriptor} (owner : node.id = s.parent.target.val)
    (result : TransitionResult (family R) node.kind)
    (children : result.children = (frame.toList ++ servicePair s d a next).map Recorded.wire)
    (control : ∀ r ∈ frame, r.wire.target ≠ node.id →
      ∃ k ∈ image.channels, ChannelCarries image node.id r.wire k ∧ ChannelAdvance image (wire s.parent mark) r.wire k) :
    RemoteChildrenCertified image node (wire s.parent mark) result := by
  intro child mem remote
  rw [children, List.map_append] at mem
  rcases List.mem_append.mp mem with ahead | mem
  · obtain ⟨r, here, rfl⟩ := List.mem_map.mp ahead
    exact control r (Option.mem_toList.mp here) remote
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (remote owner.symm).elim
  · obtain ⟨c, declared, event, lane, link', source, target, delay⟩ := routed.path
    refine ⟨c, declared, ⟨?_, target, event, by rw [lane]; exact routed.lane.symm⟩, ?_⟩
    · rw [source, owner, routed.source]
    · unfold ChannelAdvance
      rw [lane]
      refine ⟨link s.link, routed.declared, link', source.symm, ?_, ?_⟩
      · rw [routed.bytes]; exact delay
      · have arrival := ((arrival_iff _ _ _ _).mp sent.1).2
        change s.parent.key.time_ns.val + c.minDelayNs ≤ a.val
        exact arrival ▸ Nat.add_le_add_left delay _

/-- **A control frame that goes ahead of a service.** It is a new packet without
    a mark. It goes over a channel of its own to another LP. -/
structure SentFirst (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw) (marks : List Nat)
    (c : Recorded) : Prop where
  kind : c.wire.kind = .remoteArrival
  plain : c.wire.ecnMarked = false
  fresh : c.wire.payload ∉ marks
  uncut : image.cut c.wire.payload = none
  away : c.wire.target ≠ n.id
  peer : ∃ peer ∈ image.nodes, c.wire.target = peer.id
  lane : (image.packetIdentity c.wire.payload).kind.deliveryLane ≠ some .service
  channel : ∃ k ∈ image.channels, ChannelCarries image n.id c.wire k ∧ ChannelAdvance image (wire a false) c.wire k

/-- The service `s` is the one that the port starts for position `i`. -/
structure Leaves {k : NodeKind} (image : SimulationImage (family R)) (port : Port R)
    (a : Raw) (seq : U64) (p : Private (R k)) (q marks : List Nat) (i : Nat) (s : Service)
    (d arr next : U64) (c : Option Recorded) : Prop where
  parent : s.parent = a
  hop : s.hop = 0
  at' : q[i]? = some s.payload.val
  packet : ∃ stamp packet, p.waiting[i]? = some (some (stamp, packet)) ∧
    s.bytes = packet.size_bytes ∧ port.path k p.rest packet = some (s.link, s.target)
  marked : (marks.contains s.payload.val || port.departure k p.rest p.waiting i a) = s.marked
  gain : s.marked = true → s.payload.val ∉ marks → k = .switch ∧
    image.markAtDeparture a.target.val = true ∧ (image.copyAt a.target.val s.payload.val).kind = .data
  order : ∀ n : NodeDescriptor, n.id = a.target.val → n.kind = k →
    ServiceOrder image n (wire a false) s.payload.val
  copies : ∀ b ∈ (servicePair s d arr next).map Recorded.wire, EventCopyValid image b
  sent : ∃ before last out, Batch a seq noChildren c.toList s.seq before ∧ Sent s before d arr next last out
  routed : Routed image s
  handed : port.hands k p.rest p.waiting i s := by trivial
  noted : port.notes k p.rest p.waiting i = true → ObservationAt image (wire a false) (recordOf image s.payload.val s.marked) := by
    exact nofun

/-- What the start of the service `s` records: the packet with its CE bit, at a port that marks at departure. -/
def recordedAt {k : NodeKind} (image : SimulationImage (family R)) (port : Port R) (p : Private (R k)) (i : Nat) (s : Service) :
    List PacketDescriptor :=
  if port.notes k p.rest p.waiting i then [recordOf image s.payload.val s.marked] else []

/-- **The body of `host_tx_ready` and `switch_tx_ready`.** -/
def Serves (image : SimulationImage (family R)) (port : Port R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ (p : Private (R n.kind)) (q marks : List Nat),
      n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .TxReady ∧ handler h = (n.kind, .txReady) ∧
      a.key.phase.val = 2 ∧ mark = false ∧ input = ⟨p, q, [], marks⟩ ∧ q.Nodup ∧
      (LocalMarksValid image input ∧ EventCopyValid image (wire a false)) ∧ req = none ∧
      match port.pick n.kind p.rest a q p.waiting with
      | none => rows = [] ∧ r = (idleFrame image n p q marks a).result
      | some i => ∃ s d arr next, let c := port.ahead n.kind p.rest p.waiting i a seq
          Leaves image port a seq p q marks i s d arr next c ∧ (∀ x ∈ c, SentFirst image n a marks x) ∧
          rows = c.toList ++ servicePair s d arr next ∧
          r = (serveFrame image n p { started p (port.start n.kind p.rest p.waiting i a) i s.seq.val with
            serving := port.sends n.kind p.waiting[i]?.toList a } q marks i s d arr next c (recordedAt image port p i s)).result

section Effects

variable {image : SimulationImage (family R)} {n : NodeDescriptor}

/-- The control frame ahead of a service is neither its completion nor its arrival. -/
theorem ahead_filter {a : Raw} {marks : List Nat} {c : Option Recorded} {rest : List Recorded} {keep : Event → Bool}
    (control : ∀ x ∈ c, SentFirst image n a marks x)
    (passes : ∀ {x : Recorded}, SentFirst image n a marks x → keep x.wire = false) :
    ((c.toList ++ rest).map Recorded.wire).filter keep = (rest.map Recorded.wire).filter keep := by
  cases c with
  | none => rfl
  | some x => simp [passes (control x rfl)]

theorem mem_remark {marks : List Nat} {id m : Nat} : m ∈ remark marks id ↔ m ∈ marks := by
  by_cases e : m = id
  · subst m; simp [remark]
  · simp [remark, e]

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

theorem served {p new : Private (R n.kind)} {q marks : List Nat} {i : Nat} {s : Service} {c : Option Recorded}
    {d arr next last seq : U64} {init before out : Children} (sent : Sent s before d arr next last out)
    (_prior : Batch s.parent seq init c.toList s.seq before) (control : ∀ x ∈ c, SentFirst image n s.parent marks x)
    (ready : s.parent.kind = .TxReady) (owner : n.id = s.parent.target.val) (unique : q.Nodup)
    (at' : q[i]? = some s.payload.val)
    (valid : LocalMarksValid image (⟨p, q, [], marks⟩ : RoleState (family R) n.kind))
    (snapshot : marks.contains s.payload.val = true → s.marked = true)
    (gain : s.marked = true → s.payload.val ∉ marks → n.kind = .switch ∧
      image.markAtDeparture n.id = true ∧ (image.copyAt n.id s.payload.val).kind = .data)
    (routed : Routed image s)
    (token : EventCopyValid image (wire s.parent false))
    (order : ServiceOrder image n (wire s.parent false) s.payload.val)
    (copies : ∀ b ∈ (servicePair s d arr next).map Recorded.wire, EventCopyValid image b)
    {seen : List PacketDescriptor} (noted : ∀ d ∈ seen, d.id = s.payload.val ∧ d.ecnMarked = s.marked)
    (machine : MachineState (family R)) :
    Effects image machine (serveFrame image n p new q marks i s d arr next c seen) := by
  let f := serveFrame image n p new q marks i s d arr next c seen
  change Effects image machine f
  have parent : f.parent.kind = .txReady := congrArg kind ready
  have perm := erased at'
  have moved := exchange (perm.map (ownedQueueReference image n.id))
    (distinct (image := image) (n := n) s.payload.val s.payload.val)
  have off : s.payload.val ∉ q.eraseIdx i := (List.nodup_cons.mp (perm.nodup_iff.mp unique)).1
  have paired : ServiceDecisionChildrenMatch image f.result := by
    have bare := (service_decision s d arr next image routed.lane
      { f.result with children := (servicePair s d arr next).map Recorded.wire } rfl).mpr rfl
    unfold ServiceDecisionChildrenMatch
    change (((c.toList ++ servicePair s d arr next).map Recorded.wire).filter _).map _ = _ ∧
      (((c.toList ++ servicePair s d arr next).map Recorded.wire).filter _).map _ = _
    rw [ahead_filter control (fun h => by simp [h.kind]),
      ahead_filter control (fun h => by simp [h.lane])]
    exact bare
  have starts : StartsService image n f.parent f.input f.result s.payload.val :=
    ⟨owner.symm, parent, rfl, List.mem_of_getElem? at', by simp [f, serveFrame], off,
      List.mem_singleton.mpr rfl, paired⟩
  let bits := atService marks s.payload.val s.marked
  let selected : RoleState (family R) n.kind := ⟨p, q, [], bits⟩
  have old : ∀ m ∈ marks, m ∈ bits := by
    intro m mem; unfold bits atService; split <;> simp [mem]
  have bit : bits.contains s.payload.val = s.marked := by
    by_cases mem : s.payload.val ∈ marks
    · rw [snapshot (List.contains_iff_mem.mpr mem)]
      exact List.contains_iff_mem.mpr (old _ mem)
    · simp [bits, atService, mem]; cases s.marked <;> simp [mem]
  have stamped : serviceSnapshot image f.node f.parent f.input f.result = selected := by
    by_cases fresh : s.marked = true ∧ s.payload.val ∉ marks
    · have markable : MarkableDeparture image f.node f.parent f.input f.result s.payload.val :=
        ⟨(gain fresh.1 fresh.2).1, (gain fresh.1 fresh.2).2.1, (gain fresh.1 fresh.2).2.2, starts⟩
      have kept : s.payload.val ∈ f.result.nextState.marked :=
        mem_remark.mpr (List.contains_iff_mem.mp (bit.trans fresh.1))
      unfold serviceSnapshot
      rw [ite_eq_left markable.2.1]
      change (if MarkableDeparture image f.node f.parent f.input f.result s.payload.val ∧
        s.payload.val ∉ marks ∧ s.payload.val ∈ f.result.nextState.marked then _ else _) = _
      rw [ite_eq_left ⟨markable, fresh.2, kept⟩]
      simp [selected, bits, atService, fresh, f, serveFrame]
    · have eq : bits = marks := ite_eq_right fresh
      have same : selected = f.input := by rw [show selected = ⟨p,q,[],bits⟩ from rfl, eq]; rfl
      rw [same]
      apply snapshot_unchanged
      intro m mem; change m ∈ marks; rw [← eq]; exact mem_remark.mp mem
  have selectedValid : LocalMarksValid image selected := by
    by_cases fresh : s.marked = true ∧ s.payload.val ∉ marks
    · have data := (gain fresh.1 fresh.2).2.2
      have full : (image.packetIdentity s.payload.val).kind = .data := by
        unfold SimulationImage.copyAt at data
        split at data
        · exact data
        · split at data <;> first | exact data | cases data
      change LocalMarksValid image (⟨p,q,[],bits⟩ : RoleState (family R) n.kind)
      rw [show bits = s.payload.val :: marks from ite_eq_left fresh]
      refine ⟨List.nodup_cons.mpr ⟨fresh.2, valid.1⟩, fun m mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | was
      · exact ⟨List.mem_append_left _ (List.mem_of_getElem? at'), by rw [full]; rfl⟩
      · exact valid.2 _ was
    · have eq : bits = marks := ite_eq_right fresh
      simpa only [selected, eq] using valid
  have updated : LocalMarksValid image f.result.nextState := by
    refine ⟨nodup_remark selectedValid.1, fun m hm => ?_⟩
    replace hm : m ∈ bits := mem_remark.mp hm
    refine ⟨?_, (selectedValid.2 m hm).2⟩
    have mem : m ∈ q := by simpa [selected, RoleState.wireCopies] using (selectedValid.2 m hm).1
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | rest
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ rest
  refine ⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩
  · rw [eventPacketReferences, parent]
    simpa [f, serveFrame, stateReferenceConsumptions, ownedRoleStateReferences] using
      moved.1.cons (ownedEventReference image f.parent)
  · simpa [ReferenceIncrementsValid, f, serveFrame, stateReferenceIncrements,
      ownedRoleStateReferences] using moved.2
  · simp only [f, serveFrame, ownedRoleStateReferences, List.map_singleton]
    refine List.nodup_append.mpr ⟨queued (unique.sublist (List.eraseIdx_sublist ..)), by simp, ?_⟩
    intro r hr t ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact distinct m s.payload.val
  · refine ⟨?_, no_arrival (by simp [parent]) rfl, by simp [parent], ?_, fun _ => token, ?_⟩
    · rw [stamped]
      refine ⟨by intro h; contradiction, by simp [parent], selectedValid, updated, ?_, ?_,
        fun e mem => ?_, fun d mem => ?_⟩
      · intro m _ h
        refine mem_remark.mpr ?_
        simpa [f, serveFrame, selected, incomingMark, wire] using h
      · intro m hm
        have hm : m ∈ bits := mem_remark.mp hm
        exact .inl (by simp [f, serveFrame, selected, incomingMark, wire, hm])
      · change e ∈ (c.toList ++ servicePair s d arr next).map Recorded.wire at mem
        rw [List.map_append] at mem
        rcases List.mem_append.mp mem with ahead | pair
        · obtain ⟨x, here, rfl⟩ := List.mem_map.mp ahead
          have one := control x (Option.mem_toList.mp here)
          have diff : x.wire.payload ≠ s.payload.val := fun h => one.lane (h.symm ▸ routed.lane)
          have fresh : x.wire.payload ∉ bits := by
            unfold bits atService; split <;> simp [diff, one.fresh]
          rw [one.plain]
          simp [emittedMark, selected, fresh]
        · exact service_marks selected s d arr next bit e pair
      · obtain ⟨same, mark⟩ := noted d mem
        have after : (remark bits s.payload.val).contains s.payload.val = s.marked := by
          rw [← bit, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact mem_remark
        change d.ecnMarked = (incomingMark f.parent selected d.id || (remark bits s.payload.val).contains d.id)
        rw [same, after, mark]
        simp only [incomingMark, f, serveFrame, wire, selected, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, bit, Bool.or_self]
    · refine ⟨by simp [parent], fun p hp fresh => ?_, fun p hp _ => ?_⟩
      · exact absurd (perm.mem_iff.mpr (List.mem_cons_of_mem _ hp)) fresh
      · obtain rfl := List.mem_singleton.mp hp
        exact order.committed (fun _ _ => starts)
    · intro e mem _
      change e ∈ (c.toList ++ servicePair s d arr next).map Recorded.wire at mem
      rw [List.map_append] at mem
      rcases List.mem_append.mp mem with ahead | pair
      · obtain ⟨x, here, rfl⟩ := List.mem_map.mp ahead
        have one := control x (Option.mem_toList.mp here)
        simp [ChildCopyValid, EventCopyValid, SentCopyValid, one.uncut, one.kind]
      · exact service_copies order owner (fun _ _ => starts) copies e pair
  · exact routed.certified sent c false owner f.result rfl fun x mem _ => (control x mem).channel

theorem idled {p : Private (R n.kind)} {q marks : List Nat} {a : Raw}
    (ready : a.kind = .TxReady) (unique : q.Nodup)
    (valid : LocalMarksValid image (⟨p, q, [], marks⟩ : RoleState (family R) n.kind))
    (token : EventCopyValid image (wire a false))
    (machine : MachineState (family R)) : Effects image machine (idleFrame image n p q marks a) := by
  let f := idleFrame image n p q marks a
  change Effects image machine f
  have parent : f.parent.kind = .txReady := congrArg kind ready
  refine ⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩
  · rw [eventPacketReferences, parent, List.perm_iff_count]
    intro r
    simp [f, idleFrame, stateReferenceConsumptions, ownedRoleStateReferences, List.count_cons,
      count_listBagDifference]
  · simp only [f, idleFrame, ReferenceIncrementsValid, stateReferenceIncrements,
      ownedRoleStateReferences, List.perm_iff_count]
    intro r
    simp [count_listBagDifference]
  · simpa [f, idleFrame, ownedRoleStateReferences] using queued unique
  · refine ⟨?_, no_arrival (by simp [parent]) rfl, by simp [parent], ?_, fun _ => token,
      by simp [f, idleFrame]⟩
    case refine_2 => exact ⟨by simp [parent], fun _ old fresh => absurd old fresh, by simp [f, idleFrame]⟩
    rw [snapshot_unchanged (before := f.input) (r := f.result) (fun _ h => h)]
    refine ⟨by intro h; contradiction, by simp [parent], valid, valid, ?_, ?_,
      by simp [f, idleFrame], by simp [f, idleFrame]⟩
    · intro m _ h; simpa [f, idleFrame, incomingMark, wire] using h
    · intro m hm
      have hm : m ∈ marks := hm
      exact .inl (by simp [f, idleFrame, incomingMark, wire, hm])
  · simp [RemoteChildrenCertified, f, idleFrame]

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
  · obtain ⟨s, d, arr, next, one, _, rfl, rfl⟩ := call
    obtain ⟨_, _, _, prior, _⟩ := one.sent
    have count := (batch_result prior).2.1
    change s.seq.val + 2 = _
    simp only [List.length_append, servicePair, List.length_cons, List.length_nil]
    omega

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
    obtain ⟨s, d, arr, next, one, _, _, rfl⟩ := call
    obtain ⟨s', d', arr', next', two, _, _, rfl⟩ := call'
    obtain ⟨before, last, out, prior, sent⟩ := one.sent
    obtain ⟨before', last', out', prior', sent'⟩ := two.sent
    have count := (batch_result prior).2
    have count' := (batch_result prior').2
    have first : s.seq = s'.seq := UScalar.eq_of_val_eq (count.1.trans count'.1.symm)
    obtain rfl : before = before' := alloc.vec.Vec.ext _ _ (count.2.trans count'.2.symm)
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
        first, one.hop.trans two.hop.symm, marked⟩
    obtain ⟨rfl, rfl, rfl, _⟩ := sent_unique sent sent'
    rfl

theorem recordedAt_valid {p : Private (R n.kind)} {q marks : List Nat} {i : Nat} {s : Service} {d arr next : U64} {c : Option Recorded}
    (one : Leaves image port a seq p q marks i s d arr next c) : ∀ d ∈ recordedAt image port p i s, ObservationAt image (wire a false) d ∧ d.id = s.payload.val ∧ d.ecnMarked = s.marked := by
  intro d mem
  unfold recordedAt at mem
  split at mem
  · rename_i on
    rw [List.mem_singleton.mp mem]; exact ⟨one.noted on, rfl, rfl⟩
  · cases mem

theorem Serves.effects (call : Serves image port h n a mark input seq rows req r)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, marks, _, owner, ready, _, _, rfl, rfl, unique, valid, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call; exact idled ready unique valid.1 valid.2 machine
  · obtain ⟨s, d, arr, next, one, control, _, rfl⟩ := call
    obtain ⟨before, last, out, prior, sent⟩ := one.sent
    obtain rfl := one.parent
    refine served sent prior control ready owner unique one.at' valid.1 ?_ ?_ one.routed
      valid.2 (one.order n owner rfl) one.copies (fun d mem => (recordedAt_valid one d mem).2) machine
    · intro on; rw [← one.marked, on]; rfl
    · rw [owner]; exact one.gain

/-- **The start of a service records nothing**, at a port that does not mark at departure. -/
theorem Serves.silent (quiet : ∀ p s i, port.notes n.kind p s i = false) (call : Serves image port h n a mark input seq rows req r) :
    r.notes = {} := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, _, _, _, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call; rfl
  · obtain ⟨s, d, arr, next, _, _, _, rfl⟩ := call; simp [TransitionResult.notes, serveFrame, recordedAt, quiet]

/-- A service records no departure and no arrival. -/
theorem Serves.keys (call : Serves image port h n a mark input seq rows req r) :
    ObservationRecordsUseEventKey (wire a mark) r := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, _, _, _, _, call⟩ := call
  split at call
  · obtain ⟨_, rfl⟩ := call; simp [ObservationRecordsUseEventKey, idleFrame]
  · obtain ⟨s, d, arr, next, _, _, _, rfl⟩ := call; simp [ObservationRecordsUseEventKey, serveFrame]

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
    exact ⟨noChildren, seq, noChildren, owner, resolved, keep, rfl, .nil .., rfl, trivial⟩
  · obtain ⟨s, d, arr, next, one, _, rfl, rfl⟩ := call
    obtain ⟨before, last, out, prior, sent⟩ := one.sent
    obtain rfl := one.parent
    exact ⟨noChildren, last, out, owner, resolved, keep, rfl, batch_append prior (pair_batch sent), rfl, trivial⟩

theorem Serves.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Serves image port) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, member, owner, _, _, _, _, _, _, _, _, call⟩ := returned.called
    intro child mem
    split at call
    · obtain ⟨_, rfl⟩ := call; simp [idleFrame] at mem
    · obtain ⟨s, d, arr, next, one, control, _, rfl⟩ := call
      obtain rfl := one.parent
      change child ∈ (List.map Recorded.wire (_ ++ _)) at mem
      rw [List.map_append] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, here, rfl⟩ := List.mem_map.mp mem
        have x' := control x (Option.mem_toList.mp here)
        obtain ⟨peer, declared, target⟩ := x'.peer
        exact ⟨peer, declared, target, by rw [x'.kind]; cases peer.kind <;> trivial⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨n, member, owner.symm, by cases n.kind <;> trivial⟩
      · obtain rfl := List.mem_singleton.mp mem
        obtain ⟨peer, here, target⟩ := one.routed.peer
        exact ⟨peer, here, target, by cases peer.kind <;> trivial⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, _, _, _, _, _, rfl, _, _, _, _, call⟩ := returned.called
    have keyId := fun i => (oracle i).1
    split at call
    · obtain ⟨_, rfl⟩ := call
      simp [idleFrame, ownedEventReference, keyId]
    · obtain ⟨s, d, arr, next, one, _, _, rfl⟩ := call
      have noted := fun d mem => (recordedAt_valid one d mem).1
      simp [serveFrame, ownedEventReference, ownedInServiceReference, ownedQueueReference, keyId]
      exact noted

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
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := call; rfl
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Serves.effects ret.called s

/-! ## What the arm owes the machine -/

variable {s : MachineState (family R)}

/-- A later key has no earlier time. -/
theorem key_time {j k : EventKey} (lt : j < k) : j.timeNs ≤ k.timeNs := by
  change j.lexLT k at lt
  unfold EventKey.lexLT at lt
  omega

/-- The control frame of a start from this state. -/
def framed (port : Port R) (s : MachineState (family R)) (n : NodeDescriptor) (a : Raw) (seq : U64) :
    Option Recorded :=
  let p := (s.localState n).privateState
  (port.pick n.kind p.rest a (s.localState n).serviceQueue p.waiting).bind fun i =>
    port.ahead n.kind p.rest p.waiting i a seq

/-- The wire changes in one of two ways. -/
theorem Serves.shape (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    a.kind = .TxReady ∧ (s.localState n).committedService = [] ∧
      (s.localState n).serviceQueue.Nodup ∧
      ((r.children = [] ∧ r.nextState.serviceQueue = (s.localState n).serviceQueue ∧
          r.nextState.committedService = []) ∨
        ∃ (i : Nat) (v : Service) (d arr next : U64) (c : Option Recorded), v.parent = a ∧
          (s.localState n).serviceQueue[i]? = some v.payload.val ∧
          r.nextState.serviceQueue = (s.localState n).serviceQueue.eraseIdx i ∧
          r.nextState.committedService = [v.payload.val] ∧
          r.children = c.toList.map Recorded.wire ++ (servicePair v d arr next).map Recorded.wire ∧
          c = framed port s n a seq ∧ (∀ x ∈ c, SentFirst image n a (s.localState n).marked x) ∧
          (∃ before last out, Batch a seq noChildren c.toList v.seq before ∧
            Sent v before d arr next last out)) := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, same, unique, _, _, call⟩ := call
  refine ⟨ready, by rw [same], by rw [same]; exact unique, ?_⟩
  rw [same]
  split at call
  · obtain ⟨_, rfl⟩ := call; exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i i picks
    obtain ⟨v, d, arr, next, one, control, _, rfl⟩ := call
    exact .inr ⟨i, v, d, arr, next, _, one.parent, one.at', rfl, rfl, List.map_append,
      by simp only [framed, same, picks, Option.bind_some], control, one.sent⟩

/-- The control frame of the call is one of its children. -/
theorem Serves.frames (call : Serves image port h n a mark (s.localState n) seq rows req r) {f : Recorded}
    (is : framed port s n a seq = some f) : f.wire ∈ r.children := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, same, _, _, _, call⟩ := call
  simp only [framed, same] at is
  split at call
  · rename_i none; rw [none] at is; cases is
  · rename_i i picks
    obtain ⟨v, d, arr, next, _, _, _, rfl⟩ := call
    rw [picks] at is
    change f.wire ∈ List.map Recorded.wire _
    exact List.mem_map_of_mem (List.mem_append_left _ (Option.mem_toList.mpr is))

/-- **A service sends nothing before its token.** -/
theorem Serves.later (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨_, _, _, ⟨none, _⟩ |
    ⟨i, v, d, arr, next, f, rfl, _, _, _, children, _, _, before, last, out, prior, sent⟩⟩ := call.shape
  · intro c mem; rw [none] at mem; cases mem
  · obtain ⟨due, dest, _⟩ := sent_result sent
    have start : v.start.val = v.parent.key.time_ns.val := rfl
    intro c mem
    rw [children] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x, here, rfl⟩ := List.mem_map.mp mem
      have keys := (batch_result prior).1
      obtain rfl : f = some x := Option.mem_toList.mp here
      exact key_time keys.1.2.2.2
    · rcases List.mem_cons.mp mem with rfl | mem
      · change _ ≤ d.val; omega
      · obtain rfl := List.mem_singleton.mp mem
        change _ ≤ arr.val; omega

/-- **A service sets no timer.** -/
theorem Serves.untimed (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, c.kind ≠ .pacingTimer := by
  obtain ⟨_, _, _, ⟨none, _⟩ | ⟨i, v, d, arr, next, f, rfl, _, _, _, children, _, control, _⟩⟩ := call.shape
  · intro c mem; rw [none] at mem; cases mem
  · intro c mem
    rw [children] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x, here, rfl⟩ := List.mem_map.mp mem
      rw [(control x (Option.mem_toList.mp here)).kind]; simp
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp [Service.done, Recorded.wire, wire, kind]
      · obtain rfl := List.mem_singleton.mp mem
        simp [Service.arrival, Recorded.wire, wire, kind]

/-- A service brings no packet to its source. -/
theorem Serves.sourceless (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, c.kind ≠ .packetArrival := by
  obtain ⟨_, _, _, ⟨none, _⟩ | ⟨i, v, d, arr, next, f, rfl, _, _, _, children, _, control, _⟩⟩ := call.shape
  · intro c mem; rw [none] at mem; cases mem
  · intro c mem
    rw [children] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x, here, rfl⟩ := List.mem_map.mp mem
      rw [(control x (Option.mem_toList.mp here)).kind]; simp
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp [Service.done, Recorded.wire, wire, kind]
      · obtain rfl := List.mem_singleton.mp mem
        simp [Service.arrival, Recorded.wire, wire, kind]

/-- **Where the packets go.** `course` lists the LPs of each packet's route. The
    control frame is a new packet, and its target is on its course. -/
theorem Serves.travels (course : Course)
    (forward : ∀ {i : Nat} {v : Service} {arr next : U64}, v.parent = a →
      (s.localState n).serviceQueue[i]? = some v.payload.val →
      (v.arrival arr next).wire ∈ r.children →
      Next course v.payload.val n.id v.target.val)
    (call : Serves image port h n a mark (s.localState n) seq rows req r)
    (member : n ∈ image.nodes)
    (begins : ∀ x, framed port s n a seq = some x →
      Unused image s x.wire.payload ∧ x.wire.target ∈ course x.wire.payload := by
        intro _ h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨_, idle, unique, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, next, f, parent, at', queue, wire', children, frame, _, _⟩⟩ := call.shape
  · refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_, fun c mem => ?_, fun c mem => ?_⟩
    · rw [wire'] at mem; cases mem
    · rw [none] at mem; cases mem
    · rw [none] at mem; cases mem
  · have here := List.mem_of_getElem? at'
    have gone : v.payload.val ∉ (s.localState n).serviceQueue.eraseIdx i := fun mem =>
      (List.nodup_cons.mp ((erased at').nodup_iff.mp unique)).1 mem
    have arrival : ∀ c ∈ r.children, Arrives c → c = (v.arrival arr next).wire ∨
        ∃ x, f = some x ∧ c = x.wire := by
      intro c mem came
      rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        exact .inr ⟨x, Option.mem_toList.mp inside, rfl⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · rcases came with kind | kind <;> cases kind
        · exact .inl (List.mem_singleton.mp mem)
    have sent : (v.arrival arr next).wire ∈ r.children := by
      rw [children]; exact List.mem_append_right _ (by simp [servicePair])
    have novel : ∀ x, f = some x → x.wire.payload ∉ (s.localState n).serviceQueue := fun x is inside =>
      (begins x (frame ▸ is)).1.1 n member (List.mem_append_left _ inside)
    refine ⟨fun p mem => .inl ?_, fun p mem => ?_, fun c mem came => ?_, fun c mem e mem' came came' same => ?_⟩
    · rw [queue] at mem; exact List.mem_of_mem_eraseIdx mem
    · rw [wire', List.mem_singleton] at mem
      subst mem; exact .inl (List.mem_append_left _ here)
    · rcases arrival c mem came with rfl | ⟨x, is, rfl⟩
      · exact ⟨by rw [queue]; exact gone, .inl ⟨here, forward parent at' sent⟩⟩
      · have away := novel x is
        obtain ⟨unused, onward⟩ := begins x (frame ▸ is)
        refine ⟨by rw [queue]; exact fun mem => away (List.mem_of_mem_eraseIdx mem), .inr ⟨unused, onward, fun held => absurd held ?_⟩⟩
        rw [RoleState.wireCopies, queue, wire']
        intro mem
        rcases List.mem_append.mp mem with mem | mem
        · exact away (List.mem_of_mem_eraseIdx mem)
        · rw [List.mem_singleton.mp mem] at away; exact away here
    · rcases arrival c mem came with rfl | ⟨x, is, rfl⟩ <;> rcases arrival e mem' came' with rfl | ⟨x', is', rfl⟩
      · rfl
      · exact absurd (same ▸ here) (novel x' is')
      · exact absurd (same.symm ▸ here) (novel x is)
      · rw [Option.some.inj (is.symm.trans is')]

/-- **The arm keeps `Sound`.** -/
theorem Serves.keeps {course : Course} (on : OnCourse image course s)
    (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes) (owner : n.id = a.target.val)
    (travels : Travels image course s n (wire a mark) r)
    (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  have sends := travels.sends on distinct member
  obtain ⟨_, idle, unique, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, next, f, parent, at', queue, wire', children, _, control, _, _, _, prior, _⟩⟩ := call.shape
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
    have kinds : ∀ c ∈ r.children, c = ({ v.done d with marked := v.marked } : Recorded).wire ∨ Arrives c := by
      intro c mem; rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        exact .inr (.inl (control x (Option.mem_toList.mp inside)).kind)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl rfl
        · obtain rfl := List.mem_singleton.mp mem; exact .inr (.inl rfl)
    refine ⟨copies.nodup_iff.mpr unique, ?_, ?_, ?_, ?_, sends, ?_⟩
    · intro p mem; rw [idle] at mem; cases mem
    · intro p mem; exact .inl (List.mem_append_left _ (copies.mem_iff.mp mem))
    · intro c mem; rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        obtain rfl : f = some x := Option.mem_toList.mp inside
        exact (batch_result prior).1.1.2.2.1
      · rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · obtain rfl := List.mem_singleton.mp mem; rfl
    · intro c mem kind
      rcases kinds c mem with rfl | came
      · refine ⟨?_, by rw [wire']; exact List.mem_singleton.mpr rfl, .inl here⟩
        exact (congrArg (fun e : Raw => e.target.val) parent).trans owner.symm
      · rcases came with other | other <;> rw [kind] at other <;> cases other
    · intro c mem e mem' peers _ same
      rcases kinds c mem with rfl | came <;> rcases kinds e mem' with rfl | came'
      · rfl
      · rcases peers with ⟨_, kind⟩ | ⟨kind | kind, _⟩
        · rcases came' with other | other <;> rw [kind] at other <;> cases other
        all_goals cases kind
      · rcases peers with ⟨kind, _⟩ | ⟨_, kind | kind⟩
        · rcases came with other | other <;> rw [kind] at other <;> cases other
        all_goals cases kind
      · exact travels.once c mem e mem' came came' same

/-- Every packet that the LP holds or sends after the call waited here, or is
    the control frame. -/
theorem Serves.origins (call : Serves image port h n a mark (s.localState n) seq rows req r) (p : Nat)
    (used : p ∈ r.nextState.wireCopies ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) :
    p ∈ (s.localState n).serviceQueue ∨
      ∃ x, framed port s n a seq = some x ∧ x.wire ∈ r.children ∧ x.wire.payload = p := by
  obtain ⟨_, _, _, ⟨none, queue, wire'⟩ |
    ⟨i, v, d, arr, nxt, f, _, at', queue, wire', children, frame, _⟩⟩ := call.shape
  · rcases used with held | ⟨c, mem, _⟩
    · rw [RoleState.wireCopies, queue, wire', List.append_nil] at held; exact .inl held
    · rw [none] at mem; cases mem
  · have here := List.mem_of_getElem? at'
    rcases used with held | ⟨c, mem, _, rfl⟩
    · rw [RoleState.wireCopies, queue, wire'] at held
      rcases List.mem_append.mp held with rest | same
      · exact .inl (List.mem_of_mem_eraseIdx rest)
      · rw [List.mem_singleton.mp same]; exact .inl here
    · have mem0 := mem
      rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        exact .inr ⟨x, frame ▸ Option.mem_toList.mp inside, mem0, rfl⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl here
        · obtain rfl := List.mem_singleton.mp mem; exact .inl here

/-- Without a control frame every such packet waited here. -/
theorem Serves.old (call : Serves image port h n a mark (s.localState n) seq rows req r) (p : Nat)
    (used : p ∈ r.nextState.wireCopies ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p)
    (none : framed port s n a seq = none := by
      simp only [framed]; exact Option.bind_eq_none_iff.mpr fun _ _ => rfl) :
    p ∈ (s.localState n).serviceQueue := by
  rcases call.origins p used with here | ⟨x, some', _⟩
  · exact here
  · rw [none] at some'; cases some'

/-- **What the arm sends over a link**: a packet that waited, or a frame outside the service lane. -/
theorem Serves.flies (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    ∀ c ∈ r.children, c.kind = .remoteArrival → c.payload ∈ (s.localState n).serviceQueue ∨
      (image.packetIdentity c.payload).kind.deliveryLane ≠ some .service := by
  intro c mem is
  rcases call.origins c.payload (.inr ⟨c, mem, .inl is, rfl⟩) with here | ⟨x, framed', sent, eq⟩
  · exact .inl here
  · obtain ⟨_, _, _, ⟨none, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, frame, control, _⟩⟩ := call.shape
    · rw [none] at sent; cases sent
    · exact .inr (eq ▸ (control x (Option.mem_def.mpr (frame.trans framed'))).lane)

/-- **The control frame is the only packet that the arm creates.** Its id comes
    from the LP's counter. -/
theorem Serves.issues {next : Counter (family R)} (issued : Issued image next s)
    (member : n ∈ image.nodes) (grows : next (s.localState n) ≤ next r.nextState)
    (call : Serves image port h n a mark (s.localState n) seq rows req r)
    (own : ∀ x, framed port s n a seq = some x → x.wire ∈ r.children →
      x.wire.payload % image.nodes.length = n.id ∧
        x.wire.payload / image.nodes.length < next r.nextState := by
          intro _ h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h) :
    Issues image next s n r :=
  ⟨grows, fun p used => by
    rcases call.origins p used with here | ⟨x, is, inside, rfl⟩
    · exact .inl (issued.held n member p (List.mem_append_left _ here))
    · exact .inr (own x is inside)⟩

end DispatchProof.Model
