import Proof.Dispatch.Queues
import Proof.Dispatch.CutCall

/-! # A host builds a packet and sends it in one call

A RoCE sender builds a packet only when the network card of its host takes it
(`Proof.Card.Spec`). The packet is new, it never waits in the queue, and its
transmission starts in the same call. `Builds` states this for any protocol: a
`Draft` says what the sender does. The call sets the sender's timers, then it
sends the completion here and the arrival at the next LP. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open ServiceProof TimeProof

variable {R : NodeKind → Type}

/-- **What a sender does when the card takes it.** -/
structure Draft (T : Type) where
  rest : T
  /-- The new packet, as it leaves the host. -/
  packet : image.PacketDescriptor
  /-- The timers that the sender sets, in order. -/
  ops : List scalar.ChildEmission
  /-- The outstanding timer that this frame replaces, if any. -/
  retired : Option ArmedTimer := none
  /-- The link out of the host, and the next LP of the packet. -/
  link : Hop
  target : U64

/-- `drafts k input a d`: at the token `a`, a sender of an LP in the state `input` does `d`. -/
abbrev Drafts (R : NodeKind → Type) := ∀ k, RoleState (family R) k → Raw → Draft (R k) → Prop

/-- The transmission of the new packet. It has no mark. -/
def Draft.service {T : Type} (d : Draft T) (a : Raw) (seq : U64) : Service :=
  ⟨a, d.link, d.packet.id, d.target, d.packet.size_bytes, seq, 0, false⟩

/-- The result of the call. The queue and its marks stay. The packet is injected here. -/
def built (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (seq : Nat) (p : Private (R n.kind))
    (q marks : List Nat) (d : Draft (R n.kind)) (pair : List Recorded) : TransitionResult (family R) n.kind :=
  let e := wire a false
  let id := d.packet.id.val
  { nextState := ⟨{ p with rest := d.rest, wake := false, cursor := seq + d.ops.length + 2
                           serving := [some (some a.key.time_ns.val, d.packet)] }, q, [id], marks⟩
    children := emits a seq d.ops ++ pair.map Recorded.wire
    supersededTimer := d.retired
    packetReferenceIncrements := [ownedInServiceReference image n.id id]
    packetReferenceConsumptions := [ownedEventReference image e]
    summaryDelta := injected [recordOf image id false]
    observedPackets := [recordOf image id false]
    arrivals := []
    departures := []
    decisions := [⟨n.id, e.key, id, true⟩] }

/-- A host can create and serve a frame in the same event. Its transmission
and both link events precede any cut, except for the sibling completion. -/
structure BuildOrder (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw)
    (p : Nat) (children : List Event) : Prop where
  parent : EventCopyValid image (wire a false)
  first : BeforeCut image (wire a false) children p
  host : image.headerAt n.id p = false
  timer : ∀ i, (image.packetIdentity i).kind = .rocePacingTimer → image.cut i = none

theorem BuildOrder.of_call {image : SimulationImage (family R)} {course : Course}
    {source : Nat → Option CutSource} {s : MachineState (family R)} {n : NodeDescriptor}
    {a : Raw} {out : List Event} {x y known : Nat → Prop} {p : Nat}
    (call : CutCall image course source s n (wire a false) out x y known)
    (ids : UniqueNodeIds image) (mem : n ∈ image.nodes) (host : n.kind = .host) (ready : a.kind = .TxReady)
    (new : known p) (old : ¬x p) (now : ¬y p) :
    BuildOrder image n a p out := by
  have first := call.before p new old now
  refine ⟨call.valid (by simp [wire, ready, kind]), first, first.host call.map ids mem host, fun i pace => ?_⟩
  by_contra cut
  rw [call.map.data cut] at pace; cases pace

/-- **The body of a call that builds a packet and sends it.** `from'` and `to'` are the LP's counter of
    packet ids before and after the call. -/
structure Built (image : SimulationImage (family R)) (drafts : Drafts R) (h : model.TransitionHandler)
    (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState (family R) n.kind) (seq : U64)
    (rows : List Recorded) (req : Option scalar.SupersededTimer) (r : TransitionResult (family R) n.kind)
    (p : Private (R n.kind)) (q marks : List Nat) (from' to' : Nat) (d : Draft (R n.kind))
    (timers : List Recorded) (mid due dest next : U64) : Prop where
  member : n ∈ image.nodes
  owner : n.id = a.target.val
  host : n.kind = .host
  ready : a.kind = .TxReady
  branch : handler h = (n.kind, .txReady)
  phase : a.key.phase.val = 2
  plain : mark = false
  timer : Request req (wire a mark) r.supersededTimer ∧ TimerAction image n (wire a mark) input r
  read : input = ⟨p, q, [], marks⟩
  once : q.Nodup
  valid : LocalMarksValid image input
  does : drafts n.kind input a d
  /-- The tables of the image have the flow of the packet. -/
  flow : (image.packetIdentity d.packet.id.val).flow = d.packet.flow.val
  /-- The id is new, and the LP's counter makes it. -/
  new : d.packet.id.val ∉ q
  counted : d.packet.id.val % image.nodes.length = n.id ∧ from' ≤ d.packet.id.val / image.nodes.length ∧
    d.packet.id.val / image.nodes.length < to'
  grows : from' ≤ to'
  /-- A timer stays here. A pacing timer carries the token of a sender. -/
  local' : ∀ t ∈ timers, t.event.target = a.target ∧ t.marked = false ∧
    (t.event.kind = .PacingTimer ∧ (image.packetIdentity t.event.payload.val).kind = .rocePacingTimer ∨
      t.event.kind = .RetransmissionTimeout)
  wires : timers.map Recorded.wire = emits a seq.val d.ops
  sent : ∃ before last out, Batch a seq noChildren timers mid before ∧ Sent (d.service a mid) before due dest next last out
  routed : Routed image (d.service a mid)
  rows' : rows = timers ++ servicePair (d.service a mid) due dest next
  position : BuildOrder image n a d.packet.id.val r.children
  result : r = built image a seq.val p q marks d (servicePair (d.service a mid) due dest next)

def Builds (image : SimulationImage (family R)) (drafts : Drafts R) : Body (family R) :=
  fun h n a mark input seq rows req r => ∃ p q marks from' to' d timers mid due dest next,
    Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next

variable {image : SimulationImage (family R)} {drafts : Drafts R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind} {p : Private (R n.kind)} {q marks : List Nat} {from' to' : Nat}
  {d : Draft (R n.kind)} {timers : List Recorded} {mid due dest next : U64}

/-- The timers are the first children. -/
theorem Built.count (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next) :
    timers.length = d.ops.length ∧ mid.val = seq.val + d.ops.length := by
  have same := congrArg List.length call.wires
  simp only [List.length_map, emits, List.length_mapIdx] at same
  obtain ⟨_, _, _, prior, _⟩ := call.sent
  exact ⟨same, same ▸ (batch_result prior).2.1⟩

theorem Built.children (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next) :
    r.children = timers.map Recorded.wire ++ (servicePair (d.service a mid) due dest next).map Recorded.wire := by
  rw [call.result, call.wires]; rfl

/-- **A child** is a timer of this LP, the completion here, or the arrival at the next LP. -/
theorem Built.child (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next)
    {c : Event} (mem : c ∈ r.children) :
    (∃ t ∈ timers, c = t.wire ∧ c.target = n.id ∧ c.ecnMarked = false ∧
      (c.kind = .pacingTimer ∧ (image.packetIdentity c.payload).kind = .rocePacingTimer ∨ c.kind = .retransmissionTimeout)) ∨
    c = ({ (d.service a mid).done due with marked := false } : Recorded).wire ∨ c = ((d.service a mid).arrival dest next).wire := by
  rw [call.children] at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨aim, plain, how⟩ := call.local' t inside
    refine .inl ⟨t, inside, rfl, (congrArg UScalar.val aim).trans call.owner.symm, plain, ?_⟩
    exact how.imp (fun ⟨k, token⟩ => ⟨congrArg kind k, token⟩) (congrArg kind)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr (.inl rfl)
    · exact .inr (.inr (List.mem_singleton.mp mem))

/-- Only the last child brings a packet somewhere. -/
theorem Built.arrives (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next)
    {c : Event} (mem : c ∈ r.children) (came : Arrives c) : c = ((d.service a mid).arrival dest next).wire := by
  rcases call.child mem with ⟨_, _, _, _, _, ⟨k, _⟩ | k⟩ | rfl | is
  · rcases came with k' | k' <;> rw [k] at k' <;> cases k'
  · rcases came with k' | k' <;> rw [k] at k' <;> cases k'
  · rcases came with k' | k' <;> cases k'
  · exact is

/-- The marks belong to packets that wait. So the new packet has none. -/
theorem Built.clean (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next) :
    d.packet.id.val ∉ marks := fun mem => by
  have valid := call.valid
  rw [call.read] at valid
  exact call.new (by simpa [RoleState.wireCopies] using (valid.2 _ mem).1)

theorem Builds.advances :
    ∀ {h n a mark input seq rows req r}, Builds image drafts h n a mark input seq rows req r →
      origin r.nextState = seq.val + rows.length := by
  rintro h n a mark input seq rows req r ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩
  rw [call.result, call.rows']
  simp only [built, origin, List.length_append, call.count.1, servicePair, List.length_cons, List.length_nil]
  omega

/-- The timer events stay at the host. Only the service can cross a channel. -/
theorem Builds.channels (call : Builds image drafts h n a mark input seq rows req r) :
    RemoteChildrenCertified image n (wire a mark) r := by
  obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, C⟩ := call
  obtain ⟨before, _, _, _, sent⟩ := C.sent
  intro c mem remote
  rcases C.child mem with ⟨_, _, _, aim, _⟩ | is
  · exact absurd aim remote
  · refine C.routed.certified sent none mark C.owner
      { r with children := (servicePair (d.service a mid) due dest next).map Recorded.wire } rfl (by simp) c ?_ remote
    rcases is with rfl | rfl <;> simp [servicePair, Draft.service]

theorem Builds.effects (call : Builds image drafts h n a mark input seq rows req r)
    (machine : MachineState (family R))
    (update : TimerUpdateValid image n (wire a mark) input r machine.pending) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  have channels := call.channels
  obtain ⟨p, q, marks, from', to', d, timers, mid, due, dest, next, call⟩ := call
  have clean := call.clean
  have children := call.children
  have child := @call.child
  obtain ⟨before, last, out, prior, sent⟩ := call.sent
  obtain ⟨_, owner, host, ready, _, _, rfl, _, rfl, once, valid, _, _, new, _, _, local', _, _, routed, _, position, rfl⟩ := call
  have parent : (wire a false).kind = .txReady := congrArg kind ready
  let after := (built image a seq.val p q marks d (servicePair (d.service a mid) due dest next)).nextState
  have owned : ownedRoleStateReferences image n after =
      q.map (ownedQueueReference image n.id) ++ [ownedInServiceReference image n.id d.packet.id.val] := rfl
  have was : ownedRoleStateReferences image n (⟨p, q, [], marks⟩ : RoleState (family R) n.kind) =
      q.map (ownedQueueReference image n.id) := by simp [ownedRoleStateReferences]
  have copies : after.wireCopies = q ++ [d.packet.id.val] := rfl
  refine ⟨?_, ?_, ?_, update, ?_, channels⟩
  · refine .of_eq ?_
    have none : stateReferenceConsumptions image n ⟨p, q, [], marks⟩ after = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      have count := List.count_pos_iff.mpr mem
      rw [stateReferenceConsumptions, owned, was, count_listBagDifference, List.count_append] at count
      omega
    change _ = eventPacketReferences image (wire a false) ++ stateReferenceConsumptions image n ⟨p, q, [], marks⟩ after
    rw [none, eventPacketReferences, parent]
    rfl
  · change List.Perm _ (stateReferenceIncrements image n ⟨p, q, [], marks⟩ after)
    rw [List.perm_iff_count]
    intro x
    rw [stateReferenceIncrements, owned, was, count_listBagDifference, List.count_append]
    simp only [built]
    omega
  · change (ownedRoleStateReferences image n after).Nodup
    rw [owned]
    refine List.nodup_append.mpr ⟨once.map fun x y eq => ?_, by simp, ?_⟩
    · cases congrArg OwnedPacketReference.owner eq; rfl
    · intro x left y right eq
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp left
      obtain rfl := List.mem_singleton.mp right
      cases congrArg OwnedPacketReference.owner eq
  · have held : ∀ m ∈ marks, m ∈ q := fun m mem => by simpa [RoleState.wireCopies] using (valid.2 m mem).1
    refine ⟨?_, no_arrival (by simp [parent]) rfl, by simp [parent], ?_, fun _ => position.parent, ?_⟩
    · rw [snapshot_unchanged (before := (⟨p, q, [], marks⟩ : RoleState (family R) n.kind))
        (r := built image a seq.val p q marks d (servicePair (d.service a mid) due dest next))
        (fun _ h => h)]
      refine ⟨by intro h; contradiction, fun done => absurd (parent.symm.trans done) (by decide), valid, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨valid.1, fun m mem => ⟨List.mem_append_left _ (held m mem), (valid.2 m mem).2⟩⟩
      · intro m _ h
        simpa [built, incomingMark, wire] using h
      · intro m mem
        have mem : m ∈ marks := mem
        exact .inl (by simp [incomingMark, wire, mem])
      · intro c mem
        rcases child mem with ⟨_, _, _, _, plain, ⟨k, _⟩ | k⟩ | rfl | rfl
        · rw [plain]; simp [emittedMark, k]
        · rw [plain]; simp [emittedMark, k]
        · simp [emittedMark, Recorded.wire, wire, kind, Service.done, Draft.service, clean]
        · simp [emittedMark, Recorded.wire, wire, kind, Service.arrival, Draft.service, clean]
      · intro packet mem
        obtain rfl := List.mem_singleton.mp (show packet ∈ [recordOf image d.packet.id.val false] from mem)
        simp [recordOf, PacketIdentity.toDescriptor, observedMark, incomingMark, wire, built, clean]
    · refine ⟨by simp [parent], fun _ h fresh => absurd h fresh, fun p hp _ => ?_⟩
      obtain rfl := List.mem_singleton.mp hp
      exact (position.first.service position.host).committed (fun _ sw => absurd (host.symm.trans sw) (by decide))
    · intro c mem real
      rw [children] at mem
      rcases List.mem_append.mp mem with timer | service
      · obtain ⟨t, inside, rfl⟩ := List.mem_map.mp timer
        rcases (local' t inside).2.2 with ⟨kindT, pace⟩ | timeout
        · have tick : t.wire.kind = .pacingTimer := congrArg kind kindT
          have uncut : image.cut t.wire.payload = none := position.timer _ pace
          simp [ChildCopyValid, EventCopyValid, uncut, tick, Event.carriesWire]
        · exact absurd (congrArg kind timeout) real
      · refine service_copies (position.first.service position.host) owner
          (fun _ sw => absurd (host.symm.trans sw) (by decide)) ?_ c service
        intro b hb
        have inside := (show b ∈ _ from children.symm ▸ List.mem_append_right _ hb)
        rcases List.mem_cons.mp hb with rfl | tail
        · exact (position.first.sent _ inside rfl (by intro bad; cases bad)).1
        · obtain rfl := List.mem_singleton.mp tail
          exact (position.first.sent _ inside rfl (by intro bad; cases bad)).1

theorem Builds.keys (call : Builds image drafts h n a mark input seq rows req r) :
    ObservationRecordsUseEventKey (wire a mark) r := by
  obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := call
  rw [call.result]
  simp [ObservationRecordsUseEventKey, built]

theorem Builds.returned (call : Builds image drafts h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Builds image drafts) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := call
  obtain ⟨before, last, out, prior, sent⟩ := call.sent
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, call.branch, call.ready]; rfl
  have children := call.children
  have rows' := call.rows'
  refine ⟨noChildren, last, out, call.owner, resolved, keep, rfl, ?_, ?_, call.timer.1⟩
  · rw [rows']; exact batch_append prior (pair_batch sent)
  · rw [children, rows', List.map_append]

/-- The result is a function of the arm's inputs, if the draft is. -/
theorem Builds.determinate
    (once : ∀ {k input a d d'}, drafts k input a d → drafts k input a d' → d = d') : Determinate (Builds image drafts) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, one⟩ ⟨p', q', marks', _, _, d', timers', mid', due', dest', next', two⟩
  obtain rfl := once one.does two.does
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj (one.read.symm.trans two.read)
  obtain rfl : mid = mid' := UScalar.eq_of_val_eq (one.count.2.trans two.count.2.symm)
  obtain ⟨before, _, _, prior, sent⟩ := one.sent
  obtain ⟨before', _, _, prior', sent'⟩ := two.sent
  obtain ⟨start, land, step, _⟩ := sent_result sent
  obtain ⟨start', land', step', _⟩ := sent_result sent'
  obtain rfl : due = due' := UScalar.eq_of_val_eq (start.trans start'.symm)
  obtain rfl : dest = dest' := UScalar.eq_of_val_eq (land.trans land'.symm)
  obtain rfl : next = next' := UScalar.eq_of_val_eq (step.trans step'.symm)
  rw [one.result, two.result]

theorem Builds.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Builds image drafts) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ c mem
    obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := returned.called
    rcases call.child mem with ⟨_, _, _, aim, _, how⟩ | rfl | rfl
    · refine ⟨n, call.member, aim, ?_⟩
      rw [call.host]
      rcases how with ⟨k, _⟩ | k <;> rw [k] <;> trivial
    · refine ⟨n, call.member, call.owner.symm, ?_⟩
      change roleSupports n.kind .txComplete
      cases n.kind <;> trivial
    · obtain ⟨peer, declared, target⟩ := call.routed.peer
      exact ⟨peer, declared, target, by cases peer.kind <;> trivial⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := returned.called
    have keyId := fun i => (oracle i).1
    rw [call.result]
    simp only [built, List.mem_singleton, forall_eq]
    refine ⟨by simp [ownedInServiceReference, keyId], by simp [ownedEventReference, keyId], ?_⟩
    have ready : (wire a mark).kind = .txReady := congrArg kind call.ready
    unfold ObservationAt
    simp only [recordOf_identity oracle, show (recordOf image d.packet.id.val false).id = d.packet.id.val from rfl]
    cases cut : image.cut d.packet.id.val with
    | none => trivial
    | some c =>
      simp only [ready, reduceCtorEq, or_self, and_false, ite_false, true_and]
      cases c with
      | imported => exact absurd cut call.position.first.original
      | arrival i key rest => rw [call.plain]; exact call.position.first.earlier i key rest cut

/-- **The protocol half of `Arm`.** -/
theorem Builds.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Builds image drafts) where
  laws := Builds.laws ids oracle
  emit := Builds.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := ret.called
    exact call.timer.2
  effects tr s _ _ _ update := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Builds.effects ret.called s update

/-- **What the scheduling results need**: the choice names the new packet, and this packet goes into service. -/
theorem Builds.starts {choice : Choice (family R)}
    (names : ∀ {n : NodeDescriptor} {input a d}, drafts n.kind input a d → choice n a input = some d.packet.id.val)
    (call : Builds image drafts h n a mark input seq rows req r) : Starts image choice n a input r := by
  obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := call
  refine ⟨fun _ => ?_, fun done => absurd (call.ready.symm.trans done) (by simp), fun other => absurd call.ready other,
    fun other => absurd call.ready other⟩
  have lane : (image.packetIdentity d.packet.id.val).kind.deliveryLane = some .service := call.routed.lane
  have quiet : ∀ {k : EventKind}, k = .txComplete ∨ k = .remoteArrival →
      (timers.map Recorded.wire).filter (fun c => c.kind = k ∧
        (image.packetIdentity c.payload).kind.deliveryLane = some .service) = [] := by
    intro k is
    refine List.filter_eq_nil_iff.mpr fun c mem => ?_
    obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, how⟩ := call.local' t inside
    have : t.wire.kind = .pacingTimer ∨ t.wire.kind = .retransmissionTimeout :=
      how.imp (fun is => show kind t.event.kind = _ by rw [is.1]; rfl) fun is => show kind t.event.kind = _ by rw [is]; rfl
    rcases is with rfl | rfl <;> rcases this with k | k <;> simp [k]
  rw [names call.does, call.children, call.read]
  simp only [carried, List.filter_append, quiet (.inl rfl), quiet (.inr rfl), List.nil_append]
  rw [call.result]
  simp [built, servicePair, Service.done, Service.arrival, Draft.service, Recorded.wire, wire, kind, lane]

theorem Builds.lawful {choice : Choice (family R)}
    (once : ∀ {k input a d d'}, drafts k input a d → drafts k input a d' → d = d')
    (names : ∀ {n : NodeDescriptor} {input a d}, drafts n.kind input a d → choice n a input = some d.packet.id.val)
    (machine : MachineState (family R)) : Lawful image choice (Builds image drafts) :=
  ⟨Builds.determinate (image := image) (drafts := drafts) fun one two => once one two, Builds.keys, Builds.channels, Builds.starts names⟩

/-! ## What the arm owes the machine -/

section Machine

variable {s : MachineState (family R)} {course : Course} {counter : Counter (family R)}

/-- The packet goes into service here, and it goes to the next LP. -/
theorem Built.goes (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next) :
    r.nextState.serviceQueue = (s.localState n).serviceQueue ∧ (s.localState n).committedService = [] ∧
      r.nextState.committedService = [d.packet.id.val] ∧
      ((d.service a mid).arrival dest next).wire ∈ r.children ∧ ((d.service a mid).done due).wire ∈ r.children := by
  refine ⟨by rw [call.result, call.read]; rfl, by rw [call.read], by rw [call.result]; rfl, ?_, ?_⟩ <;> rw [call.children] <;>
    exact List.mem_append_right _ (by simp [servicePair, Service.done, Draft.service])

/-- **No child is earlier than the token.** -/
theorem Built.later (call : Built image drafts h n a mark input seq rows req r p q marks from' to' d timers mid due dest next) :
    ∀ c ∈ r.children, a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨_, _, _, prior, sent⟩ := call.sent
  obtain ⟨start, land, _⟩ := sent_result sent
  have start : due.val = a.key.time_ns.val + _ := start
  have keys : ∀ (rows : List Recorded) (k : Nat), Keys a k rows → ∀ x ∈ rows, EventProof.key a.key < EventProof.key x.event.key := by
    intro rows
    induction rows with
    | nil => intro _ _ x mem; cases mem
    | cons y ys ih =>
      intro k keys x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keys.1.2.2.2
      · exact ih _ keys.2 x mem
  intro c mem
  rcases call.child mem with ⟨t, inside, rfl, _⟩ | rfl | rfl
  · exact key_time (keys _ _ (batch_result prior).1 t inside)
  · change _ ≤ due.val; omega
  · change _ ≤ dest.val; omega

/-- The id of the packet was never issued. So no LP holds the packet, and no arrival of it is pending. -/
theorem Built.unissued (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (issued : Issued image counter s) (start : from' = counter (s.localState n)) :
    ¬Below image counter s d.packet.id.val ∧ Unused image s d.packet.id.val := by
  have fresh : ¬Below image counter s d.packet.id.val := fun below =>
    Nat.not_lt.mpr (le_of_eq_of_le start.symm call.counted.2.1) (below n call.member call.counted.1.symm)
  exact ⟨fresh, issued.fresh fresh⟩

/-- **Where the packet goes**: to an LP after this one on its course. -/
theorem Built.travels (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (unused : Unused image s d.packet.id.val) (onward : After course d.packet.id.val n.id d.target.val) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨queue, _, serves, sent, _⟩ := call.goes
  refine ⟨fun u mem => .inl (queue ▸ mem), fun u mem => ?_, fun c mem came => ?_, fun c mem e mem' came came' _ => ?_⟩
  · rw [serves, List.mem_singleton] at mem
    exact .inr ⟨_, sent, .inl rfl, mem.symm⟩
  · obtain rfl := call.arrives mem came
    exact ⟨fun held => unused.1 n call.member (List.mem_append_left _ (queue ▸ held)), .inr ⟨unused, onward.2.1, fun _ => onward⟩⟩
  · rw [call.arrives mem came, call.arrives mem' came']

/-- **The arm keeps `Sound`.** -/
theorem Built.keeps (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup) (unused : Unused image s d.packet.id.val)
    (travels : Travels image course s n (wire a mark) r) : Keeps image s n (wire a mark) r := by
  obtain ⟨queue, idle, serves, _⟩ := call.goes
  have copies : r.nextState.wireCopies = (s.localState n).serviceQueue ++ [d.packet.id.val] := by
    rw [RoleState.wireCopies, queue, serves]
  have was : (s.localState n).serviceQueue = q := by rw [call.read]
  have done : ∀ c ∈ r.children, c.kind = .txComplete → c = ({ (d.service a mid).done due with marked := false } : Recorded).wire := by
    intro c mem is
    rcases call.child mem with ⟨_, _, _, _, _, ⟨k, _⟩ | k⟩ | eq | rfl
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    · exact eq
    · cases is
  refine ⟨?_, ?_, ?_, ?_, ?_, travels.sends on distinct call.member, ?_⟩
  · rw [copies, was]
    exact List.nodup_append.mpr ⟨call.once, by simp, fun u left v right eq => call.new (by
      rw [List.mem_singleton] at right; exact right ▸ eq ▸ left)⟩
  · intro u mem; rw [idle] at mem; cases mem
  · intro u mem
    rw [copies] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (List.mem_append_left _ mem)
    · obtain rfl := List.mem_singleton.mp mem
      exact .inr (.inr fun b pending came _ => unused.2 b pending came)
  · intro c mem
    rcases call.child mem with ⟨t, inside, rfl, _⟩ | rfl | rfl
    · have mem := List.mem_map_of_mem (f := Recorded.wire) inside
      rw [call.wires] at mem
      obtain ⟨_, _, eq⟩ := List.mem_mapIdx.mp mem
      rw [← eq]
    · rfl
    · rfl
  · intro c mem is
    obtain rfl := done c mem is
    exact ⟨call.owner.symm, by rw [serves]; exact List.mem_singleton.mpr rfl, .inr unused⟩
  · intro c mem e mem' peers _ same
    rcases peers with ⟨is, is'⟩ | ⟨came, came'⟩
    · rw [done c mem is, done e mem' is']
    · exact travels.once c mem e mem' came came' same

/-- The ids that the call uses. -/
theorem Built.issues (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (issued : Issued image counter s) (start : from' = counter (s.localState n)) (stop : to' = counter r.nextState) :
    Issues image counter s n r := by
  obtain ⟨queue, _, serves, _⟩ := call.goes
  refine ⟨start ▸ stop ▸ call.grows, fun u used => ?_⟩
  have own : u = d.packet.id.val → u % image.nodes.length = n.id ∧ u / image.nodes.length < counter r.nextState := by
    rintro rfl; exact ⟨call.counted.1, stop ▸ call.counted.2.2⟩
  rcases used with held | ⟨c, mem, came, rfl⟩
  · rw [RoleState.wireCopies, queue, serves] at held
    rcases List.mem_append.mp held with held | held
    · exact .inl (issued.held n call.member u (List.mem_append_left _ held))
    · exact .inr (own (List.mem_singleton.mp held))
  · exact .inr (own (by rw [call.arrives mem came]; rfl))

/-- **What `InRun.next` asks for.** -/
theorem Built.moves (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (issued : Issued image counter s) (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup)
    (canonical : CanonicalPending s.pending) (ids : UniqueNodeIds image) (live : wire a mark ∈ s.pending)
    (start : from' = counter (s.localState n)) (stop : to' = counter r.nextState)
    (onward : After course d.packet.id.val n.id d.target.val) : Moves image counter course s n (wire a mark) r := by
  obtain ⟨fresh, unused⟩ := call.unissued issued start
  have travels := call.travels unused onward
  have keeps := call.keeps on distinct unused travels
  have issues := call.issues issued start stop
  have token : ∀ c ∈ r.children, c.kind = .pacingTimer → (image.packetIdentity c.payload).kind = .rocePacingTimer := by
    intro c mem is
    rcases call.child mem with ⟨_, _, _, _, _, ⟨_, token⟩ | k⟩ | rfl | rfl
    · exact token
    · rw [is] at k; cases k
    · cases is
    · cases is
  refine ⟨travels, fun u waits free => ?_, fun c mem came _ => ?_, fun c mem books => absurd books.2 (not_deferred (token c mem books.1)),
    keeps.starts, fun c mem => ⟨fun came => ?_, fun is => .inl (token c mem is)⟩, issues.grows, keeps.copies, on, issued,
    on.step distinct canonical ids call.member live call.owner travels, issued.step canonical ids call.member issues⟩
  · exact absurd (List.mem_append_left _ (call.goes.1 ▸ waits)) (free.1 n call.member)
  · rw [call.arrives mem came]; exact .inl fresh
  · have := call.arrives mem (.inr came); rw [this] at came; cases came

end Machine

end DispatchProof.Model
