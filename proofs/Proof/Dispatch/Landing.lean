import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostCase
import Proof.Dispatch.HostAnswer
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.StageRelease

/-! # A remote arrival that sends segments and starts stages, from the shipped state to the run

An arrival at a host ends its packet. The host may then queue TCP segments, and make packets
that come later with a pacing timer: the first packets of stages that start. `Landed` says what
such a call did to the shipped state, and `landing` puts it into the run. A stage message, an
acknowledgment and a data packet that completes a stage are cases of it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- The host of the model holds the packets that wait at the shipped host. -/
theorem held_queue {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {o : event.PayloadId} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (waits : o ∈ s.queue.contents) :
    o.val ∈ (before.localState m).wireCopies := by
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  have arena := sync.arena _ declared
  change ((hosts sentBits x).map (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)))[slot]? = _ at arena
  have here : (hosts sentBits x)[slot]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s) := by
    rw [hosts, List.getElem?_mapIdx, host]; rfl
  have arena := (congrArg (Option.map _) here).symm.trans ((List.getElem?_map ..).symm.trans arena)
  rw [← Option.some.inj arena]
  exact List.mem_append_left _ (List.mem_map_of_mem waits)

/-- **What a call did that took a packet, queued `ps`, and made `qs` for later.** `s` becomes `s'` at
    one host. The packet in service stays. `mark` is the new stage index of the host, if the call
    changed it. `rs` are the packets of `ps` that answer the arriving packet. The others are segments. -/
structure Landed (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState) (ps qs : List image.PacketDescriptor)
    (mark : Option stage_index.HostStageSlot := none) (rs : List image.PacketDescriptor := []) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = relaid x.hosts slot mark
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  /-- Only segments of the host's own flows changed. -/
  aside : ∀ keep : event.FlowId → Bool, (∀ g ∈ s.generators.val, keep g.flow = false) →
    y.tcp_sent_segments.entries.filter (keep ·.1) = x.tcp_sent_segments.entries.filter (keep ·.1)
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  /-- The packet ended in `m`, and then the new packets entered. The segments joined the queue. -/
  stock : ∃ m, StoreSpec.drop (packets x) a.payload.val false = .ok m ∧
    (∀ p ∈ ps ++ qs, m p.id.val = none ∧ packets y p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩) ∧
    (∀ id, (∀ p ∈ ps ++ qs, p.id.val ≠ id) → packets y id = m id) ∧
    ((∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) →
      (s'.queue.contents.map (·.val), (s'.queue.contents.map (·.val)).map (seesIn (packets y))) =
        line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn m)) ps)
  /-- The call saves no length. A new packet has none. -/
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p ∨
    saved y.packets p = 0#u32 ∧ ∃ q ∈ ps ++ qs, q.id.val = p
  distinct : ((ps ++ qs).map (·.id.val)).Nodup
  answers : ∀ r ∈ rs, r ∈ ps
  own : ∀ p ∈ ps ++ qs, p ∈ rs ∨ p.ecn_marked = false ∧ sends s p.flow = true ∧ Deferred (kindOf p.kind)
  data : ∀ p ∈ ps, p ∈ rs ∨ kindOf p.kind = .data
  later : ∀ p ∈ qs, p.kind = .Data ∨ p.kind = .StageNotify
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  busy : s'.in_service = s.in_service
  departed : s'.departed_packets = s.departed_packets

/-- The queue of the host and what its packets show, after the packets `ps` joined. -/
def landedLine {sentBits : SentBits} (x : Rust) (slot : Nat) (a : Raw) (s : image.HostState)
    (ps : List image.PacketDescriptor) : List Nat × List Seen :=
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s
  line a.key.time_ns (R.queue, R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) ps

/-- What the model reads of an event is in its proposal. -/
private def bringsProposed (later : List Nat) (q : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool) : Option Nat :=
  match q.2.1 with
  | .PacketArrival => some q.2.2.1.val
  | .PacingTimer => if q.2.2.1.val ∈ later then some q.2.2.1.val else none
  | _ => none

/-- **What the event `o` may be**: a wake, a retransmission timer, or a pacing timer for a later packet or for a
    pacer. `later` are the packets of the pacing timers. -/
def OpAt (image : SimulationImage (family (Role Kept))) (node : event.NodeId) (later : List Nat) (o : scalar.ChildEmission) : Prop :=
  o.target = node ∧ (o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout ∨
    o.kind = .PacingTimer ∧ (o.payload.val ∈ later ∨ (image.packetIdentity o.payload.val).kind = .rocePacingTimer))

/-- The later packets that the events `ops` bring, in order. -/
def landedRung (later : List Nat) (ops : List scalar.ChildEmission) : List Nat :=
  ops.filterMap fun o => match o.kind with
    | .PacingTimer => if o.payload.val ∈ later then some o.payload.val else none
    | _ => none

/-- A host arm that writes its own row and the segments of its own flows. No other host sends these flows, so
    the other rows stay. -/
theorem hosts_own {x y : Rust} {slot : Nat} {s h' : image.HostState} {mark : Option stage_index.HostStageSlot}
    (own : states y.hosts = (states x.hosts).set slot h') (index : layout y.hosts = relaid x.hosts slot mark)
    (net : y.image = x.image)
    (aside : ∀ keep : event.FlowId → Bool, (∀ g ∈ s.generators.val, keep g.flow = false) →
      y.tcp_sent_segments.entries.filter (keep ·.1) = x.tcp_sent_segments.entries.filter (keep ·.1))
    (lone : ∀ i h, i ≠ slot → (states x.hosts)[i]? = some h → ∀ g ∈ h.generators.val, ∀ g' ∈ s.generators.val, g.flow ≠ g'.flow) :
    hosts sentBits y = (hosts sentBits x).set slot
      (row sentBits (reindexed x.hosts slot mark) y.tcp_sent_segments x.image slot h') := by
  have index : indices y.hosts = reindexed x.hosts slot mark := congrArg Prod.fst index
  simp only [hosts, own, index, net]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : slot = i
  · subst here
    by_cases fits : slot < (states x.hosts).length <;> simp [fits]
  · simp only [here, ite_false]
    cases at' : (states x.hosts)[i]? with
    | none => rfl
    | some h =>
      refine congrArg some ((row_index (reindexed_other x.hosts here mark) h).trans ?_)
      have same := aside (fun f => h.generators.val.any fun g => decide (g.flow = f)) fun g' mem' => by
        simpa [List.any_eq_false] using fun g mem => lone i h (Ne.symm here) at' g mem g' mem'
      simp only [row]
      rw [same]

/-- **The run-level half of an arrival that answers its packet, sends segments and starts stages.** `does` is the
    protocol, on the host's row before the call. If the PFC state stays, the HPCC records of the queue stay too, because
    a new packet has none. The SACK blocks of the replies follow the same rule. `echoes` says that an answer carries the CE bit of the event. `lone` says that no other host sends a flow of this host, and `starts` that the
    packets of a flow start at the host with its sender. -/
theorem landing {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      sends h f.flow = true → m.id ∈ course p)
    {ps qs rs : List RustTime.image.PacketDescriptor} (sized : ∀ q ∈ ps ++ qs, fits (factsOf q))
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {mark : Option stage_index.HostStageSlot} {last : U64} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer} {echoes : Bool} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Landed x shown n.state_slot.val a s s' ps qs mark rs) (drawn : DrawnAll SPRAY x shown ps rs (Echoes x a.payload)) (empty : blank.val = [])
    (writes : Writes a s.next_origin_seq last blank children ops) (cursor : s'.next_origin_seq = last)
    (rings : ∀ o ∈ ops, OpAt image n.id (qs.map (·.id.val)) o) (brought : landedRung (qs.map (·.id.val)) ops = qs.map (·.id.val))
    (lone : ∀ j h, j ≠ n.state_slot.val → (states x.hosts)[j]? = some h →
      ∀ g ∈ h.generators.val, ∀ g' ∈ s.generators.val, g.flow ≠ g'.flow)
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s').rest)
    (segments : Segments net shown.tcp_sent_segments)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : shown.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      Model.Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ p ∈ ps ++ qs, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧
      p.id.val / image.nodes.length < s'.next_payload_seq.val)
    (sound : ∀ r ∈ rs, r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧ a.target.val ∈ course r.id.val)
    (echo : echoes = true → ∀ r ∈ rs, (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity r.id.val).kind = .feedback ∧
      (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow)
    (records : s'.pfc = s.pfc ∧ optionsOf s'.tcp_receivers = optionsOf s.tcp_receivers ∧
      bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers ∨ ∀ m ∈ image.nodes, ∀ p, HostArm.held shown m p = HostArm.held x m p ∨
      m = descriptor n ∧ (p ∈ s'.queue.contents.map (·.val) ++
        (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p))
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      let N := row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s'
      let l := landedLine (sentBits := sentBits) x n.state_slot.val a s ps
      (s'.pfc = s.pfc → N.rest.records = R.rest.records) →
        (optionsOf s'.tcp_receivers = optionsOf s.tcp_receivers → N.rest.options = R.rest.options) →
        (bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers → N.rest.bitmaps = R.rest.bitmaps) → replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := N.rest, wake := N.wake, waiting := l.2
          join := ⟨false, ps.map (·.id.val), qs.map (·.id.val), if echoes then rs.map (·.id.val) else [], l.1⟩, ops := ops, ends := ends } timer)
    (logged : Logged x shown a ends ps)
    (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (adds : TcpLedger.Adds x.tcp_sent_segments shown.tcp_sent_segments ps)
    (names : ∀ o ∈ ops, o.kind = .TxReady →
      o.payload.val ∈ s'.queue.contents.map (·.val) ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silent : ends = some .Trimmed → echoes = false) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  obtain ⟨_, range, real, fine, sound', on, ticking, issued, lining, there⟩ := sync.valid
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      arm a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have cuts := run.cuts there called
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have pending := fun {r : TransitionResult (family (Role Kept)) (descriptor n).kind}
      (same : r.supersededTimer = timer) => run.released (r := r) there called
    (req := req) (by change shown.superseded_timers.val = _; rw [released, show x.superseded_timers.val = [] from sync.valid.1]; rfl)
    (same ▸ request)
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  let N := row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s'
  have old : (hosts sentBits x)[n.state_slot.val]? = some R := by
    rw [hosts, List.getElem?_mapIdx, F.host]; rfl
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := state mid mem
    change (hosts sentBits x)[n.state_slot.val]?.map _ = _ at this
    rw [old] at this
    exact (Option.some.inj this).symm
  -- The copy that arrives is the stored packet.
  have wired : ∀ e, packets x a.payload.val = some e → image.wirePacket (project fix.marks a) = copyOf a.payload.val e.descriptor :=
    fun e stored => lining.2.physical stored (cuts.state.flying _ cuts.pending (.inl (by change kind a.kind = _; rw [kindA]; rfl)))
      (listed.packet (run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)))
  obtain ⟨m, drops, enters, others, lined⟩ := F.stock
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1 came drops
  let both := ps ++ qs
  let new := both.map (·.id.val)
  have mine : ∀ {p}, p ∈ new ↔ ∃ q ∈ both, q.id.val = p := List.mem_map
  -- A new packet has a new id. So it was not stored, and it is not the packet that ends.
  have unissued : ∀ p ∈ both, ¬Below image (counters payloads) before p.id.val := by
    intro p inside below
    obtain ⟨home, low, _⟩ := minted p inside
    have := below mid mem (show mid.id = _ from owner.trans home.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr low)
  have foreign : ∀ p ∈ both, p.id.val ≠ a.payload.val := fun p inside eq =>
    unissued p inside (eq ▸ issued.flying _ live.1 came)
  have fresh : ∀ p ∈ both, packets x p.id.val = none := fun p inside =>
    (drop_other drops (foreign p inside)).symm.trans (enters p inside).1
  have entry : ∀ p ∈ both, packets shown p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ :=
    fun p inside => (enters p inside).2
  -- A host makes whole packets.
  have plain : ∀ q ∈ both, kindOf q.kind ≠ .roceTrimmed := by
    intro q inside cut
    rcases F.own q inside with answer | ⟨_, _, deferred⟩
    · rw [(sound q answer).2.1] at cut; cases cut
    · rw [cut] at deferred; rcases deferred with k | k <;> cases k
  -- An older packet has the entry that the end of the arriving packet left.
  have stay : ∀ p, p ∉ new → packets shown p = m p := fun p other =>
    others p fun q inside eq => other (mine.mpr ⟨q, inside, eq⟩)
  have waits : ∀ p ∈ R.queue, p ∉ new ∧ (packets shown p).map resident = (packets x p).map resident := by
    intro p inside
    have wired : p ∈ (before.localState mid).wireCopies := by rw [here]; exact List.mem_append_left _ inside
    have older : p ∉ new := fun isNew => by
      obtain ⟨q, is, rfl⟩ := mine.mp isNew
      exact unissued q is (issued.held mid mem _ wired)
    refine ⟨older, ?_⟩
    rw [stay p older]
    exact (gone.moved p).resolve_right fun away => away mid mem wired
  let l := landedLine (sentBits := sentBits) x n.state_slot.val a s ps
  have queue : N.queue = l.1 ∧ N.queue.map (fun p => ((hostStorage sentBits).table shown p).map Resident.seen) = l.2 := by
    have was : (s.queue.contents.map (·.val)).map (seesIn m) =
        (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen := by
      refine List.map_congr_left fun p inside => ?_
      rw [seesIn_table]
      have := (waits p inside).2
      rw [stay p (waits p inside).1] at this
      have := congrArg (Option.map Resident.seen) this
      simp only [Option.map_map] at this
      exact this
    have both := lined fun o waiting p inside eq =>
      (waits o.val (List.mem_map_of_mem waiting)).1 (mine.mpr ⟨p, List.mem_append_left _ inside, eq.symm⟩)
    rw [was] at both
    refine ⟨congrArg Prod.fst both, Eq.trans ?_ (congrArg Prod.snd both)⟩
    exact List.map_congr_left fun p _ => seesIn_table sentBits shown p
  let plan : Plan Kept :=
    { rest := N.rest, wake := N.wake, waiting := l.2
      join := ⟨false, ps.map (·.id.val), qs.map (·.id.val), if echoes then rs.map (·.id.val) else [], l.1⟩, ops := ops, ends := ends }
  have exact_new : plan.join.fresh ++ plan.join.later = new := by simp [plan, new, both]
  -- A packet of the call is known by its id.
  have sole : ∀ {p q}, p ∈ both → q ∈ both → p.id.val = q.id.val → p = q := fun {p q} one two same' => by
    have := (entry p one).symm.trans (same' ▸ entry q two)
    simp only [Option.some.injEq, StoreSpec.Entry.mk.injEq] at this
    exact this.1
  have inBoth : ∀ r ∈ rs, r ∈ both := fun r is => List.mem_append_left _ (F.answers r is)
  have onlyNew : ∀ p, p ∈ plan.join.fresh ++ plan.join.later ↔ p ∈ new := fun p => by rw [exact_new]
  -- The events.
  obtain ⟨rows, batch, wires, parts⟩ := writes
  have kinds : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ (row.event.kind = .TxReady ∨
      row.event.kind = .RetransmissionTimeout ∨ row.event.kind = .PacingTimer ∧
        (row.event.payload.val ∈ plan.join.later ∨ (image.packetIdentity row.event.payload.val).kind = .rocePacingTimer)) := by
    intro row inside
    have there' : proposed row ∈ ops.map fun o => (o.target, o.kind, o.payload, o.time_ns, false) :=
      parts ▸ List.mem_map_of_mem inside
    obtain ⟨o, isOp, eq⟩ := List.mem_map.mp there'
    simp only [proposed, Prod.mk.injEq] at eq
    obtain ⟨target, kind', payload, _, unmarked⟩ := eq
    obtain ⟨one, three⟩ := rings o isOp
    rw [kind', payload] at three
    exact ⟨by rw [← target, one, own], unmarked.symm, three⟩
  have count : s'.next_origin_seq.val = s.next_origin_seq.val + ops.length := by
    have one := (EventProof.batch_result batch).2.1
    have two := congrArg List.length parts
    simp only [List.length_map] at two
    rw [cursor]; omega
  have E : Seats sentBits x shown n.state_slot.val R N plan.join (fix.marks a) s.next_origin_seq plan.ops.length :=
    { old := old
      own := hosts_own F.hosts F.slots F.net F.aside lone
      switches := by
        change shown.switch_states.val.mapIdx (SwitchArm.row sentBits shown.switch_queue_bytes shown.switch_pfc_orders
          shown.image) = x.switch_states.val.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
        rw [F.switches.1, F.switches.2.1, F.switches.2.2, F.net]
      same := by
        have busy : N.busy = R.busy := by simp only [N, R, row, F.busy]; rfl
        have sent : N.sent = R.sent := by simp only [N, R, row, F.busy]; rfl
        have departed : N.departed = R.departed := by simp only [N, R, row, F.departed]
        have cursor : N.cursor = s.next_origin_seq.val + ops.length := count
        change N = Row.one l.1 R.busy R.sent N.wake R.departed (s.next_origin_seq.val + ops.length) N.rest
        rw [← queue.1, ← cursor, ← busy, ← sent, ← departed]
        rfl
      start := rfl
      whole := F.whole.trans real.whole.symm
      single := by rw [F.switches.1, F.net]; exact real.single
      store := F.store
      net := F.net
      intact := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
        rintro ⟨e, stored, cut⟩
        obtain rfl := Option.some.inj ((entry q is).symm.trans stored)
        exact plain q is cut
      lengths := fun p stored => (F.lengths p stored).elim (fun same' => same') fun ⟨none', q, is, eq⟩ => by
        rw [none', saved_absent (eq ▸ fresh q is)]
      absent := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
        exact fresh q is
      enter := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
        refine ⟨_, entry q is, ?_, rfl, rfl⟩
        change q.ecn_marked = (fix.marks a && decide (q.id.val ∈ if echoes then rs.map (·.id.val) else []))
        rcases F.own q is with answer | ⟨unmarked, _⟩
        · rw [(sound q answer).1]
          cases echoes <;> simp [List.mem_map_of_mem answer]
        · by_cases answer : q ∈ rs
          · rw [(sound q answer).1]
            cases echoes <;> simp [List.mem_map_of_mem answer]
          · have aside : q.id.val ∉ rs.map (·.id.val) := fun inside => by
              obtain ⟨r, isR, eq⟩ := List.mem_map.mp inside
              exact answer (sole is (inBoth r isR) eq.symm ▸ isR)
            rw [unmarked]
            cases echoes <;> simp [aside]
      kept := fun p other e' now => by
        rw [stay p fun inside => other ((onlyNew p).mpr inside)] at now
        obtain ⟨e, was, same', _, transmitters, _⟩ := gone.kept p e' now
        exact ⟨e, was, same' ▸ .refl _, by rw [same'], transmitters⟩ }
  have even : R.queue.length = (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen).length := by simp
  have order : l.1.Perm (R.queue ++ ps.map (·.id.val)) := line_perm (ps := ps) even
  have apart : Apart sentBits image x shown before plan.join :=
    { moved := fun p other => by
        change (packets shown p).map resident = _ ∨ _
        rw [stay p fun inside => other ((onlyNew p).mpr inside)]
        exact gone.moved p
      ended := fun p e' other now done => by
        have older : p ∉ new := fun inside => other ((onlyNew p).mpr inside)
        rw [stay p older] at now
        obtain ⟨e, was, _, _, _, final⟩ := gone.kept p e' now
        rcases final done with before' | ⟨rfl, stays⟩
        · exact .inl ⟨e, was, before'⟩
        · refine .inr ⟨fun waits => ?_, gone.away, stays⟩
          rcases List.mem_append.mp (order.mem_iff.mp waits) with waited | isNew
          · exact gone.away mid mem (by rw [here]; exact waited)
          · exact older (by simp only [new, both, List.map_append]; exact List.mem_append_left _ isNew)
      over := fun p other was => by
        have older : p ∉ new := fun inside => other ((onlyNew p).mpr inside)
        by_contra alive
        obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp alive
        obtain ⟨e', stored, is⟩ := Option.bind_eq_some_iff.mp now
        rw [stay p older] at stored
        split at is
        · cases is
        · rename_i living
          obtain ⟨e, before', was', _⟩ := gone.lasts p e' stored (by simpa using living)
          exact content_alive before' was' was }
  have finished : content shown a.payload.val = none := by
    by_contra alive
    obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp alive
    obtain ⟨e', stored, is⟩ := Option.bind_eq_some_iff.mp now
    rw [stay _ fun isNew => by
      obtain ⟨q, is, eq⟩ := mine.mp isNew
      exact foreign q is eq] at stored
    rw [gone.over e' stored] at is
    cases is
  have waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table shown p).map Resident.seen := by
    change l.2 = l.1.map _
    rw [← queue.1]; exact queue.2.symm
  -- What the side tables hold for the queue changes only when the tables change. A new packet has no entry there.
  have perm : (s'.queue.contents.map (·.val)).Perm (s.queue.contents.map (·.val) ++ ps.map (·.id.val)) := by
    rw [show s'.queue.contents.map (·.val) = _ from queue.1]; exact order
  have quiet_side {α : Type} (f : Nat → Option α) (blank : ∀ r ∈ ps, f r.id.val = none) :
      (fun p => if p ∈ s'.queue.contents.map (·.val) then f p else none) = fun p => if p ∈ s.queue.contents.map (·.val) then f p else none := by
    funext p
    by_cases was : p ∈ s.queue.contents.map (·.val)
    · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
    · rw [ite_eq_right was]
      split
      · rename_i now
        obtain ⟨r, is, rfl⟩ := List.mem_map.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
        exact blank r is
      · rfl
  have blank' : ∀ r ∈ ps, recordIn (recordsOf s.pfc) r.id.val = none ∧ replyIn (optionsOf s.tcp_receivers) r.id.val = none ∧
      replyIn (bitmapsOf s.swift_receivers) r.id.val = none := fun r is => by
    have none' := run.blank there _ (unissued r (List.mem_append_left _ is)) _ mem
    change HostArm.held x mid r.id.val = SideRecords.empty at none'
    unfold HostArm.held at none'
    dsimp only [mid] at none'
    rw [show (states x.hosts)[n.state_slot.val]? = some s from F.host] at none'
    simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
  have same_records : s'.pfc = s.pfc → N.rest.records = R.rest.records := fun pfc => by
    change SwitchArm.shown _ (recordsOf s'.pfc) = SwitchArm.shown _ (recordsOf s.pfc)
    rw [pfc]
    exact quiet_side (recordIn (recordsOf s.pfc)) fun r is => (blank' r is).1
  have same_options : optionsOf s'.tcp_receivers = optionsOf s.tcp_receivers → N.rest.options = R.rest.options := fun live => by
    change SwitchArm.visible _ (optionsOf s'.tcp_receivers) = SwitchArm.visible _ (optionsOf s.tcp_receivers)
    rw [live]
    exact quiet_side (replyIn (optionsOf s.tcp_receivers)) fun r is => (blank' r is).2.1
  have same_bitmaps : bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers → N.rest.bitmaps = R.rest.bitmaps := fun live => by
    change SwitchArm.visible _ (bitmapsOf s'.swift_receivers) = SwitchArm.visible _ (bitmapsOf s.swift_receivers)
    rw [live]
    exact quiet_side (replyIn (bitmapsOf s.swift_receivers)) fun r is => (blank' r is).2.2
  have does : replies .host (before.localState mid) a plan timer := by rw [here]; exact does same_records same_options same_bitmaps
  -- The identity that the run fixed for a new packet.
  have identity : ∀ p ∈ both, fix.identity p.id.val = some (factsOf p) := fun p inside =>
    run.made there called _ _
      (by change (packets shown p.id.val).map _ = _; rw [entry p inside]; exact congrArg some (Facts.intact (plain p inside))) (unissued p inside) (sized p inside)
  refine E.answers (SPRAY := SPRAY) (net := net) (fits := fits) (rows := rows) (blank := blank) (req := req)
    apart (filled there) owned ids distinct run.quiet buf held rest' sync wf live mem owner
    (by rw [shape, kindA]; rfl) (run.valid there _ live.1) kindA rfl ?soon ?order F.grows
    (by rw [exact_new]; exact F.distinct) ?counted ?echo ?brought ?own ?again ?starts (run.booked there) (run.carried there) empty batch
    wires does request (fun same call => pending same (.feedback (releases same call))) rfl rfl waiting released (run.still there)
    (drawn.preserves F.store fun p mem => by
      obtain ⟨q, is, rfl⟩ := List.mem_map.mp mem
      exact .inl (fresh q (List.mem_append_left _ is))) (fun p now => (drawn.noted p now).imp_right fun is => order.mem_iff.mpr (List.mem_append_right _ is)) renewed F.flag (congrArg Prod.snd F.slots) segments ?shows ?fit ?laters ?queued ?records now finished
    (E.logs (fun p inside => by obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside); exact unissued q is) adds
      fun p is => ⟨⟨_, entry p (List.mem_append_left _ is), rfl⟩, order.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem is))⟩) next cuts ?names ?trimmed ?silent run.mode ?books
  case names =>
    intro o inside wake
    refine (names o inside wake).imp_left fun waits' => ?_
    change _ ∈ l.1
    rw [← queue.1]; exact waits'
  case trimmed =>
    obtain ⟨e, stored, _⟩ := logged
    change ends = _ ↔ _
    rw [trimmed e stored, show image.wirePacket (wire a (fix.marks a)) = _ from wired e stored]; rfl
  case silent =>
    intro is
    change (if echoes then rs.map (·.id.val) else []) = []
    rw [silent is]; rfl
  case books =>
    refine Logged.books run listed there live.1 kindA E rfl rfl rfl (fun p isNew old => ?_)
      (fun q is => identity q (List.mem_append_left _ is)) (fun q is => ⟨_, _, entry q (List.mem_append_left _ is)⟩) sync.valid.2.2.1.store logged wired
      (drawn.drives (List.nodup_append.mp (by simpa using F.distinct)).1 F.data fun r is => ⟨(sound r is).2.1, fun held => held⟩)
    obtain ⟨q, is, rfl⟩ := List.mem_map.mp isNew
    exact unissued q (List.mem_append_left _ is) (issued.held mid mem _ ((sync.valid.2.2.2.2.1.marks _ mem).2 _ old).1)
  case soon =>
    intro row inside is
    rcases (kinds row inside).2.2 with k | k | ⟨k, _⟩ <;> rw [k] at is <;> cases is
  case order => simpa [plan, Join.own] using order
  case counted =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
    exact ⟨(minted q is).1.trans owner.symm, (minted q is).2⟩
  case echo =>
    intro p inside
    change p ∈ if echoes then rs.map (·.id.val) else [] at inside
    cases echoes with
    | false => simp at inside
    | true =>
      obtain ⟨r, is, rfl⟩ := List.mem_map.mp inside
      exact ⟨List.mem_map_of_mem (F.answers r is), echo rfl r is⟩
  case brought =>
    have one : ∀ l : List Recorded, l.filterMap plan.join.brings = (l.map proposed).filterMap (bringsProposed plan.join.later) := by
      intro l; rw [List.filterMap_map]
      refine List.filterMap_congr fun r _ => ?_
      simp only [Join.brings, Function.comp, bringsProposed, proposed]
      generalize r.event.kind = k
      cases k <;> rfl
    rw [one, parts, List.filterMap_map]
    refine (List.filterMap_congr fun o inside => ?_).trans brought
    simp only [Function.comp, bringsProposed]
    rcases (rings o inside).2 with k | k | ⟨k, _⟩ <;> rw [k]
  case own =>
    intro row inside
    obtain ⟨target, plain, wake | timer | ⟨pace, which⟩⟩ := kinds row inside
    · exact ⟨target, plain, .inl wake⟩
    · exact ⟨target, plain, .inr (.inr (.inl timer))⟩
    · refine ⟨target, plain, .inr (.inl ⟨pace, which.symm.imp_right ?_⟩)⟩
      intro isNew
      obtain ⟨q, is, eq⟩ := mine.mp ((onlyNew _).mp (List.mem_append_right _ isNew))
      refine ⟨?_, .inl isNew⟩
      rw [← eq, listed.packet (identity q is)]
      rcases F.own q is with answer | ⟨_, _, deferred⟩
      · obtain ⟨q', later, same'⟩ := List.mem_map.mp isNew
        obtain rfl : q' = q := sole (List.mem_append_right _ later) is (same'.trans eq.symm)
        rcases F.later q' later with k | k
        · exact .inl (by simp [factsOf, k, kindOf])
        · exact .inr (by simp [factsOf, k, kindOf])
      · exact deferred
  case again =>
    intro row inside _ _ booked _ same' _
    rcases (kinds row inside).2.2 with k | k | ⟨_, isNew | free⟩
    · have := booked.1; simp [Recorded.wire, EventProof.wire, k, kind] at this
    · have := booked.1; simp [Recorded.wire, EventProof.wire, k, kind] at this
    · obtain ⟨q, is, eq⟩ := mine.mp ((onlyNew _).mp (List.mem_append_right _ isNew))
      exact absurd (eq.trans same') (foreign q is)
    · exact absurd booked.2 (not_deferred free)
  case starts =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
    rcases F.own q is with answer | ⟨_, sender, deferred⟩
    · exact owner ▸ (sound q answer).2.2
    exact starts there mem rfl F.host (identity q is) deferred sender
  case fit =>
    intro p inside e at'
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyNew p).mp inside)
    rw [entry q is] at at'
    cases at'
    exact sized q is
  case laters =>
    intro r _ _ inside
    obtain ⟨q, is, eq⟩ := List.mem_map.mp (show r.event.payload.val ∈ qs.map (·.id.val) from inside)
    refine ⟨?_, fun e' stored' => ?_⟩
    · rw [← eq, listed.packet (identity q (List.mem_append_right _ is))]
      change Deferred (kindOf q.kind)
      rcases F.later q is with k | k <;> rw [k]
      · exact .inl rfl
      · exact .inr rfl
    · rw [← eq, entry q (List.mem_append_right _ is)] at stored'
      obtain rfl := Option.some.inj stored'
      exact F.later q is
  case shows =>
    intro p old
    by_cases eq : p = a.payload.val
    · exact .inr (.inr (.inl ⟨came, eq.symm⟩))
    · refine .inl ?_
      unfold content
      rw [stay p fun inside => old ((onlyNew p).mpr inside), drop_other drops eq]
  case queued =>
    intro p inside
    have inside : p ∈ ps.map (·.id.val) := by simpa [plan, Join.own] using inside
    obtain ⟨q, is, rfl⟩ := List.mem_map.mp inside
    have now := entry q (List.mem_append_left _ is)
    refine ⟨⟨_, now, ?_⟩, drawn.chosen F.net is now⟩
    rcases F.data q is with answer | data
    · simp [Facts.travels, factsOf, (sound q answer).2.1, PacketKind.deliveryLane]
    · simp [Facts.travels, factsOf, data, PacketKind.deliveryLane]
  case records =>
    intro m declared p
    rcases records with ⟨pfc, live, bits⟩ | records
    · exact .inl (held_host F.host F.hosts F.switches.1 (fun _ _ => by rw [pfc]) (fun _ _ => by rw [live]) fun _ _ => by rw [bits])
    rcases records m declared p with same' | ⟨eq, waits' | came'⟩
    · exact .inl same'
    · refine .inr ⟨eq, .inl ?_⟩
      change p ∈ l.1 ++ R.busy.toList
      rw [← queue.1]; exact waits'
    · exact .inr ⟨eq, .inr came'⟩

end DispatchProof.HostArm
