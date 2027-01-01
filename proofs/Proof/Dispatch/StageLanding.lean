import Proof.Dispatch.Releases
import Proof.Dispatch.Landing
import Proof.Dispatch.TokenKind

/-! # The starts of stages at the end of a remote arrival

A remote arrival ends its packet, may queue segments of its own, and then starts the stages that
are ready. `landed` puts the two parts together: from the state before the call, and for the
three arrivals that start stages. `portIn` is the sending side of a host as the protocol sees it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- **The sending side of a host**, from its private state. -/
def portIn (input : RoleState (family (Role Kept)) .host) : TcpBurst.Port where
  queue := (input.serviceQueue, input.privateState.waiting)
  busy := input.committedService
  wake := input.privateState.wake
  sourced := input.privateState.rest.state.sourced_packets
  sent := ⟨input.privateState.rest.segments⟩
  boards := scores input.privateState.rest.state.tcp_receivers

/-- **The host after the starts**: its senders, stages and index, and its sending side. -/
def Kept.after (rest : Kept) (slot : stage_index.HostStageSlot) (c : Board) : Kept :=
  { rest with
    state := { rest.state with generators := c.senders, stages := c.stages, roce_selective := c.pairs,
                                 next_payload_seq := c.next, sourced_packets := c.port.sourced,
                                 tcp_receivers := rescored c.port.boards rest.state.tcp_receivers }
    index := some { slot with index := c.index }, segments := c.port.sent.entries }

/-- **The plan of the starts `ms`** that lead to the host `c`. `ps` are the segments that the arrival queued before
    them, and `ops` its events. -/
def startsPlan (rest : Kept) (slot : stage_index.HostStageSlot) (ps : List image.PacketDescriptor) (ops : List scalar.ChildEmission)
    (ms : List Begun) (c : Board) : Plan Kept where
  rest := rest.after slot c
  wake := c.port.wake
  waiting := c.port.queue.2
  join := ⟨false, (ps ++ ms.flatMap Begun.burst).map (·.id.val), (ms.filterMap Begun.packet).map (·.id.val), [], c.port.queue.1⟩
  ops := ops ++ ms.flatMap Begun.ops

/-- `y` is `x` with one host changed. The store, the segments, the path choices, the observations and the released timers
    may change. -/
structure HostMoved (x y : Rust) (slot : Nat) (s' : image.HostState) (i' : stage_index.HostStageSlot) : Prop where
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : indices y.hosts = (indices x.hosts).set slot i'
  form : tabled y.hosts = tabled x.hosts
  others : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧
    y.has_selective_roce = x.has_selective_roce

theorem Rewritten.moved {x y : Rust} {slot : Nat} {s' i' lot joins} (R : Rewritten x y slot s' i' lot joins) : HostMoved x y slot s' i' :=
  ⟨R.hosts, R.slots, R.form, by obtain ⟨a, b, c, d, e, _, g⟩ := R.others; exact ⟨a, b, c, d, e, g⟩⟩

theorem HostMoved.trans {x y z : Rust} {slot : Nat} {s s' : image.HostState} {i i' : stage_index.HostStageSlot}
    (one : HostMoved x y slot s i) (two : HostMoved y z slot s' i') : HostMoved x z slot s' i' where
  hosts := by rw [two.hosts, one.hosts, List.set_set]
  slots := by rw [two.slots, one.slots, List.set_set]
  form := two.form.trans one.form
  others := by
    obtain ⟨a, b, c, d, e, g⟩ := one.others
    obtain ⟨a', b', c', d', e', g'⟩ := two.others
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, g'.trans g⟩

/-- The two ways to say that a packet is stored. -/
theorem stored_at (z : Rust) (p : Nat) : StoreProof.storeMap StoreProof.payloadOf z.packets p ≠ none ↔ packets z p ≠ none := by
  change _ ↔ (StoreProof.storeView z.packets p).map _ ≠ none
  rw [StoreProof.storeView_eq, ne_eq, ne_eq, Option.map_eq_none_iff]

/-- **New packets entered the store**, from `m` to `m'`, at the instant of the event. -/
structure Entered' (m m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (a : Raw) (made : List image.PacketDescriptor) : Prop where
  fresh : ∀ p ∈ made, m p.id.val = none ∧ m' p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩
  kept : ∀ id, (∀ p ∈ made, p.id.val ≠ id) → m' id = m id
  distinct : (made.map (·.id.val)).Nodup

theorem Holds'.entered {x y : Rust} {a : Raw} {l : List image.PacketDescriptor} (H : Holds' x y a l) : Entered' (packets x) (packets y) a l :=
  ⟨H.fresh, H.kept, H.distinct⟩

theorem Entered'.refl (m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (a : Raw) : Entered' m m a [] :=
  ⟨by simp, fun _ _ => rfl, by simp⟩

theorem Entered'.trans {m m1 m2 : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {a : Raw} {l k : List image.PacketDescriptor}
    (one : Entered' m m1 a l) (two : Entered' m1 m2 a k) : Entered' m m2 a (l ++ k) := by
  have apart : ∀ p ∈ k, ∀ q ∈ l, q.id.val ≠ p.id.val := fun p mem q mem' eq => by
    have := (two.fresh p mem).1
    rw [← eq, (one.fresh q mem').2] at this
    cases this
  refine ⟨fun p mem => ?_, fun id other => ?_, ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · refine ⟨(one.fresh p mem).1, ?_⟩
      rw [two.kept _ fun q mem' eq => apart q mem' p mem eq.symm]; exact (one.fresh p mem).2
    · exact ⟨by rw [← one.kept _ (apart p mem)]; exact (two.fresh p mem).1, (two.fresh p mem).2⟩
  · rw [two.kept id fun p mem => other p (List.mem_append_right _ mem),
      one.kept id fun p mem => other p (List.mem_append_left _ mem)]
  · rw [List.map_append, List.nodup_append]
    refine ⟨one.distinct, two.distinct, ?_⟩
    intro u memU v memV eq
    obtain ⟨q, mem', rfl⟩ := List.mem_map.mp memU
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp memV
    exact apart p mem q mem' eq

theorem Entered'.perm {m m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {a : Raw} {l k : List image.PacketDescriptor}
    (H : Entered' m m' a l) (same : l.Perm k) : Entered' m m' a k :=
  ⟨fun p mem => H.fresh p (same.mem_iff.mpr mem), fun id other => H.kept id fun p mem => other p (same.mem_iff.mp mem),
    (same.map _).nodup_iff.mp H.distinct⟩

/-- **What the starts did to the state before the call.** `m` is the store after the end of the packet, and `x1` the
    state before the starts. Before them the arrival queued the packets `ps`. -/
theorem landed {x x1 y : Rust} {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {slot : Nat} {a : Raw} {node : event.NodeId} {s s1 : image.HostState}
    {i1 : stage_index.HostStageSlot} {b c : Board} {ms : List Begun} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {last : U64} {ps rs lot joins : List image.PacketDescriptor}
    (host : (states x.hosts)[slot]? = some s) (whole : x.local_node = none)
    (R1 : HostMoved x x1 slot s1 i1) (calm : s1.in_service = s.in_service ∧ s1.departed_packets = s.departed_packets)
    (grows : s.next_payload_seq.val ≤ s1.next_payload_seq.val) (flows : sends s1 = sends s)
    (ends : StoreSpec.drop (packets x) a.payload.val false = .ok m) (H1 : Entered' m (packets x1) a ps)
    (line1 : (∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) →
      (TcpBurst.portOf (sends s1) x1 s1).queue = 
        line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn m)) ps)
    (lengths1 : ∀ p, packets x1 p ≠ none → saved x1.packets p = saved x.packets p)
    (answers : ∀ r ∈ rs, r ∈ ps) (own1 : ∀ p ∈ ps, p ∈ rs ∨ p.ecn_marked = false ∧ sends s p.flow = true ∧ kindOf p.kind = .data)
    (aside1 : ∀ keep : event.FlowId → Bool, (∀ g ∈ s.generators.val, keep g.flow = false) →
      x1.tcp_sent_segments.entries.filter (keep ·.1) = x.tcp_sent_segments.entries.filter (keep ·.1))
    (senders : b.senders = s1.generators) (port : b.port = TcpBurst.portOf (sends s1) x1 s1)
    (all : c.port.queue = line a.key.time_ns b.port.queue (ms.flatMap Begun.burst)) {T : List (event.FlowId × event.PayloadId)} (begins : AllBegin T x.image node a.key.time_ns b.senders.val s1.next_payload_seq ms c.next)
    (R2 : Rewritten x1 y slot (c.host s1 q last) { i1 with index := c.index } lot joins)
    (port2 : c.port = TcpBurst.portOf (sends s1) y (c.host s1 q last))
    (H2 : Holds' x1 y a (ms.flatMap Begun.made)) (N : TcpBurst.Notes s1.generators.val x1.tcp_sent_segments y.tcp_sent_segments (ms.flatMap Begun.burst)) :
    Landed x y slot a s (c.host s1 q last) (ps ++ ms.flatMap Begun.burst) (ms.filterMap Begun.packet) (some { i1 with index := c.index }) rs := by
  have R := R1.trans R2.moved
  obtain ⟨o1, o2, o3, o4, o5, o7⟩ := R.others
  have H := (H1.trans H2.entered).perm (k := (ps ++ ms.flatMap Begun.burst) ++ ms.filterMap Begun.packet)
    (by rw [List.append_assoc]; exact (made_perm ms).append_left _)
  have sender : ∀ {f}, SendsIn b.senders.val f → sends s f = true := by
    rintro f ⟨g, inside, eq⟩
    rw [← flows]
    exact List.any_eq_true.mpr ⟨g, by rw [← senders]; exact inside, by simp [eq]⟩
  have windows := begins.windows
  refine ⟨host, R.hosts, Prod.ext R.slots R.form, ⟨o3, o4, o5⟩, o1.trans whole, o2, ?_, o7, H2.store,
    ⟨m, ends, H.fresh, H.kept, fun apart => ?_⟩, fun p stored => ?_, H.distinct, fun r is => List.mem_append_left _ (answers r is), ?_, ?_, fun p mem => (begins.minted.2 p mem).elim fun _ ⟨_, _, _, _, _, which, _⟩ => which, ?_, calm.1, calm.2⟩
  · intro keep off
    refine (N.aside keep fun g mem _ _ => ?_).trans (aside1 keep off)
    have : sends s g.flow = true := by rw [← flows]; exact List.any_eq_true.mpr ⟨g, mem, by simp⟩
    obtain ⟨g0, mem0, same'⟩ := List.any_eq_true.mp this
    rw [← of_decide_eq_true same']; exact off g0 mem0
  · have one := line1 fun o waits p mem => apart o waits p (List.mem_append_left _ mem)
    have two := all
    rw [port2, port, one] at two
    refine Eq.trans two ?_
    unfold line
    rw [List.foldl_append]
  · rw [H2.lengths]
    by_cases was : packets x1 p = none
    · have new : ∃ q ∈ ms.flatMap Begun.made, q.id.val = p := by
        by_contra other
        exact stored ((H2.kept p fun q mem eq => other ⟨q, mem, eq⟩).trans was)
      obtain ⟨q, mem, eq⟩ := new
      refine .inr ⟨saved_absent was, q, ?_, eq⟩
      rw [List.append_assoc]
      exact List.mem_append_right _ ((made_perm ms).mem_iff.mp mem)
    · exact .inl (lengths1 p was)
  · intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (own1 p mem).imp_right fun ⟨unmarked, mine, data⟩ => ⟨unmarked, mine, .inl data⟩
      · obtain ⟨_, unmarked, g, inside, t, _, _, flow, _, header, kind, _⟩ := windows p mem
        exact .inr ⟨unmarked, sender ⟨g, inside, flow.symm⟩, .inl (by rw [kind]; rfl)⟩
    · obtain ⟨_, _, _, _, _, _, which, unmarked, mine⟩ := begins.minted.2 p mem
      refine .inr ⟨unmarked, sender mine, ?_⟩
      rcases which with k | k <;> rw [k]
      · exact .inl rfl
      · exact .inr rfl
  · intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (own1 p mem).imp_right (·.2.2)
    · obtain ⟨_, _, g, inside, t, _, _, flow, _, header, kind, _⟩ := windows p mem
      exact .inr (by rw [kind]; rfl)
  · exact grows.trans begins.minted.1

/-- **A token of a queue pair or of a sender with BBR** has the kind of a pacing timer. -/
theorem Tokens.ticks {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (tokens : Tokens image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {t : event.PayloadId}
    (is : TimerToken h.generators.val (tickersOf (scores h.tcp_receivers)) t) : (image.packetIdentity t.val).kind = .rocePacingTimer := by
  rcases is with ⟨g, inside, is⟩ | ⟨flow, is⟩
  · exact tokens.here still host inside is
  · exact tokens.departing still host is

/-- **The events of the starts**, for the run. `tokens` says that the token of a sender's pacer is no packet. -/
theorem starts_ring {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {node : event.NodeId} {now : U64}
    {l : List RustTime.image.FlowGeneratorState} {seq last : U64} {ms : List Begun} {T : List (event.FlowId × event.PayloadId)} (begins : AllBegin T net node now l seq ms last)
    (tokens : ∀ t, TimerToken l T t → (image.packetIdentity t.val).kind = .rocePacingTimer)
    (timed : ∀ p ∈ ms.filterMap Begun.packet, Deferred (image.packetIdentity p.id.val).kind) :
    (∀ o ∈ ms.flatMap Begun.ops, OpAt image node ((ms.filterMap Begun.packet).map (·.id.val)) o) ∧
      landedRung ((ms.filterMap Begun.packet).map (·.id.val)) (ms.flatMap Begun.ops) = (ms.filterMap Begun.packet).map (·.id.val) := by
  let new := (ms.filterMap Begun.packet).map (·.id.val)
  obtain ⟨brings, each⟩ := begins.events (fun t => t.val ∈ new) (fun p inside => List.mem_map_of_mem inside)
    fun t own inside => by
      obtain ⟨p, isNew, eq⟩ := List.mem_map.mp inside
      exact not_deferred (tokens t own) (eq ▸ timed p isNew)
  obtain ⟨others, same'⟩ := begins.wakes
  refine ⟨fun o mem => ?_, ?_⟩
  · rcases others o mem with mem | ⟨target, wake | timer⟩
    · obtain ⟨target, pace, which⟩ := each o mem
      refine ⟨target, .inr (.inr ⟨pace, ?_⟩)⟩
      rcases which with ⟨p, isNew, eq⟩ | token
      · exact .inl (List.mem_map.mpr ⟨p, isNew, by rw [eq]⟩)
      · exact .inr (tokens _ token)
    · exact ⟨target, .inl wake⟩
    · exact ⟨target, .inr (.inl timer)⟩
  · unfold landedRung
    rw [same' _ fun o k => by rcases k with k | k <;> simp [k]]
    refine (List.filterMap_congr fun o mem => ?_).trans brings
    rw [(each o mem).2.1]; rfl

/-! ## What the starts need, from the run -/

/-- The packets that wait look the same after the arriving packet has ended. -/
theorem waits_seen {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor} {a : Raw} {marks : Mark}
    {s : RustTime.image.HostState} {left : StoreSpec.Map (StoreSpec.Entry RustTime.image.PacketDescriptor)}
    (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (live : project marks a ∈ before.pending)
    (kindA : a.kind = .RemoteArrival) (ends : StoreSpec.drop (packets x) a.payload.val false = .ok left) :
    ∀ o ∈ s.queue.contents, seesIn left o.val = seesIn (packets x) o.val := by
  obtain ⟨_, _, real, _, _, on, _⟩ := sync.valid
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have came : Arrives (project marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have gone := PacketEnd.ended (e := project marks a) real state on live came ends
  intro o waits
  have := (gone.moved o.val).resolve_right fun away => away m declared (held_queue declared kindM sync host waits)
  have := congrArg (Option.map Resident.seen) this
  simp only [Option.map_map] at this
  exact this

/-- **A host of the run has what the starts need**, before the call. -/
theorem supplied_start {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {good : SwitchArm.Kept → Prop} {course : Course} {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))}
    {n : RustTime.image.NodeDescriptor} {s : RustTime.image.HostState} {i : stage_index.HostStageSlot}
    (declared : descriptor n ∈ image.nodes) (kindN : (descriptor n).kind = .host)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length) (lone : OneSender net)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (still : Still net x)
    (host : (states x.hosts)[n.state_slot.val]? = some s) (index : (indices x.hosts)[n.state_slot.val]? = some i) :
    Supplied x n.id s i noCauses := by
  obtain ⟨_, _, real, _, _, _, _, issued, _⟩ := sync.valid
  have size : x.image.nodes.val.length = image.nodes.length :=
    (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) still.image).trans nodes
  refine ⟨real.whole, real.store, by rw [size]; exact small _ declared, still.sent.order, fun o waits home => ?_,
    at_host still.counted host, at_host still.unreleased host, at_host still.boarded host,
    ⟨keyed_none, fun is => at_host still.finds host (by rw [index]; exact is), fun one two flow => (lone.still still host host one two flow).2⟩⟩
  rw [size] at home ⊢
  by_contra not
  exact new_id declared kindN sync host home (Nat.not_lt.mp not) (issued.held _ declared _ (held_queue declared kindN sync host waits))

/-- **What the starts need stays** over the first part of a call. The packets that joined the queue are new. -/
theorem Supplied.moved {x x1 : Rust} {node : event.NodeId} {slot : Nat} {s s1 : image.HostState} {i i1 : stage_index.HostStageSlot}
    {causes causes1 : scalar.PendingCauses} (supplied : Supplied x node s i causes) (R : HostMoved x x1 slot s1 i1)
    (store : StoreProof.StoreInv StoreProof.payloadOf x1.packets) (sel : s1.roce_selective = s.roce_selective)
    (K : Keeps' s.roce_selective (boardOf x s i causes) (boardOf x1 s1 i1 causes1)) (agrees : Boarded s1.generators.val (scores s1.tcp_receivers)) (keyed : Keyed causes1)
    (sorted : TcpLedger.Ordered x1.tcp_sent_segments.entries)
    (older : ∀ o ∈ s1.queue.contents, o.val % x.image.nodes.val.length = node.val → o.val / x.image.nodes.val.length < s1.next_payload_seq.val) :
    Supplied x1 node s1 i1 causes1 where
  whole := R.others.1.trans supplied.whole
  store := store
  low := by rw [R.others.2.1]; exact supplied.low
  sorted := sorted
  older := by rw [R.others.2.1]; exact older
  counted := by rw [sel]; exact K.counted supplied.counted
  unreleased := K.unreleased supplied.unreleased
  agrees := agrees
  sound := supplied.sound.kept K keyed

/-! ## The protocol's side -/

/-- **The sending side of the host's row** is the one of the shipped host. -/
theorem port_in {x : Rust} {slot : Nat} {s : image.HostState} {marks : List stage_index.HostStageSlot} :
    portIn (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits marks x.tcp_sent_segments x.image slot s)) = TcpBurst.portOf (sends s) x s := by
  unfold portIn TcpBurst.portOf
  have seen : (s.queue.contents.map (·.val)).map (fun p => ((hostStorage sentBits).table x p).map Resident.seen) =
      (s.queue.contents.map (·.val)).map (seesIn (packets x)) := List.map_congr_left fun p _ => seesIn_table sentBits x p
  have boards : scores (erase s).tcp_receivers = scores s.tcp_receivers := scores_withoutOptions _
  simp only [decode, row, Row.queue, PortRow.waiting_one]
  rw [seen, boards]
  rfl

/-- **The new row of the host is the one of the plan.** `s1` is the host before the starts, `marks1` and `segs1` are the
    indices and the segments then. -/
theorem after_starts {y : Rust} {slot : Nat} {s1 : image.HostState} {i1 : stage_index.HostStageSlot}
    {c : Board} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {marks marks1 : List stage_index.HostStageSlot} {segs1 : Ledger} {net : image.SimulationImage}
    (mark : marks[slot]? = some { i1 with index := c.index }) (fixed : c.senders.val.map fixedOf = s1.generators.val.map fixedOf)
    (port : c.port = TcpBurst.portOf (sends s1) y (c.host s1 q last)) :
    let N := row sentBits marks y.tcp_sent_segments net slot (c.host s1 q last)
    let R1 := row sentBits marks1 segs1 net slot s1
    N.rest.records = R1.rest.records → N.rest.options = R1.rest.options → N.rest.bitmaps = R1.rest.bitmaps → N.rest = R1.rest.after i1 c := by
  intro N R1 records options bitmaps
  have flows : TcpTimeout.sends (c.host s1 q last) = TcpTimeout.sends s1 := sends_same fixed
  have segments : N.rest.segments = c.port.sent.entries := by
    rw [port]
    change y.tcp_sent_segments.entries.filter (fun e => TcpTimeout.sends (c.host s1 q last) e.1) = _
    rw [flows]; rfl
  have all : N.rest = ⟨erase (c.host s1 q last), marks[slot]?, N.rest.segments, net, N.rest.records, N.rest.options, N.rest.bitmaps⟩ := rfl
  have table : withoutOptions (rescored c.port.boards s1.tcp_receivers) = rescored c.port.boards (withoutOptions s1.tcp_receivers) :=
    withoutOptions_rescored _ _
  rw [all, mark, segments, records, options, bitmaps]
  unfold erase Board.host
  rw [table]
  rfl

end DispatchProof.HostArm
