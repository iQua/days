import Proof.Dispatch.TcpPlan
import Proof.Dispatch.TcpInside
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.HostChoice
import Proof.Tcp.Publish
import Proof.Dispatch.Queues

/-! # A TCP timeout in rows

`timeouts` is the plan of D1i's body `Queues` for this handler: a stale timeout
changes nothing, and a due one puts one packet into the queue, arms the timer and
wakes an idle transmitter. `moved` proves it on the shipped handler, and
`Timeouts.refines` says that it is the timeout of the TCP specification. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival TcpSend
open EventProof hiding Children
open Model (Seen Plan Plans emits Join)
open HostArm (Kept kindOf)
open TcpProof.Host (fires expired)

/-! ## One packet enters -/

/-- `installs` (`TcpJoins.lean`) for a plan of one packet, with the packet's exact
    place in the queue. -/
theorem installs_one {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children} {t : scalar.HostTables} {h : image.HostState}
    {p : image.PacketDescriptor} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = parent.target)
    (inv : Inv x.packets) (one : plan.packets.val = [p])
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ q ready pending seq rows,
      Sent x y t node.state_slot.val
        { h with queue := q, tx_ready_pending := pending, next_origin_seq := seq } ∧
      Inv y.packets ∧
      entries y = (entries x).put p.id.val ⟨p, some parent.key.time_ns.val, ⟨0, false⟩⟩ ∧
      entries x p.id.val = none ∧
      DrawsAll x y (drawing SPRAY [p]) ∧ Completion.Wrote [.sourced p] x y ∧
      q.contents = placed (fun i => StoreProof.storeView y.packets i.val) p parent.key.time_ns h.queue.contents ∧
      scalar.tcp.wake fifo q h.in_service h.tx_ready_pending = ok (ready, pending) ∧
      Batch parent h.next_origin_seq before rows seq out ∧
      rows.map Recorded.wire = emits parent h.next_origin_seq.val (issues parent plan.timer ready) ∧
      ∀ row ∈ rows, row.event.target = parent.target ∧ row.marked = false ∧
        (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout) := by
  obtain ⟨w, leave, last⟩ := installed run
  rw [one] at leave
  obtain ⟨z, send, rfl⟩ := leave
  obtain ⟨v, sprayer, w', enter, injects, wait, kept, books⟩ := segment send
  obtain ⟨absent, ⟨packets, rfl⟩, inv', after⟩ := entered inv enter
  obtain ⟨h0, q, at0, order, states, moved, set⟩ :=
    enqueued (x := { x with packets := packets, spray := sprayer }) whole table (reads_of inv') wait
  subst moved
  obtain rfl := Option.some.inj (at0.symm.trans hostAt)
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
  obtain ⟨h', ready, pending, seq, at', wake, send', states', rfl, set'⟩ :=
    issued (x := { x with
        packets := packets, hosts := retable x.hosts { t with states := states }, spray := sprayer, summary := summary
        observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
      (t := { t with states := states }) whole (tableOf_retable _ _) last
  have hostAt' : states.val[node.state_slot.val]? = some { h0 with queue := q } := by
    rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at0).1]
  obtain rfl := Option.some.inj (at'.symm.trans hostAt')
  obtain ⟨rows, batch, wires, all⟩ := issued_rows owner send'
  refine ⟨q, ready, pending, seq, rows, ⟨packets, states', sprayer, ⟨summary, observed, departures, mechanism, by simp only [retable_retable]⟩, ?_⟩,
    inv', after, absent, (injects.before (x := x) rfl rfl).after rfl rfl, books.frame rfl rfl, order, wake, batch, wires, all⟩
  rw [set', set, List.set_set]

/-! ## The plan -/

/-- The transmitter's first packet, if the timeout wakes it. -/
def wakes (busy : List Nat) (wake : Bool) (queue : List Nat) : Option Nat :=
  if busy.isEmpty && !wake then queue.head? else none

/-- **What a TCP timeout does to one host.** -/
inductive Timeouts (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event) :
    Plan Kept → Prop
  /-- No armed timer of this host is due. -/
  | stale {gs} (none : scalar.tcp.expire input.privateState.rest.state.generators.deref_mut.1 a.target a = ok (none, gs)) :
      Timeouts input a
        { rest := input.privateState.rest, wake := input.privateState.wake, waiting := input.privateState.waiting
          join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [] }
  | due {hit gs choice i position g g' nodes plan o} {ready : Option event.PayloadId}
      (resends : Resends input.privateState.rest a.target a hit gs choice i position g g' nodes plan o)
      (wakes : ready.map (·.val) = wakes input.committedService input.privateState.wake
        (input.serviceQueue.insertIdx (spot o.packet a.key.time_ns input.privateState.waiting) o.packet.id.val)) :
      Timeouts input a
        { rest := o.rest input.privateState.rest
          wake := input.privateState.wake || ready.isSome
          waiting := input.privateState.waiting.insertIdx (spot o.packet a.key.time_ns input.privateState.waiting)
            (some (some a.key.time_ns.val, { o.packet with ecn_marked := false }))
          join := ⟨false, [o.packet.id.val], [], [],
            input.serviceQueue.insertIdx (spot o.packet a.key.time_ns input.privateState.waiting) o.packet.id.val⟩
          ops := issues a o.timer ready }

/-- The wake of a timeout is due at once. -/
theorem Timeouts.due_now {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event} {plan : Plan Kept}
    (T : Timeouts input a plan) : ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
  cases T with
  | stale => intro o inside; cases inside
  | due => exact issues_due

def timeouts : Plans (SwitchArm.Role Kept)
  | .host, input, a, plan => Timeouts input a plan
  | .switch, _, _, _ => False

theorem timeouts_unique {k input a} {plan plan' : Plan (SwitchArm.Role Kept k)}
    (one : timeouts k input a plan) (two : timeouts k input a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    change Timeouts input a plan at one
    change Timeouts input a plan' at two
    cases one with
    | stale none =>
      cases two with
      | stale _ => rfl
      | due R _ => have := same (none.symm.trans R.expires); simp at this
    | due R w =>
      cases two with
      | stale none => have := same (none.symm.trans R.expires); simp at this
      | due R' w' =>
        obtain rfl := R.unique R'
        have : _ = _ := w.trans w'.symm
        have := Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) this
        subst this
        rfl

/-! ## The call in rows -/

/-- The packets of a plan are data without a CE bit. -/
theorem planned_data {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c a : U64}
    {r : TcpProof.Host.Retry} {enable : Bool} {ps : TcpProof.Host.Packets}
    (batch : TcpProof.Host.BatchResult x s cursor count r enable t c a ps) :
    ∀ p ∈ ps.val, p.ecn_marked = false ∧ ∃ header, p.kind = .TcpData header := by
  intro p mem
  obtain ⟨i, at', rfl⟩ := List.getElem_of_mem mem
  have lt : i < (TcpProof.Host.batch x s r enable cursor).length := batch.data.length_eq ▸ at'
  obtain ⟨one, unmarked⟩ := (List.forall₂_iff_get.mp batch.data).2 i at' lt
  refine ⟨unmarked, ?_⟩
  change TcpProof.Host.carries ps.val[i] = _ at one
  unfold TcpProof.Host.carries at one
  split at one
  · exact ⟨_, by assumption⟩
  · cases one

/-- What the state gives for a due timeout at host `h`. One host per flow and one
    generator per flow come from validation. -/
structure Ready (x : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables)
    (h : image.HostState) : Prop where
  good : ∀ g ∈ h.generators.val, TcpProof.Host.Good g
  declared : node.id.val < x.image.nodes.val.length
  /-- The flow has one sender here. -/
  single : ∀ (position q : Usize) g k, h.generators.val[position.val]? = some g →
    Finds t node.state_slot.val g.flow q → h.generators.val[q.val]? = some k → q = position
  /-- No other host sends the flow. -/
  sole : ∀ g ∈ h.generators.val, ∀ (j : Nat) h', t.states.val[j]? = some h' → j ≠ node.state_slot.val →
    ∀ g' ∈ h'.generators.val, g'.flow ≠ g.flow
  /-- An id that was never given out has no HPCC record. -/
  unused : ∀ id, id % x.image.nodes.val.length = node.id.val → h.next_payload_seq.val ≤ id / x.image.nodes.val.length →
    SwitchArm.recordIn (HostArm.recordsOf h.pfc) id = none

/-- A sender whose timer is due has data in flight, by what the run says of it. -/
theorem flying_of {sel : Option roce_selective.HostSelectiveRoceState} {a : event.Event} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (due : fires a g = true) :
    Flying s g := by
  obtain ⟨T, _⟩ := (TcpCounts.counted_tcp kind).mp counted
  refine ⟨T.sent, ?_⟩
  cases armed : s.active_timer with
  | none => unfold fires at due; rw [kind] at due; simp [armed] at due
  | some timer => exact (T.timer timer armed).1

/-- A sender with a due timer is not done. -/
theorem busy_of {sel : Option roce_selective.HostSelectiveRoceState} {a : event.Event} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (due : fires a g = true) :
    ¬HostArm.Idle g := fun idle => by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind).mp counted
  have := T.within
  have := done idle
  cases armed : s.active_timer with
  | none => unfold fires at due; rw [kind] at due; simp [armed] at due
  | some timer => have := (T.timer timer armed).1; omega

/-- A timeout keeps the kind of the controller. -/
theorem mode_timeout {c c' : tcp.TcpCongestionControl} {flight high : Nat}
    (same : TcpProof.controlOf c' = (TcpProof.controlOf c).timeout flight high) :
    TcpProof.mode c' = TcpProof.mode c := by
  cases c <;> cases c' <;> first | rfl | cases same

/-- A sender that lost its timer keeps what the run says of it. -/
theorem expired_counted {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} {c : tcp.TcpCongestionControl} {rto : U64} {e : image.TcpTimerState}
    (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (armed : s.active_timer = some e)
    (back : rto.val = TcpSpec.backoff e.rto_ns.val) (valid : TcpProof.Host.Valid (expired s c rto))
    (mode : TcpProof.mode c = TcpProof.mode s.control) :
    HostArm.Counted sel { g with kind := .Tcp (expired s c rto) } ∧
      HostArm.fixedOf { g with kind := .Tcp (expired s c rto) } = HostArm.fixedOf g := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind).mp counted
  refine ⟨(TcpCounts.counted_tcp (g := { g with kind := .Tcp (expired s c rto) }) (t := expired s c rto) rfl).mpr
    ⟨⟨T.within, T.sent, T.flight, ?_, fun timer at' => by simp [expired] at at', valid⟩, done⟩,
    by unfold HostArm.fixedOf; simp only [kind, expired, mode]⟩
  have some' := (T.timer e armed).2
  change 0 < rto.val
  rw [back]; unfold TcpSpec.backoff TcpSpec.maxRto; omega

/-- **A timeout, in rows.** `h2` is the host after the call. `ps` is the repeated
    segment of a due timeout, and empty for a stale one. -/
structure Moved (SPRAY : Bool) (sentBits : Model.SentBits) (x y : Rust) (node : image.NodeDescriptor) (a : event.Event)
    (t : scalar.HostTables) (h h2 : image.HostState) (ps : List image.PacketDescriptor) (plan : Plan Kept)
    (blank out : Children) : Prop where
  hosts : HostArm.hosts sentBits y = (HostArm.hosts sentBits x).set node.state_slot.val
    (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2)
  states : HostArm.states y.hosts = (HostArm.states x.hosts).set node.state_slot.val h2
  same : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers = x.superseded_timers
  /-- With spraying each new packet gets its path. -/
  injects : DrawsAll x y (drawing SPRAY ps)
  /-- The repeated segment is injected once more, and nothing else is recorded. -/
  books : Completion.Wrote (ps.map .sourced) x y
  tables : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders
  port : h2.in_service = h.in_service ∧ h2.departed_packets = h.departed_packets ∧ h2.pfc = h.pfc
  store : Inv y.packets
  distinct : (ps.map (·.id.val)).Nodup
  absent : ∀ p ∈ ps, entries x p.id.val = none
  enters : ∀ p ∈ ps, entries y p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩
  kept : ∀ q, q ∉ ps.map (·.id.val) → entries y q = entries x q
  data : ∀ p ∈ ps, p.ecn_marked = false ∧ kindOf p.kind = .data ∧ sends h p.flow = true
  numbered : ∀ p ∈ ps, p.id.val % x.image.nodes.val.length = node.id.val ∧
    h.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
    p.id.val / x.image.nodes.val.length < h2.next_payload_seq.val
  grows : h.next_payload_seq.val ≤ h2.next_payload_seq.val
  join : plan.join = ⟨false, ps.map (·.id.val), [], [], h2.queue.contents.map (·.val)⟩
  order : (h2.queue.contents.map (·.val)).Perm (h.queue.contents.map (·.val) ++ ps.map (·.id.val))
  does : Timeouts (Model.decode (R := SwitchArm.Role Kept) (k := .host) (fun q => (entries x q).map SwitchArm.resident)
    (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)) a plan
  /-- The senders keep what the run says of them. -/
  renewed : HostArm.Renewed (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h).rest
    (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2).rest
  flag : y.has_selective_roce = x.has_selective_roce
  form : HostArm.tabled y.hosts = HostArm.tabled x.hosts
  logs : TcpLedger.Logs h x.tcp_sent_segments y.tcp_sent_segments ps
  adds : TcpLedger.Adds x.tcp_sent_segments y.tcp_sent_segments ps
  wake : h2.tx_ready_pending = plan.wake
  rest : (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2).rest = plan.rest
  waiting : plan.waiting = plan.join.queue.map fun q => ((entries y q).map SwitchArm.resident).map Model.Resident.seen
  sent : ∃ rows, Batch a h.next_origin_seq blank rows h2.next_origin_seq out ∧
    rows.map Recorded.wire = emits a h.next_origin_seq.val plan.ops ∧
    ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout)

/-- What a stored packet shows, on both sides. -/
theorem shows_seen (x : Rust) (p : event.PayloadId) :
    (StoreProof.storeView x.packets p.val).map shows =
      ((entries x p.val).map SwitchArm.resident).map Model.Resident.seen := by
  simp only [entries, StoreProof.specOf, Option.map_map]
  cases StoreProof.storeView x.packets p.val <;> rfl

theorem Due.moved {SPRAY : Bool} {sentBits : Model.SentBits} {x w y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    {hit : TcpProof.Host.Hit} {plan : scalar.TcpSendPlan} {blank out : Children}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (inv : Inv x.packets)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target)
    (R : Ready x node a t h) (D : Due x w node a t h position g g' hit plan)
    (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (old : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val)
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY w node a plan blank = ok (.Ok (), y, out)) :
    ∃ h2 p plan, Moved SPRAY sentBits x y node a t h h2 [p] plan blank out := by
  have member := List.mem_of_getElem? D.sender
  obtain ⟨s, h', kind, flow, P, choice, nodes, g2, S⟩ := D.repeats whole hostAt (fun q k => R.single position q g k D.sender)
    (fun s kind => flying_of (counted g member) kind D.due)
  obtain ⟨p, one⟩ := List.length_eq_one_iff.mp P.one
  obtain ⟨i, resends⟩ := D.resends (sentBits := sentBits) flow P S sorted one
  obtain ⟨states, transitions, sent, eqW, set⟩ := P.state
  have fits := (List.getElem?_eq_some_iff.mp hostAt).1
  subst eqW
  have adds := TcpLedger.recorded_adds P.noted
  rw [show plan.packets.deref.val = plan.packets.val from by simp [alloc.vec.Vec.deref]] at adds
  let mid : Rust := { x with
    hosts := retable x.hosts { t with states := states }, tcp_transitions := transitions, tcp_sent_segments := sent }
  obtain ⟨q, ready, pending, seq, rows, ⟨packets, states', sprayer, ⟨summary, observed, departures, mechanism, eqY⟩, set'⟩,
      inv', after, absent, injects, books, order, wake, batch, wires, all⟩ :=
    installs_one (x := mid) (t := { t with states := states }) (h := h') whole (tableOf_retable _ _)
      (by change states.val[_]? = _; rw [set, List.getElem?_set_self fits]) owner inv one run
  have after : entries y = (entries x).put p.id.val ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ := after
  have absent : entries x p.id.val = none := absent
  have hostsY : y.hosts = retable x.hosts { t with states := states' } := by rw [eqY]; exact retable_retable ..
  have tablesY : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders := by
    rw [eqY]; exact ⟨rfl, rfl⟩
  have sameY : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers = x.superseded_timers := by rw [eqY]; exact ⟨rfl, rfl, rfl, rfl⟩
  have injects : DrawsAll x y (drawing SPRAY [p]) := injects.before rfl rfl
  have ledgerY : y.tcp_sent_segments = sent := by rw [eqY]
  have flagY : y.has_selective_roce = x.has_selective_roce := by rw [eqY]
  clear eqY run
  obtain ⟨c, rto, u, timer, nodes', emitted, sourced, n, _, _, count, _, planned, _, _, _, _, generators, eq⟩ := P.step
  have inside : p ∈ plan.packets.val := by rw [one]; exact List.mem_singleton_self p
  have small : node.id.val < x.image.nodes.val.length := R.declared
  have named := (numbered planned (by change node.id.val < nodes'.val; omega)).2 p.id.val
    (List.mem_map_of_mem inside)
  change p.id.val % nodes'.val = node.id.val ∧ h.next_payload_seq.val ≤ p.id.val / nodes'.val ∧
    p.id.val / nodes'.val < h'.next_payload_seq.val at named
  rw [count] at named
  obtain ⟨aside, sortedY⟩ := P.aside sorted
  have logs : TcpLedger.Logs h x.tcp_sent_segments sent plan.packets.val := by
    intro within
    obtain ⟨s0, e, c0, rto0, kind0, armed, _, _, _, eqG, back, control, valid⟩ := D.shrinks.effect
    obtain ⟨one', same'⟩ := expired_counted (c := c0) (counted g member) kind0 armed back valid (mode_timeout control)
    rw [← eqG] at one' same'
    obtain ⟨t1, kind1, total1⟩ := TcpCounts.same_total same' kind0
    have old := within position.val g s0 D.sender kind0
    have new := TcpCounts.plans (l := x.tcp_sent_segments) (flow := g.flow) one' kind1 (total1 ▸ old) (flow ▸ S.chooses)
      S.prepares
    rw [total1] at new
    exact .inr ⟨position.val, g, s0, D.sender, kind0, aside, sortedY,
      TcpLedger.recorded_within old (fun p mem => new p (by simpa [alloc.vec.Vec.deref] using mem)) P.noted,
      fun p mem => ⟨TcpLedger.planned_flow planned p mem, new p mem,
        busy_of (counted g member) kind0 D.due⟩⟩
  have data := planned_data planned p inside
  have queue : h'.queue = h.queue := by rw [eq]
  have busy : h'.in_service = h.in_service := by rw [eq]
  have woken : h'.tx_ready_pending = h.tx_ready_pending := by rw [eq]
  have selective : h'.roce_selective = h.roce_selective := by rw [eq]
  have receivers : HostArm.receiversOf h' = HostArm.receiversOf h := by rw [eq]; rfl
  have stages : h'.stages = h.stages := by rw [eq]
  have port : h'.pfc = h.pfc := by rw [eq]
  have cursor : h'.next_origin_seq = h.next_origin_seq := by rw [eq]
  have link : h'.pfc = h.pfc := by rw [eq]
  have gone : h'.departed_packets = h.departed_packets := by rw [eq]
  rw [queue] at order
  rw [busy, woken] at wake
  rw [cursor] at batch wires
  -- The new id has no HPCC record, so the queue shows the same records.
  have perm : (q.contents.map (·.val)).Perm (h.queue.contents.map (·.val) ++ [p.id.val]) := by
    refine (List.Perm.map _ (order ▸ placed_perm _ _ _ _)).trans ?_
    exact (List.perm_append_singleton _ _).symm
  have records : SwitchArm.shown (q.contents.map (·.val)) (HostArm.recordsOf h'.pfc) =
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc) := by
    rw [link]
    funext o
    unfold SwitchArm.shown
    by_cases was : o ∈ h.queue.contents.map (·.val)
    · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
    · rw [ite_eq_right was]
      split
      · rename_i now
        obtain rfl := List.mem_singleton.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
        exact R.unused _ named.1 named.2.1
      · rfl
  have rest := P.rest (sentBits := sentBits) (y := y) (p := p) D.sender ⟨q, pending, seq, rfl⟩ records
  clear eq P
  -- The place of the new packet, from what the waiting packets show.
  have away : ∀ o ∈ h.queue.contents, o.val ≠ p.id.val := by
    intro o mem same'
    have := old o mem (by rw [same']; exact named.1)
    rw [same'] at this; omega
  have stay : ∀ o ∈ h.queue.contents, entries y o.val = entries x o.val := fun o mem => by
    rw [after]; simp [StoreSpec.Map.put, away o mem]
  have look : h.queue.contents.map (fun o => (StoreProof.storeView y.packets o.val).map shows) =
      (h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen := by
    rw [List.map_map]
    exact List.map_congr_left fun o mem => by rw [shows_seen]; simp only [Function.comp, stay o mem]
  have here : ((entries y p.id.val).map SwitchArm.resident).map Model.Resident.seen =
      some (some a.key.time_ns.val, { p with ecn_marked := false }) := by
    rw [after]; simp [StoreSpec.Map.put, SwitchArm.resident, Model.Resident.seen]
  have most := place_le (fun i => StoreProof.storeView y.packets i.val) p a.key.time_ns h.queue.contents
  unfold placed at order
  rw [place_spot, look] at order most
  generalize shown : ((h.queue.contents.map (·.val)).map fun o =>
    ((entries x o).map SwitchArm.resident).map Model.Resident.seen) = waits at order most look
  have contents : q.contents.map (·.val) =
      (h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns waits) p.id.val := by
    rw [order, List.map_insertIdx]
  have peek : fifo.head q = ok q.contents.head? := TcpSend.head_read q
  have woke := same (wake.symm.trans (TcpProof.Host.wake fifo q h.in_service h.tx_ready_pending _ peek))
  simp only [Prod.mk.injEq] at woke
  obtain ⟨readyIs, pendingIs⟩ := woke
  let h2 : image.HostState := { h' with queue := q, tx_ready_pending := pending, next_origin_seq := seq }
  have tableY : states'.val = t.states.val.set node.state_slot.val h2 := by
    rw [set']; change states.val.set _ _ = _; rw [set, List.set_set]
  refine ⟨h2, p, _,
    { hosts := ?_, states := by rw [hostsY, states_retable, table_states table]; exact tableY, same := sameY, injects := injects, books := books.frame rfl rfl, tables := tablesY
      port := ⟨busy, gone, link⟩, store := inv', distinct := by simp
      absent := by simpa using absent
      enters := by rw [after]; simp [StoreSpec.Map.put]
      kept := fun o away => by rw [after]; simp only [List.map_cons, List.map_nil, List.mem_singleton] at away; simp [StoreSpec.Map.put, away]
      data := by
        obtain ⟨unmarked, header, kindP⟩ := data
        simp only [List.mem_singleton, forall_eq, kindP, unmarked]
        exact ⟨trivial, rfl, List.any_eq_true.mpr ⟨g, member, by simp [TcpLedger.planned_flow planned p inside]⟩⟩
      numbered := by simpa using named, grows := by change _ ≤ h'.next_payload_seq.val; omega, join := ?_, order := ?_
      does := .due (o := ⟨h'.generators, h'.next_payload_seq, h'.sourced_packets, TcpLedger.slice (sends h) sent, p,
        plan.timer⟩) (ready := ready) (owner ▸ resends) ?_
      renewed := ?_, flag := flagY, form := by rw [hostsY]; exact tabled_retable table, logs := by rw [ledgerY, ← one]; exact logs
      adds := by rw [ledgerY, ← one]; exact adds
      wake := ?_, rest := ?_, waiting := ?_, sent := ⟨rows, batch, wires, all⟩ }⟩
  · -- The other hosts do not send the flow, so they keep their rows.
    unfold HostArm.hosts
    rw [hostsY, states_retable, indices_retable, table_states table, table_indices table, ledgerY, sameY.2.1]
    simp only [tableY]
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases at' : node.state_slot.val = j
    · subst at'; simp [fits]
    · simp only [at', ite_false]
      cases other : t.states.val[j]? with
      | none => rfl
      | some h0 =>
        exact congrArg some (TcpLedger.row_kept aside (R.sole g member j h0 other (Ne.symm at')) _ _ _)
  · change _ = (⟨false, [p.id.val], [], [], q.contents.map (·.val)⟩ : Join)
    rw [contents, ← shown]; rfl
  · change (q.contents.map (·.val)).Perm _
    rw [contents]
    exact (List.perm_insertIdx _ _ (by simpa using most)).trans (List.perm_append_singleton _ _).symm
  · change ready.map (·.val) = wakes (h.in_service.map (·.val)).toList h.tx_ready_pending
      ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns _) p.id.val)
    change ready.map (·.val) = wakes _ _ ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns
      ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen)) p.id.val)
    rw [shown, ← contents, readyIs]
    unfold wakes TcpProof.Host.ready
    cases h.in_service <;> cases h.tx_ready_pending <;> simp [List.head?_map]
  · -- The sender keeps its counters, its size and its MSS. No sender that is done has a timer.
    obtain ⟨s0, e, c0, rto0, kind0, armed, _, _, _, eqG, back, control, valid⟩ := D.shrinks.effect
    obtain ⟨one', same'⟩ := expired_counted (c := c0) (counted g member) kind0 armed back valid (mode_timeout control)
    rw [← eqG] at one' same'
    obtain ⟨two, same''⟩ := TcpCounts.prepared one' S.prepares
    have wrote : h'.generators.val = h.generators.val.set position.val g2 := by rw [S.stores, List.set_set]
    refine .sends (fun i g0 at' idle => ?_) (fun _ k inside => ?_) ?_ ?_ rfl ?_
      (fun i g0 g1 at' now ⟨t, kind⟩ => ?_)
      (.still (by change h'.generators.val.map HostArm.standing = h.generators.val.map HostArm.standing
                  rw [wrote]; exact HostArm.set_view D.sender _ (HostArm.standing_plain (same''.trans same') (by unfold HostArm.grid; rw [kind0])))
        (by change HostArm.waitingOf (HostArm.unrecorded h'.pfc) = HostArm.waitingOf (HostArm.unrecorded h.pfc); rw [port])
        fun n round => by change HostArm.turnsOf n (HostArm.unrecorded h'.pfc) = true; rw [port]; exact round) (.of stages) (.still (congrArg (·.val) stages) rfl)
    · have ne : position.val ≠ i := by
        rintro rfl
        obtain rfl := Option.some.inj (D.sender.symm.trans at')
        obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind0).mp (counted _ member)
        exact absurd ((T.timer e armed).1) (Nat.not_lt.mpr (T.within.trans (done idle)))
      refine ⟨g0, ?_, rfl, idle⟩
      change h'.generators.val[i]? = _
      rw [wrote, List.getElem?_set_ne ne]; exact at'
    · change HostArm.Counted h'.roce_selective k
      rw [selective]
      have inside : k ∈ h'.generators.val := inside
      rw [wrote] at inside
      rcases List.mem_or_eq_of_mem_set inside with old' | rfl
      · exact counted k old'
      · exact two
    · change h'.generators.val.map HostArm.fixedOf = h.generators.val.map HostArm.fixedOf
      rw [wrote]; exact HostArm.set_view D.sender _ (same''.trans same')
    · exact congrArg HostArm.recorded selective
    · exact receivers
    · change h'.generators.val[i]? = _ at now
      rw [wrote] at now
      by_cases here : position.val = i
      · subst here
        obtain rfl := Option.some.inj (D.sender.symm.trans at')
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp D.sender).1] at now
        obtain rfl := Option.some.inj now
        refine ⟨fun unsent => ?_, fun grows old => ?_⟩
        · obtain ⟨T, _⟩ := (TcpCounts.counted_tcp kind0).mp (counted _ member)
          have := (T.timer e armed).1
          have := unsent.2 _ kind0
          omega
        · obtain ⟨old', over⟩ := TcpIssued.lapsed D.shrinks old
          obtain ⟨t', kind'⟩ : ∃ t, g'.kind = .Tcp t := ⟨_, by rw [eqG]⟩
          have := TcpIssued.planned (x := { node := node.id, nodes := nodes, flow := hit.1, now := a.key.time_ns })
            (by change node.id.val < nodes.val; rw [S.counts]; exact small) kind' (TcpIssued.unreserved over) grows
            (by change HostArm.IdsIssued nodes.val _ _; rw [S.counts]; exact old') S.prepares
          change HostArm.IdsIssued nodes.val _ _ at this
          rw [S.counts] at this; exact this
      · rw [List.getElem?_set_ne here] at now
        obtain rfl := Option.some.inj (at'.symm.trans now)
        exact .same
  · exact pendingIs.trans (by rw [readyIs]; rfl)
  · rw [ledgerY, sameY.2.1]; exact rest
  · change List.insertIdx ((h.queue.contents.map (·.val)).map fun o =>
        ((entries x o).map SwitchArm.resident).map Model.Resident.seen) (spot p a.key.time_ns
      ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen)) _ =
      ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns
        ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen))
        p.id.val).map _
    rw [List.map_insertIdx, here]
    congr 1
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun o mem => by simp only [Function.comp, stay o mem]

/-- **`host_tcp_timeout` in rows.** -/
theorem moved {sentBits : Model.SentBits} {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {blank out : Children}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (inv : Inv x.packets)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target) (R : Ready x node a t h)
    (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (old : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val)
    (run : scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ h2 ps plan, Moved SPRAY sentBits x y node a t h h2 ps plan blank out := by
  obtain ⟨h0, at', stale | ⟨w, position, g, g', hit, plan, due, install⟩⟩ :=
    split whole table (fun h0 at' => by obtain rfl := Option.some.inj (hostAt.symm.trans at'); exact R.good) run
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    obtain ⟨none, rfl, rfl⟩ := stale
    have fits := (List.getElem?_eq_some_iff.mp hostAt)
    have here : (HostArm.hosts sentBits y)[node.state_slot.val]? =
        some (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h) := by
      simp only [HostArm.hosts, List.getElem?_mapIdx, table_states table, table_indices table, hostAt, Option.map_some]
    obtain ⟨r, gs', ran, first⟩ := TcpProof.Host.expire h.generators.deref_mut.1 a.target a (fun g mem => R.good g mem)
    cases r with
    | some hit =>
      obtain ⟨j, g, _, _, at'', fire, _⟩ := first
      rw [none g (List.mem_of_getElem? at'')] at fire; cases fire
    | none =>
    refine ⟨h, [], _,
      { hosts := ?_, states := ?_, same := ⟨rfl, rfl, rfl, rfl⟩, injects := by rw [drawing_nil]; exact ⟨rfl, rfl⟩, books := .refl _, tables := ⟨rfl, rfl⟩, port := ⟨rfl, rfl, rfl⟩
        store := inv, distinct := by simp, absent := by simp, enters := by simp, kept := fun _ _ => rfl
        data := by simp, numbered := by simp, grows := Nat.le_refl _, join := rfl, order := by simp
        does := .stale ran, renewed := .sends (fun _ g at' idle => ⟨g, at', rfl, idle⟩) id rfl rfl rfl rfl .same (.still rfl rfl fun _ round => round), flag := rfl, form := rfl, logs := fun _ => .inl ⟨rfl, rfl⟩, adds := .refl _ _, wake := rfl, rest := rfl, waiting := rfl
        sent := ⟨[], .nil .., rfl, by simp⟩ }⟩
    · obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
      exact ((congrArg _ eq.symm).trans (List.set_getElem_self inside)).symm
    · rw [table_states table]
      exact ((congrArg _ fits.2.symm).trans (List.set_getElem_self fits.1)).symm
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    obtain ⟨h2, p, plan, M⟩ := due.moved (sentBits := sentBits) whole table inv hostAt owner R counted sorted old install
    exact ⟨h2, [p], plan, M⟩

/-! ## What the plan means -/

/-- **A TCP timeout is the timeout of the specification.** If no timer of the host is
    due, nothing changes. Otherwise the first sender whose timer is due takes its
    timeout: it doubles its timer, shrinks its window by its own controller, sends
    its oldest unacknowledged segment again, opens no new window, and arms the timer.
    `flying` and `lone` are facts about the host's state. -/
theorem Timeouts.refines {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event}
    {plan : Plan Kept} (does : Timeouts input a plan)
    (good : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.Good g)
    (flying : ∀ g ∈ input.privateState.rest.state.generators.val, fires a g = true → ∀ s, g.kind = .Tcp s → Flying s g)
    (lone : ∀ (position q : Usize) g i, input.privateState.rest.state.generators.val[position.val]? = some g →
      input.privateState.rest.index = some i →
      stage_index.HostStageIndex.first_generator i.index g.flow = ok (some q, i.index) →
      q.val < input.privateState.rest.state.generators.val.length → q = position) :
    ((∀ g ∈ input.privateState.rest.state.generators.val, fires a g = false) ∧
      plan.rest = input.privateState.rest ∧ plan.join.queue = input.serviceQueue ∧ plan.ops = []) ∨
    ∃ (position : Usize) (g : image.FlowGeneratorState) (s : image.TcpGenerator) (c : tcp.TcpCongestionControl)
      (rto : U64) (u : TcpProof.Host.Sender) (timer : image.TcpTimerState) (nodes emitted n : U64)
      (ps : TcpProof.Host.Packets) (p : image.PacketDescriptor) (ready : Option event.PayloadId),
      (∀ j < position.val, ∀ g', input.privateState.rest.state.generators.val[j]? = some g' → fires a g' = false) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧ fires a g = true ∧ g.kind = .Tcp s ∧
      (∃ e, s.active_timer = some e ∧ rto.val = TcpSpec.backoff e.rto_ns.val) ∧
      TcpProof.controlOf c = (TcpProof.controlOf s.control).timeout s.bytes_in_flight.val s.next_sequence.val ∧
      nodes.val = input.privateState.rest.net.nodes.val.length ∧
      TcpProof.Host.BatchResult ⟨a.target, nodes, g.flow, a.key.time_ns⟩ (TcpProof.Host.expired s c rto)
        input.privateState.rest.state.next_payload_seq g.packets_emitted (some (s.highest_ack, n)) false u
        plan.rest.state.next_payload_seq emitted ps ∧
      ps.val = [p] ∧ plan.join.fresh = [p.id.val] ∧
      some (TcpProof.Host.clock timer) = TcpProof.Host.install ⟨a.target, nodes, g.flow, a.key.time_ns⟩ u false ∧
      plan.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val
        (TcpProof.Host.planned { g with kind := .Tcp (TcpProof.Host.expired s c rto) }
          (TcpProof.Host.armed u (some timer)) emitted false) ∧
      plan.ops = issues a (some timer) ready := by
  cases does with
  | stale none =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a (fun g mem => good g mem)
    have eq := same (none.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨_, skipped⟩ := first
    refine .inl ⟨fun g mem => ?_, rfl, rfl, rfl⟩
    obtain ⟨j, fits, rfl⟩ := List.getElem_of_mem mem
    exact skipped j fits _ (List.getElem?_eq_getElem fits)
  | @due hit gs choice i q g1 g2 nodes plan o ready R _ =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a (fun g mem => good g mem)
    have eq := same (R.expires.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨position, g, g', skipped, sender, due, shrinks, rfl⟩ := first
    have sender : input.privateState.rest.state.generators.val[position.val]? = some g := sender
    obtain ⟨s, e, c, rto, kind, armedE, _, _, rfl, rfl, back, control, valid⟩ := shrinks.effect
    have A := flying g (List.mem_of_getElem? sender) due s kind
    obtain rfl : q = position := lone position q g i sender R.index R.finds (by
      have := (List.getElem?_eq_some_iff.mp R.sender).1
      rwa [Slice.set_val_eq, List.length_set] at this)
    obtain ⟨n, rfl⟩ := chosen R.chooses
    have values : (input.privateState.rest.state.generators.deref_mut.1.set q
        { g with kind := .Tcp (expired s c rto) }).val =
          input.privateState.rest.state.generators.val.set q.val { g with kind := .Tcp (expired s c rto) } := by
      simp only [alloc.vec.Vec.deref_mut]; exact Slice.set_val_eq _ _ _
    have at' := R.sender
    obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1).symm.trans
      ((congrArg (·[q.val]?) values.symm).trans at'))
    have one : TcpProof.Host.attempts (expired s c rto) (some (s.highest_ack, n)) false = 1 := by
      simp [TcpProof.Host.attempts, TcpProof.Host.chosen]
    have bound := g.packets_emitted.hBounds
    have inside : s.highest_ack.val < s.total_bytes.val := Nat.lt_of_lt_of_le A.unacked valid.sent
    have some' : 0 < s.bytes_in_flight.val := by
      rw [show s.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val from valid.flight]
      exact Nat.sub_pos_of_lt A.unacked
    have room := roomy (s := expired s c rto) rfl inside rfl some' R.prepares
    obtain ⟨u, tm, cursor, emitted, src, ps, ran, batch, timer, _, _, _⟩ := TcpProof.Host.prepare
      ⟨a.target, nodes, g.flow, a.key.time_ns⟩ { g with kind := .Tcp (expired s c rto) } (expired s c rto)
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets
      (some (s.highest_ack, n)) false false rfl A.bytes valid
      (fun p mem => by obtain rfl := Option.some.inj mem; exact ⟨rfl, A.unacked⟩)
      (by rw [one]; exact ⟨room.counter, fun i less => by
        obtain rfl : i = 0 := by omega
        rw [Nat.add_zero]; exact room.id⟩)
      (by rw [one]; scalar_tac)
      (by simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.length_nil, TcpProof.Host.word,
            TcpStream.word]; scalar_tac)
      (by rw [one]; exact room.total) (fun _ => room.generation)
      (fun _ => room.time)
    have eq := same (R.prepares.symm.trans ran)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, next, _⟩ := eq
    obtain ⟨timer', rfl⟩ : ∃ timer, tm = some timer := by
      have can : TcpProof.Host.CanArm u false := (TcpProof.Host.need batch).mpr ⟨rfl, rfl, by
        simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.sum_nil, Nat.add_zero]
        exact A.unacked⟩
      have := (TcpProof.Host.installs_iff ⟨a.target, nodes, g.flow, a.key.time_ns⟩ u false).mpr can
      rw [← timer] at this
      cases tm with
      | none => simp at this
      | some clock => exact ⟨clock, rfl⟩
    refine .inr ⟨q, g, s, c, rto, u, timer', nodes, emitted, n, ps, o.packet, ready, skipped, sender, due, kind,
      ⟨e, armedE, back⟩, control, R.counts, ?_, R.one, rfl, timer, ?_, ?_⟩
    · change TcpProof.Host.BatchResult _ _ _ _ _ _ u o.next emitted ps
      rw [next]; exact batch
    · change o.generators.val = _
      refine R.stores.trans ?_
      refine (congrArg (fun l : List image.FlowGeneratorState => l.set q.val _) values).trans ?_
      exact List.set_set ..
    · change issues a o.timer ready = _
      rw [← R.timer]

end DispatchProof.TcpTimeout
