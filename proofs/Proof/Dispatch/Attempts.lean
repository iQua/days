import Proof.Dispatch.HostBorrow
import Proof.Dispatch.Inbound
import Proof.Dispatch.Line
import Proof.Dispatch.TcpMade
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.TcpRows
import Proof.Dispatch.AnswerCase

/-! # A TCP sender's plan, from the shipped calls to the host's row

`prepare_tcp_attempts` lets a sender plan its next segments, and `install_tcp_attempts` puts
them into the host's queue, arms the timer and wakes an idle transmitter. `attempted` says
what the two calls do, for every form of the host store. All of it follows from their success:
an insertion into the packet store that returned had room. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick (Inv placed)

/-- The search for a sender changes nothing of the index. -/
theorem first_same {index index1 : stage_index.HostStageIndex} {flow : event.FlowId} {o : Option Usize}
    (run : stage_index.HostStageIndex.first_generator index flow = ok (o, index1)) : index1 = index := by
  unfold stage_index.HostStageIndex.first_generator at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, note, run⟩ := bound run
  cases same note
  cases same run; rfl
open TcpSend (Leave Enter ledger fifo issues head_read)

/-- `y` is `x` after packets left: one host row, the packet store and the sprayer changed, and the
    observations. -/
structure Left' (x y : Rust) (slot : Nat) (h : image.HostState) : Prop where
  whole : ∃ packets hs sprayer, Recorded { x with packets := packets, hosts := hs, spray := sprayer } y ∧
    states hs = (states x.hosts).set slot h ∧ layout hs = layout x.hosts

private theorem set_here {l : List image.HostState} {slot : Nat} {h : image.HostState} (at' : l[slot]? = some h) :
    l.set slot h = l := by
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
  rw [← eq, List.set_getElem_self]

/-- **The segments of a plan leave.** They were not stored and have distinct ids. If no
    waiting packet has one of these ids, they join the queue in the order of `line`. -/
theorem leaves {SPRAY : Bool} {node : image.NodeDescriptor} {now : U64} : ∀ (ps : List image.PacketDescriptor) {x y : Rust}
    {h : image.HostState}, x.local_node = none → (states x.hosts)[node.state_slot.val]? = some h →
    Inv x.packets → Leave SPRAY node now x ps y →
    ∃ q, Left' x y node.state_slot.val { h with queue := q } ∧ Inv y.packets ∧
      (ps.map (·.id.val)).Nodup ∧ (∀ p ∈ ps, packets x p.id.val = none) ∧
      packets y = Enter now (packets x) ps ∧ saved y.packets = saved x.packets ∧ DrawsAll x y (drawing SPRAY ps) ∧ Completion.Wrote (ps.map .sourced) x y ∧
      ((∀ o ∈ h.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) →
        (q.contents.map (·.val), (q.contents.map (·.val)).map (seesIn (packets y))) =
          line now (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x))) ps) := by
  intro ps
  induction ps with
  | nil =>
    intro x y h whole hostAt inv run
    subst run
    exact ⟨h.queue, ⟨y.packets, y.hosts, y.spray, ⟨y.summary, y.observed_packets, y.departures, y.mechanism_transitions, rfl⟩,
      (set_here hostAt).symm, rfl⟩, inv, by simp, by simp, rfl, rfl, by rw [drawing_nil]; exact ⟨rfl, rfl⟩, .refl _, fun _ => rfl⟩
  | cons p ps more =>
    intro x y h whole hostAt inv run
    obtain ⟨z, send, rest⟩ := run
    obtain ⟨v, sprayer, w, enter, injects, wait, kept, log⟩ := TcpSend.segment send
    have lengths := SourceTick.entered_saved inv enter
    obtain ⟨absent, ⟨table, rfl⟩, inv', after⟩ := SourceTick.entered inv enter
    have after : StoreProof.specOf StoreProof.storeView table =
        (packets x).put p.id.val ⟨p, some now.val, ⟨0, false⟩⟩ := after
    unfold scalar.host.TransitionState.enqueue_source_packet at wait
    obtain ⟨⟨r, back⟩, port, wait⟩ := bound wait
    cases r with
    | Err e => cases same wait
    | Ok view =>
    obtain ⟨h0, host, rfl, put⟩ := port_lent (by exact whole) port
    obtain rfl := Option.some.inj (host.symm.trans hostAt)
    obtain ⟨q, join, wait⟩ := bound wait
    cases same wait
    have order := SourceTick.enqueued (packets := table) (TcpSend.reads_of inv') join
    obtain ⟨hs, eq, slots, state⟩ := put { Arrival.portOf h0 table with queue := q } h0.sourced_packets
    rw [eq] at kept log
    obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
    have stateZ : (states hs)[node.state_slot.val]? = some { h0 with queue := q } := by
      rw [state, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hostAt).1]; rfl
    obtain ⟨q', ⟨packets', hs', _, ⟨_, _, _, _, rfl⟩, state', slots'⟩, inv2, distinct, gone, after', lengths', injects', logs, lined⟩ :=
      more (h := { h0 with queue := q }) (by exact whole) (by exact stateZ) (by exact inv') rest
    have here : StoreProof.specOf StoreProof.storeView table p.id.val = some ⟨p, some now.val, ⟨0, false⟩⟩ := by
      rw [after]; simp [StoreSpec.Map.put]
    have apart : ∀ p' ∈ ps, p.id.val ≠ p'.id.val := fun p' mem eq => by
      have := gone p' mem
      rw [← eq] at this
      cases here.symm.trans this
    refine ⟨q', ⟨packets', hs', _, ⟨_, _, _, _, rfl⟩, ?_, slots'.trans slots⟩, inv2, ?_, ?_, ?_, lengths'.trans lengths, ?_, .trans (es := [.sourced p]) (log.frame rfl rfl) logs, fun away => ?_⟩
    · rw [state']; change (states hs).set _ _ = _; rw [state, List.set_set]
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, distinct⟩
      obtain ⟨p', inside, eq⟩ := List.mem_map.mp mem
      exact apart p' inside eq.symm
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absent
      · have := gone o mem
        change StoreProof.specOf StoreProof.storeView table o.id.val = none at this
        rw [after, StoreSpec.Map.put, ite_eq_right (fun h => apart o mem h.symm)] at this
        exact this
    · rw [after']
      change Enter now (StoreProof.specOf StoreProof.storeView table) ps = _
      rw [after]; rfl
    · exact injects.join (qs := ps) injects' rfl rfl rfl rfl
    · have old : ∀ o ∈ h0.queue.contents, o.val ≠ p.id.val := fun o mem => away o mem p List.mem_cons_self
      have stay : ∀ o ∈ h0.queue.contents, seesIn (StoreProof.specOf StoreProof.storeView table) o.val =
          seesIn (packets x) o.val := fun o mem => by
        unfold seesIn; rw [after, StoreSpec.Map.put, ite_eq_right (old o mem)]
      have step := entered_line (m := packets x) (m' := StoreProof.specOf StoreProof.storeView table) order
        (fun o mem => by
          rw [← stay o mem]
          unfold seesIn
          change _ = ((StoreProof.storeView table o.val).map StoreProof.entryOf).map _
          rw [Option.map_map]; rfl) stay (by unfold seesIn; rw [here]; rfl)
      refine (lined fun o mem p' inside eq => ?_).trans (congrArg (fun l => line now l ps) step)
      have mem : o ∈ q.contents := mem
      rw [order] at mem
      rcases List.mem_cons.mp ((TcpSend.placed_perm _ _ _ _).mem_iff.mp mem) with rfl | mem
      · exact apart p' inside eq
      · exact away o mem p' (List.mem_cons_of_mem _ inside) eq

/-- **A plan has left the host.** `h` is the host before the plan and `h1` after it. The plan charges the sender and reads neither the
    queue nor the wake. Then the segments of `plan` join the queue, its timer is armed, and an idle transmitter wakes. `sent` is the table
    of segments after the plan. -/
structure Installed (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (h h1 h' : image.HostState)
    (plan : scalar.TcpSendPlan) (sent : TcpLedger.Table) (ready : Option event.PayloadId) (ops : List scalar.ChildEmission)
    (blank out : Children) : Prop where
  port : ∃ q pending seq, h' = { h1 with queue := q, tx_ready_pending := pending, next_origin_seq := seq }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val h'
  slots : layout y.hosts = layout x.hosts
  other : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧
    y.superseded_timers = x.superseded_timers ∧ y.has_selective_roce = x.has_selective_roce
  /-- With spraying each segment gets its path. -/
  injects : DrawsAll x y (drawing SPRAY plan.packets.val)
  /-- Each segment is recorded once, in the order of the plan. -/
  books : Completion.Wrote (plan.packets.val.map .sourced) x y
  segments : y.tcp_sent_segments = sent
  store : Inv y.packets
  distinct : (plan.packets.val.map (·.id.val)).Nodup
  absent : ∀ p ∈ plan.packets.val, packets x p.id.val = none
  enters : packets y = Enter a.key.time_ns (packets x) plan.packets.val
  /-- The new segments have no saved length, and the other packets keep theirs. -/
  lengths : saved y.packets = saved x.packets
  line : (∀ o ∈ h.queue.contents, ∀ p ∈ plan.packets.val, o.val ≠ p.id.val) →
    (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (packets y))) =
      line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
        plan.packets.val
  wake : ready.map (·.val) = TcpTimeout.wakes (h.in_service.map (·.val)).toList h.tx_ready_pending
      (h'.queue.contents.map (·.val)) ∧ h'.tx_ready_pending = (h.tx_ready_pending || ready.isSome)
  sends : ∃ rows, Batch a h.next_origin_seq blank rows h'.next_origin_seq out ∧
    rows.map Recorded.wire = emits a h.next_origin_seq.val ops ∧ ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout ∨ row.event.kind = .PacingTimer)

/-- **`install_tcp_attempts` on the shipped code.** `z` is `x` after the plan, with other trace rows and the hosts in whatever form they
    are stored. -/
theorem installed_on {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {plan : scalar.TcpSendPlan} {blank out : Children}
    {h h1 : image.HostState} {hsm trace} {sent : TcpLedger.Table} (whole : x.local_node = none)
    (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (inv : Inv x.packets) (owner : node.id = a.target)
    (state : states hsm = (states x.hosts).set node.state_slot.val h1) (slots : layout hsm = layout x.hosts)
    (quiet : h1.queue = h.queue ∧ h1.in_service = h.in_service ∧ h1.tx_ready_pending = h.tx_ready_pending ∧
      h1.next_origin_seq = h.next_origin_seq)
    (install : scalar.host.TransitionState.install_tcp_attempts SPRAY
      { x with hosts := hsm, tcp_sent_segments := sent, mechanism_transitions := trace } node a plan blank = ok (.Ok (), y, out)) :
    ∃ h' ready, Installed SPRAY x y node a h h1 h' plan sent ready (issues a plan.timer ready) blank out := by
  obtain ⟨queued, serving, waking, origin⟩ := quiet
  have there := (List.getElem?_eq_some_iff.mp hostAt).1
  let z : Rust := { x with hosts := hsm, tcp_sent_segments := sent, mechanism_transitions := trace }
  have stateZ : (states z.hosts)[node.state_slot.val]? = some h1 := by
    change (states hsm)[_]? = _
    rw [state, List.getElem?_set_self there]
  obtain ⟨w, leave, last⟩ := TcpSend.installed install
  obtain ⟨q, ⟨packets', hs', sprayer, ⟨summary, observed, departures, mechanism, rfl⟩, state', slots'⟩, inv', distinct, absent,
    enters, lengths, injects, books, joined⟩ := leaves _ (x := z) whole stateZ inv leave
  unfold scalar.host.TransitionState.issue_tcp at last
  obtain ⟨⟨r3, back'⟩, port, last⟩ := bound last
  dsimp only at last
  cases r3 with
  | Err e => cases same last
  | Ok p =>
  obtain ⟨h2, host2, rfl, put⟩ := port_lent (by exact whole) port
  have host2 : (states hs')[node.state_slot.val]? = some h2 := host2
  rw [state', List.getElem?_set_self (List.getElem?_eq_some_iff.mp stateZ).1] at host2
  obtain rfl := Option.some.inj host2
  obtain ⟨⟨ready, pending⟩, wake, last⟩ := bound last
  obtain ⟨⟨r4, seq, all⟩, send, last⟩ := bound last
  cases same last
  obtain ⟨hs2, eq2, slots2, state2⟩ := put { Arrival.portOf { h1 with queue := q } packets' with
    tx_ready_pending := pending, next_origin_seq := seq } h1.sourced_packets
  obtain ⟨rows, batch, wires, rings⟩ := TcpSend.issued_rows owner send
  have woke := same (wake.symm.trans (TcpProof.Host.wake fifo q h1.in_service h1.tx_ready_pending _ (head_read q)))
  obtain ⟨readyIs, pendingIs⟩ := Prod.mk.inj woke
  refine ⟨{ h1 with queue := q, tx_ready_pending := pending, next_origin_seq := seq }, ready, ?_⟩
  exact
    { port := ⟨q, pending, seq, rfl⟩
      hosts := by
        refine (congrArg (fun z : Rust => states z.hosts) eq2).trans (state2.trans ?_)
        change (states hs').set _ _ = _
        rw [state']; change ((states hsm).set _ _).set _ _ = _
        rw [state, List.set_set, List.set_set]; rfl
      slots := (congrArg (fun z : Rust => layout z.hosts) eq2).trans (slots2.trans (slots'.trans slots))
      other := by rw [eq2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      injects := (injects.before (x := x) rfl rfl).after (by rw [eq2]) (by rw [eq2])
      books := books.frame rfl (by rw [eq2]; rfl)
      segments := by rw [eq2]
      store := by rw [eq2]; exact inv'
      distinct := distinct
      absent := absent
      enters := by rw [eq2]; exact enters
      lengths := by rw [eq2]; exact lengths
      line := fun away => by rw [eq2, ← queued]; exact joined (by rw [queued]; exact away)
      wake := by
        rw [← serving, ← waking]
        refine ⟨?_, by rw [pendingIs, readyIs]⟩
        rw [readyIs]
        unfold TcpTimeout.wakes TcpProof.Host.ready
        cases h1.in_service <;> cases h1.tx_ready_pending <;> simp [List.head?_map]
      sends := by rw [← origin]; exact ⟨rows, batch, wires, fun row mem => ⟨(rings row mem).1, (rings row mem).2.1, (rings row mem).2.2.imp_right .inl⟩⟩ }

/-- **What `prepare_tcp_attempts` and `install_tcp_attempts` do.** The host `h` becomes `h'`. The sender at `position` planned `plan`, and
    the plan left the host. -/
structure Attempted (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (request : scalar.tcp.Request) (h h' : image.HostState) (i : stage_index.HostStageSlot) (position : Usize)
    (g g' : image.FlowGeneratorState) (choice : Option (U64 × U64)) (nodes cursor sourced : U64)
    (plan : scalar.TcpSendPlan) (sent : TcpLedger.Table) (ready : Option event.PayloadId)
    (blank out : Children) : Prop extends
    Installed SPRAY x y node a h { h with
      generators := h.generators.set position g', next_payload_seq := cursor, sourced_packets := sourced } h' plan sent ready (issues a plan.timer ready) blank out where
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  generator : h.generators.val[position.val]? = some g
  chooses : scalar.tcp.select ledger x.tcp_sent_segments flow request.retry = ok (.Ok choice)
  size : nodes.val = x.image.nodes.val.length
  prepares : scalar.tcp.prepare { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } g
    h.next_payload_seq h.sourced_packets choice request.fill request.reserved = ok (.Ok plan, g', cursor, sourced)
  records : scalar.tcp.record_attempts ledger x.tcp_sent_segments plan.packets.deref = ok (.Ok (), sent)

/-- The host after the plan and its departure. -/
theorem Attempted.row {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {request : scalar.tcp.Request} {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    (A : Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready blank out) :
    ∃ q pending seq, h' = { h with
      generators := h.generators.set position g', next_payload_seq := cursor, sourced_packets := sourced
      queue := q, tx_ready_pending := pending, next_origin_seq := seq } := A.port

/-- **`prepare_tcp_attempts` and `install_tcp_attempts` on the shipped code**, with a trace row
    between them: the release of a stage writes one. `v1` is `v` with other trace rows and the same
    hosts, in whatever form they are stored. -/
theorem attempted_traced {SPRAY : Bool} {x v v1 y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {request : scalar.tcp.Request} {plan : scalar.TcpSendPlan} {blank out : Children} {h : image.HostState}
    (whole : x.local_node = none) (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (inv : Inv x.packets)
    (owner : node.id = a.target)
    (prepare : scalar.host.TransitionState.prepare_tcp_attempts x node flow a.key.time_ns request = ok (.Ok plan, v))
    (gap : ∃ hs trace, v1 = { v with hosts := hs, mechanism_transitions := trace } ∧ states hs = states v.hosts ∧
      layout hs = layout v.hosts)
    (install : scalar.host.TransitionState.install_tcp_attempts SPRAY v1 node a plan blank = ok (.Ok (), y, out)) :
    ∃ h' i position g g' choice nodes cursor sourced sent ready,
      Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready blank out := by
  obtain ⟨choice, w, sent, chooses, planned, records, rfl⟩ := TcpSend.prepared prepare
  unfold scalar.host.TransitionState.plan_tcp_attempts at planned
  obtain ⟨r0, conv, planned⟩ := bound planned
  obtain ⟨nodes, get, planned⟩ := bound planned
  obtain ⟨⟨r1, back⟩, source, planned⟩ := bound planned
  dsimp only at planned
  cases r1 with
  | Err e => cases same planned
  | Ok o =>
  cases o with
  | none => cases same planned
  | some p =>
  obtain ⟨position, view⟩ := p
  obtain ⟨h0, i, g, L, rfl⟩ := lent whole source
  obtain rfl := Option.some.inj (L.state.symm.trans hostAt)
  obtain ⟨⟨r2, g', cursor, sourced⟩, step, planned⟩ := bound planned
  cases same planned
  obtain ⟨hs, eq, slots, state⟩ := L.back { SourceTick.view h0 g x.packets with
    generator := g', next_payload_seq := cursor, sourced_packets := sourced }
  obtain ⟨hsm, trace, rfl, sameS, sameI⟩ := gap
  rw [eq] at records install sameS sameI
  obtain ⟨h', ready, left⟩ := installed_on (h1 := { h0 with
      generators := h0.generators.set position g', next_payload_seq := cursor, sourced_packets := sourced })
    whole hostAt inv owner (sameS.trans state) (sameI.trans slots) ⟨rfl, rfl, rfl, rfl⟩ install
  exact ⟨h', i, position, g, g', choice, nodes, cursor, sourced, sent, ready,
    { left with
      index := L.index
      first := L.first
      generator := L.generator
      chooses := chooses
      size := Arrival.node_count conv get
      prepares := step
      records := records }⟩

/-- **`prepare_tcp_attempts` and `install_tcp_attempts` on the shipped code.** -/
theorem attempted {SPRAY : Bool} {x v y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {request : scalar.tcp.Request} {plan : scalar.TcpSendPlan} {blank out : Children} {h : image.HostState}
    (whole : x.local_node = none) (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (inv : Inv x.packets)
    (owner : node.id = a.target)
    (prepare : scalar.host.TransitionState.prepare_tcp_attempts x node flow a.key.time_ns request = ok (.Ok plan, v))
    (install : scalar.host.TransitionState.install_tcp_attempts SPRAY v node a plan blank = ok (.Ok (), y, out)) :
    ∃ h' i position g g' choice nodes cursor sourced sent ready,
      Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready blank out :=
  attempted_traced whole hostAt inv owner prepare ⟨v.hosts, v.mechanism_transitions, rfl, rfl, rfl⟩ install

end DispatchProof.HostArm
