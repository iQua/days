import Proof.Dispatch.ReadyWrite

/-! # A successful transmission on a chosen port

Read the local queue before the service. Debit its counter and mark
against that counter, then transfer any SACK blocks after the packet
has left the waiting list. The visible tables at all other ports stay
unchanged throughout the handoff. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open SwitchArrive (localPort side_same)
open HostArm (linkOf)
open scoped HostArm

variable {bits : SentBits} {trim : Bool} {x x1 x2 x3 x4 x5 y : Rust} {s : image.SwitchState}
    {q q' : image.SwitchQueueState} {i : Nat} {payload : event.PayloadId}
    {e : StoreSpec.Entry image.PacketDescriptor} {wire : image.PacketDescriptor}
    {node : image.NodeDescriptor} {parent : Raw} {port : scalar.switch.SwitchPort} {policy : Policy}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    {blank out : alloc.vec.Vec event.Event} {k : Kept}

theorem port_tag (j : Usize) : UScalar.cast .U64 j = (⟨BitVec.ofNat _ j.val⟩ : U64) := by
  apply UScalar.eq_of_val_eq
  rw [slot_back]
  exact (Nat.mod_eq_of_lt (by have h := (UScalar.cast .U64 j : U64).bv.isLt; rw [← UScalar.val, slot_back] at h; exact h)).symm

theorem started_at (real : Real (hostStorage bits) x) (switch : node.kind = .Switch)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q) (home : port.state_slot.val = node.state_slot.val)
    (free : q.in_service = none) (egress : q.egress_link = some port.egress_link)
    (local' : k = localPort bits x port.state_slot.val port.queue_slot.val s)
    (fitted : Fitted trim k) (unique : (priorRow bits x port.state_slot.val s).queue.Nodup)
    (ahead : AheadAt bits true x node)
    (F : StartedAt port.queue_slot.val true x x1 port.state_slot.val s q q' port.egress_link i payload e target)
    (picks : policy.pick k (lineOf q) (seenIn x (lineOf q)) = some i)
    (orders : x1.switch_pfc_orders = x.switch_pfc_orders) (link' : q'.egress_link = q.egress_link)
    (start : policy.start k (seenIn x (lineOf q)) i parent = { leaving k (seenIn x (lineOf q)) i with
      bytes := counter s port.queue_slot.val x1.switch_queue_bytes.val[port.state_slot.val]?, queues := [erase q'] })
    (sends : ∀ first, policy.sends k (seenIn x (lineOf q)) i parent first = none)
    (settled : policy.owes k (seenIn x (lineOf q)) i parent)
    (decides : Decides trim x1 parent port e.descriptor x2 wire) (note : Rowed x2 x3)
    (pass : Forwards trim x3 x4 node target wire)
    (launch : scalar.switch.TransitionState.launch false x4 node parent port wire target none =
      ok (.Ok suffix, x5, bag))
    (publishes : scalar.switch.TransitionState.publish_switch_children x5 port.state_slot parent none suffix blank =
      ok (.Ok (), y, out)) :
    ∃ N K, ReadyAt bits false true trim policy x y node parent blank out port.state_slot.val port.queue_slot.val
      (priorRow bits x port.state_slot.val s) N (portRow bits port.state_slot.val q)
      (atLine bits x port.state_slot.val port.queue_slot.val s q) K := by
  have queues : k.queues = [erase q] := by rw [local']; exact (atPort_read found).1
  have net : k.net = x.image := by rw [local']; exact (atPort_read found).2.1
  obtain ⟨states1, bytes1, ps, orders1, probe, rfl⟩ := F.frame
  dsimp only at orders
  subst orders1
  obtain ⟨u, update, shape, written⟩ := F.states
  have at1 : states1.val[port.state_slot.val]? = some u := by
    rw [written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
  have next := next_port found update
  have elsewhere : ∀ j, j ≠ port.state_slot.val → bytes1.val[j]? = x.switch_queue_bytes.val[j]? := by
    intro j ne
    rcases F.bytes with ⟨_, _, _, _, _, _, _, _, _, change⟩ | ⟨_, same, _⟩
    · dsimp only at change; rw [change, List.getElem?_set_ne (Ne.symm ne)]
    · dsimp only at same; rw [same]
  obtain ⟨dressed, ⟨ps', aqm, frame⟩, store2, lengths2, table2, wrote2⟩ :=
    decided_row (policy := policy) F rfl (port_tag _) fitted queues net F.seen
      (by rw [start]; exact counter_lookup found _) ⟨u, next, at1⟩ decides
  obtain ⟨summary, seen', departures, mechanism, rfl⟩ := frame
  obtain ⟨mechanism, rfl⟩ := note
  let z : Rust := { x with
    switch_states := states1, switch_queue_bytes := bytes1, packets := ps', pfc_service_probe := probe,
    aqm_transitions := aqm, summary := summary, observed_packets := seen', departures := departures,
    mechanism_transitions := mechanism }
  let r := priorRow bits x port.state_slot.val s
  let p := portRow bits port.state_slot.val q
  let n := row bits bytes1 x.switch_pfc_orders x.image port.state_slot.val u
  have moved : Moved bits x z port.state_slot.val r n :=
    moved_ports read written elsewhere rfl (same_links found update link') real.single
      rfl rfl rfl rfl (.of rfl rfl) ⟨rfl, rfl, rfl⟩
  have idW : wire.id = payload := by rw [dressed]; exact F.named
  have sizeW : wire.size_bytes = e.descriptor.size_bytes := by rw [dressed]; rfl
  have kindW : wire.kind = e.descriptor.kind := by rw [dressed]; rfl
  obtain ⟨installed, gone⟩ := F.install found update shape unique (local' ▸ start) moved
  have kindN : (descriptor node).kind = .switch := by simp only [descriptor, switch]; rfl
  have slotN : (descriptor node).stateSlot = port.state_slot.val := home.symm
  have away : HostArm.Absent bits z (descriptor node) wire.id.val := by
    rw [idW]
    have mine : ((hostStorage bits).rows z .switch)[port.state_slot.val]? = some n := by
      rw [moved.new]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp moved.old).1
    rw [HostArm.Absent, kindN, slotN]
    intro row hit
    obtain rfl := Option.some.inj (hit.symm.trans mine)
    exact gone
  have clear : ∀ t, target = .Ok t → ∀ link, linkOf x.image port.egress_link = some link → link.source = node.id →
      ∃ way, HostArm.decodes true x e.descriptor = ok way ∧ wayOut way k e.descriptor = some (link, t) ∧
        ∀ m ∈ x.image.nodes.val, m.id = t → HostArm.Absent bits z (descriptor m) wire.id.val := by
    intro t aim link linked source
    obtain ⟨way, choice, path⟩ := F.step t link linked aim
    have goes : wayOut way k e.descriptor = some (link, t) := by
      have exit' : (erase q).egress_link = some port.egress_link := egress
      simp only [wayOut, queues, exit', Option.bind_some, net]; exact path
    have waits : r.queue[PortRow.offset r.ports port.queue_slot.val + i]? = some payload.val :=
      PortRow.found_at (p := p) (port_read found) F.position
    refine ⟨way, choice, goes, fun m mem eq => ?_⟩
    rw [idW]
    exact moved.absent gone (ahead (home ▸ moved.old) waits F.stored F.named choice net goes source m mem eq)
  obtain ⟨t, link, arrival, departure, rfl, linked, source, arrives, departs, rfl, D⟩ :=
    port_launch (x := z) (bits := bits) real.whole moved.single store2 at1 next switch away
      (fun t aim link linked source => (clear t aim link linked source).choose_spec.2.2) pass launch publishes
  obtain ⟨way, choice, path, _⟩ := clear t rfl link linked source
  obtain ⟨mid, cursor, last, M, prior, send, store, table, lengths, ledger', held⟩ :=
    published_at (first := s.next_origin_seq) moved rfl store2 (by change u.next_origin_seq.val = _; rw [shape])
      D publishes
  have records : ∀ m p, HostArm.held z m p = HostArm.held x m p := by
    obtain ⟨rec', opts⟩ := side_same found update F.records F.options
    exact fun _ _ => HostArm.held_switch read written rfl (fun _ _ => by rw [rec']) (fun _ _ =>
      congrArg (fun v => replyIn v _) opts)
  have data : packets z = fun p => if p = payload.val then
      some { e with descriptor := wire, resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
      else packets x p := by
    rw [dressed]
    refine Eq.trans ?_ (marking_started _ _ _ e)
    refine table2.trans ?_
    rw [← F.table]
  rw [idW] at send
  rw [sizeW] at arrives
  subst k
  refine ⟨_, _, .serve (i := i) (payload := payload) (e := e) (link := link) (target := t)
    (frame := none) (installed.advance M)
    (by change q.in_service.map _ = none; rw [free]; rfl) picks F.position F.fits rfl F.stored F.named store
    (sends _) (fun _ h => by cases h) ?_ (lengths.trans (lengths2.trans F.lengths)) source choice path arrives
    departs rfl prior send (fun m p => ?_) (fun h => by cases h) (fun on carry => ?_) settled ?_⟩
  · rw [dressed] at data
    exact table.trans data
  · rw [held]
    rcases D.records m p with same | ⟨eq, place⟩
    · exact .inl (same.trans (records m p))
    · exact .inr ⟨eq.trans (congrArg UScalar.val idW), by rw [home]; exact place⟩
  · obtain ⟨m, mem, aim, row', was, now⟩ := D.sacked on (by rw [kindW]; exact carry)
    rw [idW, records] at was
    rw [idW] at now
    refine ⟨m, mem, aim, row', ?_, (congrArg (·.read (HostArm.SackTable.tagged row')) (held _ _)).trans now⟩
    change (localPort bits x port.state_slot.val port.queue_slot.val s).options payload.val = _
    rw [localPort, atPort_eq found]
    simp only [HostArm.held, kindN, slotN, read, Option.bind_some, SideRecords.read_port] at was
    exact (ite_eq_left (List.mem_of_getElem? F.position)).trans was
  · rw [dressed] at wrote2
    exact wrote2.frame rfl ledger'

end DispatchProof.SwitchReady
