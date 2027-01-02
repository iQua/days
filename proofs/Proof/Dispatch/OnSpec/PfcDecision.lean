import Proof.Dispatch.OnSpec.PfcChildren

/-! # The decision recorded by a successful gate

A monitored and an ordinary arrival use the same admission contract.
A veto, unlike an ordinary drop, has no policy row. Both have no frame
and neither wakes the port. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold (Update)
open PfcControl.SwitchRole (children)
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

abbrev policyOf (q : image.SwitchQueueState) := QueueRole.policyOf q.drop_mark q.queue_capacity_packets
abbrev variate (v : View) (a : Raw) (j : Nat) :=
  QueueSpec.variate v.privateState.rest.net.seed.val a.target.val j a.payload.val

structure Decision (st : State) (site : Site) (n : Node) (v : View) (q : image.SwitchQueueState)
    (j : Nat) (a : Raw) (mark : Bool) (seq : U64) (d : image.PacketDescriptor) (flow : image.FlowDescriptor)
    (link : event.LinkId) (b : Landing Kept) (act : QueueSpec.Action) (wake : Bool) (u : Update) : Prop where
  rule : Admitted (policyOf q) (queue q v) (arrivalPacket q d) (variate v a j)
    (monitor q link.val (PfcControl.Admission.packetClass flow d.kind))
    ((arrived q d flow link).trigger (wire a mark)) act u
  wakes : arrivalWake st n (arrivalPacket q d) (PfcControl.Admission.packetClass flow d.kind) act = wake
  write : Written v q d (arrived q d flow link) act wake u b
  events : children (wire a mark) st.cursor (st.send site n a.key.time_ns.val u)
    (.wake (if wake then some a.payload.val else none)) = b.rows.map Recorded.wire
  control : Emitted v.privateState.rest.net a seq (b.rows.map Recorded.wire) (st.send site n a.key.time_ns.val u)

variable {st : State} {sw : AdaptiveSpec.Switch} {site : Site} {n src : Node} {via : HostArm.Paths}
    {a : Raw} {v w : View} {b : Landing Kept} {act : QueueSpec.Action} {u : Update}
    {q : image.SwitchQueueState} {d : image.PacketDescriptor} {j : Nat} {seq : U64}
    {flow : image.FlowDescriptor} {link : event.LinkId} {mark wake : Bool}

theorem decision_wake (reads : Reads st via n q v) (attached : q.egress_link.isSome)
    (priority : Nat) (act : QueueSpec.Action) :
    arrivalWake st n (arrivalPacket q d) priority act =
      (QueueSpec.kept act && q.egress_link.isSome && (firstPort v).busy.isNone &&
        !(firstPort v).wake && (held q).opens priority) := by
  simp only [arrivalWake, QueueSpec.Port.wake, reads.port, reads.controllers, attached, queue,
    Option.isNone_map, firstPort]

theorem decision_events (a : Raw) (mark : Bool) (seq : U64) (wake : Bool)
    (cursor : seq.val = st.cursor) (site : Site) (n : Node) (silent : u.record = none) :
    children (wire a mark) st.cursor (st.send site n a.key.time_ns.val u)
      (.wake (if wake then some a.payload.val else none)) =
      (if wake then [Host.wake a seq] else []).map Recorded.wire := by
  rw [← cursor, AdaptivePfcSpec.State.send, silent]
  cases wake <;> rfl

theorem Decision.step {f : SpraySpec.Fabric} {seed : Nat} {target : AdaptiveSpec.Target}
    {s : View} (gate : Decision st site n v q j a mark seq d flow link b act wake u)
    (input : Ingress via v a q d flow link) (post : Applied v w a b)
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (within : ∀ i, b.place = some i → i ≤ v.serviceQueue.length)
    (reads : Reads st via n q v) (stored : st.cursor = v.privateState.cursor)
    (route : st.base.route f seed target = some (n, sw)) (same : sw.port = st.base.port)
    (source : site.into src = link.val) (unique : site.ports.Nodup)
    (port : site.ports[j]? = some n) (at' : s.privateState.rest.queues[j]? = some q)
    (net : v.privateState.rest.net = s.privateState.rest.net) :
    ∃ next, st.step f seed (policies site s) site (.arrival (wire a mark) src target (arrivalPacket q d)
      d.flow.val (PfcControl.Admission.packetClass flow d.kind) (draw site s a) (b.place.getD 0)) =
        some (next, ⟨n, some (.arrived n act wake), st.send site n a.key.time_ns.val u, b.rows.map Recorded.wire⟩) ∧
      Matches next via n w ∧ DifferentPort st next n ∧
      next.base.memory = sw.memory ∧ next.base.decisions = sw.decisions := by
  refine gate.write.realized input post length within reads stored route same source ?_ gate.wakes gate.events
  rw [read_policy unique port at', reads.port, reads.cells, draw, index unique port, ← net]
  exact gate.rule

end DispatchProof.OnSpec.Adaptive.Pause
