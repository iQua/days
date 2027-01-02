import Proof.Dispatch.OnSpec.PfcJoined

/-! # From a gate write to the complete arrival successor -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold (Update)
open PfcControl.SwitchRole (Traffic children)
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {st : State} {sw : AdaptiveSpec.Switch} {n src : Node} {via : HostArm.Paths}
    {a : Raw} {v w : View} {b : Landing Kept} {act : QueueSpec.Action} {u : Update}
    {q after : image.SwitchQueueState} {d : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {link : event.LinkId} {site : Site}
    {f : SpraySpec.Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy}
    {target : AdaptiveSpec.Target} {draw : Node → Nat} {mark wake : Bool}

private theorem properties (port : QueueSpec.Port) (x : QueueSpec.Packet) (action : QueueSpec.Action) :
    (port.accept x action).busy = port.busy ∧
    (port.accept x action).dropped = port.dropped + (if action = .drop then 1 else 0) ∧
    (port.accept x action).departed = port.departed := by
  cases action <;> exact ⟨rfl, rfl, rfl⟩

theorem Written.realized (write : Written v q d (arrived q d flow link) act wake u b)
    (input : Ingress via v a q d flow link) (post : Applied v w a b)
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (within : ∀ i, b.place = some i → i ≤ v.serviceQueue.length)
    (reads : Reads st via n q v) (stored : st.cursor = v.privateState.cursor)
    (route : st.base.route f seed target = some (n, sw)) (same : sw.port = st.base.port)
    (source : site.into src = link.val)
    (entry : Admitted (policy n) (st.base.port n) (arrivalPacket q d) (draw n)
      (st.monitor n link.val (PfcControl.Admission.packetClass flow d.kind))
      ((arrived q d flow link).trigger (wire a mark)) act u)
    (wakes : arrivalWake st n (arrivalPacket q d) (PfcControl.Admission.packetClass flow d.kind) act = wake)
    (sent : children (wire a mark) st.cursor (st.send site n a.key.time_ns.val u)
      (.wake (if wake then some a.payload.val else none)) = b.rows.map Recorded.wire) :
    ∃ next, st.step f seed policy site (.arrival (wire a mark) src target (arrivalPacket q d)
      d.flow.val (PfcControl.Admission.packetClass flow d.kind) draw (b.place.getD 0)) =
        some (next, ⟨n, some (.arrived n act wake), st.send site n a.key.time_ns.val u, b.rows.map Recorded.wire⟩) ∧
      Matches next via n w ∧ DifferentPort st next n ∧
      next.base.memory = sw.memory ∧ next.base.decisions = sw.decisions := by
  obtain ⟨after, qs, cable, sets, cell⟩ := write.output
  have join := inserted input post length within cable write.place write.copy
  rw [← reads.traffic] at join
  have value := (entry_fields q d).1.trans (congrArg UScalar.val input.identity)
  rw [← value] at sent
  refine ⟨_, arrival_step route source entry join wakes sent, ?_, arrival_other same, rfl, rfl⟩
  have before : (sizes (st.waiting n)).Perm (lengthsOf (st.base.port n).waiting) := by
    rw [reads.traffic, reads.port, sizes, lengthsOf, same_packets]
  have perm := join_parallel (x := arrivalPacket q d) rfl rfl before join
  obtain ⟨active, drop, end'⟩ := properties (queue q v) (arrivalPacket q d) act
  constructor
  · simpa only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
      ↓reduceIte] using perm
  · refine ⟨after, post.fields after qs, ?_, ?_, ?_⟩
    · simp only [arrivalState, AdaptivePfcSpec.State.update, ↓reduceIte]
    · exact reads.controllers.trans sets.symm
    · funext l i
      simp only [arrivalState, AdaptivePfcSpec.State.update, reads.cells, cell, arrived, true_and]
      rfl
  · simp only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
      ↓reduceIte, reads.port, active, service_size, post.busy, post.serving]
  · have ready : ((queue q v).accept (arrivalPacket q d) act).ready = v.privateState.wake := by
      cases act <;> rfl
    simp only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
      ↓reduceIte, reads.port, ready, post.wake, write.wake]
  · simp only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
      ↓reduceIte, reads.port, drop, post.dropped, write.count]; rfl
  · simp only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
      ↓reduceIte, reads.port, end', post.departed]; rfl
  · simp only [arrivalState, AdaptivePfcSpec.State.update, stored, List.length_map, post.cursor]

end DispatchProof.OnSpec.Adaptive.Pause
