import Proof.Dispatch.Inventory
import Proof.Queue.Role
import Proof.Credit.Publish

/-! # The ordinary switch head service

The scheduler has selected a queue, read its first packet and will
accept the selection. On this path publication has no control prefix.
PFC-first, round-robin and credit arbitration require different inputs.
-/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar EventProof ServiceProof

/-- Transfer M3's exact service/decision test to the executor projection.
    Both results name the same packets, independent of their CE marks. -/
theorem service_decision {S : DaysExecutor.StateFamily} {role : DaysExecutor.NodeKind}
    (s : Service) (d a next : U64) (image : DaysExecutor.SimulationImage S)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service)
    (r : DaysExecutor.TransitionResult S role)
    (children : r.children = (servicePair s d a next).map Recorded.wire) :
    DaysExecutor.ServiceDecisionChildrenMatch image r ↔
      r.decisions.map DaysExecutor.ServiceDecision.packet = [s.payload.val] := by
  let raw := { r with children := (s.pair d a next).map Recorded.wire }
  have same : DaysExecutor.ServiceDecisionChildrenMatch image r ↔
      DaysExecutor.ServiceDecisionChildrenMatch image raw := by
    simp [DaysExecutor.ServiceDecisionChildrenMatch, raw, children, servicePair, Service.pair,
      Service.done, Service.arrival, Recorded.wire, wire, kind, lane]
  exact same.trans (decision_iff s d a next image lane raw none rfl (by simp))

/-- The counter loses precisely the selected packet's bytes, and the
    published pair describes that same payload, even on a wake naming a
    different packet. No source or queue assumption about the wake ID. -/
theorem switch_head {Q T B : Type} {ops : pfc.host.Queue Q}
    {values : Q → List event.PayloadId} (q : Q) (pops : QueueRole.Pops ops values q)
    (work : QueueRole.Check T) (ctx : T) (s : Service)
    (accept : ∀ id, (values q).head? = some id → work.call_once ctx id = ok (.Ok ()))
    (p : image.PacketDescriptor) (rest : List QueueSpec.Packet)
    (same : (values q).map UScalar.val =
      (QueueRole.packetOf p :: rest).map QueueSpec.Packet.payload)
    (bytes : U64) (depth : bytes.val =
      (QueueRole.portOf (QueueRole.packetOf p :: rest) none true 0#u64).depth)
    (kind : s.parent.kind = .TxReady) (phase : s.parent.key.phase.val = 2)
    (source : s.link.source = s.parent.target)
    (id : s.payload = p.id) (size : s.bytes = p.size_bytes)
    {t u : Host.Packets} (inv : StoreProof.StoreInv StoreProof.payloadOf t)
    (start : residency.start StoreProof.shippedStore t s.parent.target s.payload = ok (.Ok p, u))
    (rate : 0 < s.link.rate_bps.val) (pos : 0 < s.bytes.val)
    (clock : s.start.val + DaysExecutor.linkDelayNs (TimeProof.link s.link) s.bytes.val ≤ U64.max)
    (before : Children) (room : s.seq.val + 2 ≤ U64.max)
    (space : before.val.length + 2 ≤ Usize.max) (put : CreditProof.Insert B) (store : B)
    (lanes : Slice image.RemoteChannel) (nodes : U64) :
    model.resolve_transition .Switch s.parent.kind = ok (some .SwitchTxReady) ∧
    (∃ q' left next, queue.head ops work s.parent.target q none bytes p.size_bytes ctx =
        ok (.Ok s.payload, q', some s.payload, left) ∧ values q' = (values q).tail ∧
      (QueueRole.portOf (QueueRole.packetOf p :: rest) none true 0#u64).serve (fun _ => true) =
        some (next, some (QueueRole.packetOf p)) ∧
      next.waiting = rest ∧ next.busy = some (QueueRole.packetOf p) ∧ left.val = next.depth) ∧
    StoreProof.StoreInv StoreProof.payloadOf u ∧
    StoreSpec.start (StoreProof.specOf StoreProof.storeView t) s.payload.val =
      .ok (p, StoreProof.specOf StoreProof.storeView u) ∧
    ∃ d a next last out, Sent s before d a next last out ∧
      pfc.egress.publish put s.parent none (.Service s.payload d a (.Ok s.target)) lanes nodes
        s.seq store before = ok (.Ok (), last, store, out) ∧
      Batch s.parent s.seq before (servicePair s d a next) last out ∧
      (s.done d).event.target = s.link.source ∧
      d.val = s.start.val + DaysExecutor.serializationTimeNs p.size_bytes.val s.link.rate_bps.val ∧
      a.val = d.val + s.link.propagation_ns.val := by
  obtain ⟨status, busy, left, q', call, tail, step⟩ := QueueRole.head_refines
    q pops s.parent.target none bytes p.size_bytes (.Ok ()) accept
  obtain ⟨port, service, waiting, committed, remaining, picked, ok, pickedId, inService⟩ :=
    QueueRole.served_agrees (pending := true) (drops := 0#u64)
      (QueueRole.packetOf p) rest same depth rfl step
  have selected : picked = s.payload := by rw [id]; exact UScalar.eq_of_val_eq pickedId
  rw [ok, inService, selected] at call
  obtain ⟨after, applied, _⟩ := Host.start inv start
  obtain ⟨d, a, next, last, out, sent⟩ :=
    (sent_iff s before phase).mpr ⟨rate, pos, clock, room, space⟩
  obtain ⟨done, arrival, _⟩ := sent_result sent
  exact ⟨by rw [kind]; rfl, ⟨q', left, port, call, tail, service, waiting, committed, remaining⟩,
    after, applied, d, a, next, last, out, sent, by simp [pfc.egress.publish, service_suffix sent],
    pair_batch sent, source.symm, by rw [← size]; exact done, arrival⟩

end DispatchProof
