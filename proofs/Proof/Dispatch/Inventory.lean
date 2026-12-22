import Proof.Dispatch.Host
import Proof.PacketStore.Shipped2

/-! # The selected FIFO packet and its residency

Scalar shares the packet store across the event loop. A service adds a
transmitter and returns the descriptor used to compute the two deadlines.
A completion removes one transmitter with partitioned = false. This is the
physical residency count, distinct from the proof's abstract LP owners.
-/

namespace DispatchProof.Host

open Aeneas Aeneas.Std Result RustTime RustTime.scalar StoreProof
open PfcControl.Reception ServiceProof EventProof

abbrev Packets := packet_store.PacketStore ResidentPacket

theorem start {t u : Packets} (inv : StoreInv payloadOf t) {node : event.NodeId}
    {id : event.PayloadId} {p : image.PacketDescriptor}
    (call : residency.start shippedStore t node id = ok (.Ok p, u)) :
    StoreInv payloadOf u ∧
      StoreSpec.start (specOf storeView t) id.val = .ok (p, specOf storeView u) ∧
      p.id = id := by
  have step := shipped_start t inv node id
  unfold Refines at step
  cases eq : StoreSpec.start (specOf storeView t) id.val with
  | error err =>
    rw [eq] at step
    obtain ⟨_, bad, _⟩ := step
    cases ok_injective (call.symm.trans bad)
  | ok pair =>
    obtain ⟨q, m⟩ := pair
    rw [eq] at step
    obtain ⟨v, run, iv, same⟩ := step
    cases ok_injective (call.symm.trans run)
    refine ⟨iv, by rw [same]; rfl, ?_⟩
    unfold StoreSpec.start specOf at eq
    cases look : storeView t id.val with
    | none => simp [look] at eq
    | some x =>
      have key := packet_store_ops.keys t inv _ _ look
      simp only [look, Option.map_some] at eq
      split at eq
      · contradiction
      · cases eq; exact UScalar.eq_of_val_eq key

theorem finish {t u : Packets} (inv : StoreInv payloadOf t) {node : event.NodeId}
    {id : event.PayloadId} {p : image.PacketDescriptor}
    (call : residency.finish shippedStore t node id false = ok (.Ok p, u)) :
    StoreInv payloadOf u ∧
      StoreSpec.finish (specOf storeView t) id.val false = .ok (p, specOf storeView u) := by
  have step := shipped_finish t inv node id false
  unfold Refines at step
  cases eq : StoreSpec.finish (specOf storeView t) id.val false with
  | error err =>
    rw [eq] at step
    obtain ⟨_, bad, _⟩ := step
    cases ok_injective (call.symm.trans bad)
  | ok m =>
    rw [eq] at step
    obtain ⟨v, run, iv, same⟩ := step
    cases ok_injective (call.symm.trans run)
    exact ⟨iv, by rw [same]; rfl⟩

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {values : Q → List event.PayloadId}
         (ctrl : pfc.reception.Controllers C) (read : PacketRead P) (classes : PfcControl.Switch.KindRead F)

/-- For a nonempty, plain FIFO the ready call reselects its actual head.
    The service payload need not equal the payload of the triggering wake.
    The selected descriptor supplies the byte count. Routing to the target
    and the successful store lookup are inputs. -/
theorem ready (q : Q) (pops : QueueRole.Pops ops values q) (pending : Bool)
    (packets : P) (net : F) (s : Service) (before : Children)
    (rest : List event.PayloadId) (head : values q = s.payload :: rest)
    (kind : s.parent.kind = .TxReady) (phase : s.parent.key.phase.val = 2)
    (source : s.link.source = s.parent.target) {t u : Packets} (inv : StoreInv payloadOf t)
    {p : image.PacketDescriptor}
    (started : residency.start shippedStore t s.parent.target s.payload = ok (.Ok p, u))
    (bytes : s.bytes = p.size_bytes) (rate : 0 < s.link.rate_bps.val) (size : 0 < p.size_bytes.val)
    (bounded : s.start.val + DaysExecutor.linkDelayNs (TimeProof.link s.link) p.size_bytes.val ≤ U64.max)
    (room : s.seq.val + 2 ≤ U64.max) (space : before.val.length + 2 ≤ Usize.max) :
    model.resolve_transition .Host s.parent.kind = ok (some .HostTxReady) ∧
    (∃ q', pfc.host.ready ops ctrl read classes s.parent.target s.link.id q none pending none none
        packets net = ok (.Ok (some (s.link.id, s.payload)), q', some s.payload, false, none) ∧
      values q' = rest) ∧
    StoreInv payloadOf u ∧
    StoreSpec.start (specOf storeView t) s.payload.val = .ok (p, specOf storeView u) ∧
    p.id = s.payload ∧
    ∃ d a next last out, Sent s before d a next last out ∧
      pfc.egress.Suffix.emit (.Service p.id d a (.Ok s.target)) s.parent s.seq before =
        ok (.Ok (), last, out) ∧
      (s.done d).event.target = s.link.source ∧
      d.val = s.start.val + DaysExecutor.serializationTimeNs p.size_bytes.val s.link.rate_bps.val ∧
      a.val = d.val + s.link.propagation_ns.val := by
  obtain ⟨q', call, tail⟩ := QueueRole.ready_plain (ctrl := ctrl) (read := read) (classes := classes)
    q pops s.parent.target s.link.id none pending packets net
  rw [head] at call tail
  obtain ⟨after, applied, id⟩ := start inv started
  obtain ⟨d, a, next, last, out, sent⟩ := (sent_iff s before phase).mpr
    ⟨rate, bytes.symm ▸ size, by rw [bytes]; exact bounded, room, space⟩
  obtain ⟨departure, arrival, _⟩ := sent_result sent
  exact ⟨by rw [kind]; rfl, ⟨q', call, tail rfl⟩, after, applied, id, d, a, next, last, out,
    sent, by rw [id]; exact service_suffix sent, source.symm, by rw [← bytes]; exact departure,
    arrival⟩

end DispatchProof.Host
