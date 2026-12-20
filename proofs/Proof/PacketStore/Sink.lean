import Proof.Queue.Record
import Proof.PacketStore.Store

/-! # The record sink's resident lookup on the shipped store

`TransitionState`'s `Sink::resident` (`scalar/record.rs`) is `self.packets.get_mut(&payload)`
on the shipped packet store. `shippedSink` pairs that store with the other records. Its
resident lookup is the shipped call, through the residency `Store` impl, which is
`PacketStore::get_mut`; it keeps the other records as Q1b's model does. On every store meeting
`StoreInv`, the lookup meets `QueueRecord.ResidentAt`, so Q1b's CE-write theorems
`decided_marked_at` and `decided_missing_at` hold for it. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime QueueRecord

/-- The shipped packet store with the other records. -/
abbrev Sinked := packet_store.PacketStore scalar.ResidentPacket × Records Unit

def shippedSink : scalar.record.Sink Sinked where
  full t := ok t.2.full
  totals t := ok (t.2.totals, fun s => (t.1, { t.2 with totals := s }))
  resident t id := do
    let (o, back) ← shippedStore.get_mut t.1 id
    ok (o, fun x => (back x, t.2))
  retained t id := ok (t.2.retained id, fun
    | some d => (t.1, { t.2 with retained := put t.2.retained id d })
    | none => t)
  retain t d := ok (t.1, { t.2 with retained := put t.2.retained d.id d })
  arrived t k row := ok (t.1, { t.2 with arrivals := t.2.arrivals ++ [(k, row)] })
  departed t k row := ok (t.1, { t.2 with departures := t.2.departures ++ [(k, row)] })
  enqueued t n k p :=
    ok (.Ok (), (t.1, { t.2 with scheduled := t.2.scheduled ++ [.enqueue n k p] }))
  completed t n k p :=
    ok (.Ok (), (t.1, { t.2 with scheduled := t.2.scheduled ++ [.complete n k p] }))

/-- The records, with the store's packets as the residents. -/
def sinkView (t : Sinked) : Records Unit :=
  { t.2 with residents := fun id => storeView t.1 id.val }

/-- The shipped store's lookup meets the sink contract's resident clause. -/
theorem shipped_resident (t : Sinked) (it : StoreInv payloadOf t.1) (id : event.PayloadId) :
    ResidentAt shippedSink sinkView t id := by
  obtain ⟨back, call, absent, written⟩ := packet_store_ops.get_mut t.1 id it
  refine ⟨fun x => (back x, t.2), ?_, ?_, ?_⟩
  · show (do let (o, back) ← shippedStore.get_mut t.1 id; ok (o, fun x => (back x, t.2))) = _
    rw [call]
    simp [sinkView]
  · intro r hr hne
    obtain ⟨-, hv⟩ := written r hr (by simpa [sinkView] using hne)
    simp only [sinkView, hv]
    congr 1
  · intro h
    show sinkView (back none, t.2) = sinkView t
    rw [absent (by simpa [sinkView] using h)]

/-- `decided_marked` on the shipped store: a mark of a resident packet sets its CE bit in the
store, and the arrival is recorded with the marked descriptor. -/
theorem shipped_decided_marked (t : Sinked) (it : StoreInv payloadOf t.1) (n : event.NodeId)
    (e : event.Event) (p : image.PacketDescriptor) (kept : Bool) (x : scalar.ResidentPacket)
    (h : storeView t.1 e.payload.val = some x) :
    ∃ t', sinkView t' = (sinkView t).mark e.payload x ∧
      scalar.record.decided shippedSink t n e p kept true =
        scalar.record.arrival shippedSink t' n { p with ecn_marked := true } e.key
          (dispOfKept kept) :=
  decided_marked_at t e (shipped_resident t it e.payload) n p kept x h
    (UScalar.eq_of_val_eq (packet_store_ops.keys t.1 it _ x h))

/-- `decided_missing` on the shipped store: a mark of a packet that is not resident is the
unknown-packet error, and nothing is recorded. -/
theorem shipped_decided_missing (t : Sinked) (it : StoreInv payloadOf t.1) (n : event.NodeId)
    (e : event.Event) (p : image.PacketDescriptor) (kept : Bool)
    (h : storeView t.1 e.payload.val = none) :
    ∃ out, scalar.record.decided shippedSink t n e p kept true =
      ok (.Err (.UnknownPacket e.payload), out) ∧ sinkView out = sinkView t :=
  decided_missing_at t e (shipped_resident t it e.payload) n p kept h

end StoreProof
