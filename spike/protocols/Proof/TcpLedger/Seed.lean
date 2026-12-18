import Proof.TcpLedger.Operations

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger RustTcpLedger.image RustTcpLedger.tcp_ledger
open RustTcpLedger.alloc.collections.btree.map

theorem seed_other (bank : Bank) (p : PacketDescriptor)
    (h : ∀ header, p.kind ≠ .TcpData header) :
    seed_segment bank p = ok (.Ok (), bank) := by
  unfold seed_segment
  cases hk : p.kind <;> first | rfl | exact (h _ hk).elim

/-- The descriptor is installed before conflict detection. Its CE mark is
    cleared even when the previously stored segment has another size. -/
theorem seed_tcp (bank : Bank) (p : PacketDescriptor) (header : TcpDataHeader)
    (hkind : p.kind = .TcpData header) (ho : Ordered bank) (hi : Ordered (atFlow bank p.flow)) :
    let xs := atFlow bank p.flow
    let next := update header.sequence (some {p with ecn_marked := false}) xs
    seed_segment bank p = ok ((match lookup header.sequence xs with
      | none => .Ok ()
      | some prior =>
        if prior.size_bytes = p.size_bytes then .Ok ()
        else .Err ⟨p.flow, header.sequence, prior.size_bytes, p.size_bytes⟩),
      update p.flow (some next) bank) := by
  have he := entry_spec flow_order p.flow bank ho
  have ei := insert_spec sequence_order header.sequence {p with ecn_marked := false} _ hi
  unfold global at he ei
  cases hs : lookup p.flow bank <;>
    simp only [atFlow, hs, Option.getD_some, Option.getD_none, hkind] at ei ⊢ <;>
    simp [seed_segment, he, hs, hkind, entry.Entry.or_default, ei,
      BTreeMapKVGlobal.Insts.CoreDefaultDefault.default]
  · rfl
  · rename_i xs
    cases lookup header.sequence xs with
    | none => rfl
    | some prior =>
      by_cases hp : prior.size_bytes.val = p.size_bytes.val <;> simp [UScalar.eq_equiv, hp]

end TcpLedgerProof
