import Proof.TcpLedger.Operations
import Proof.Words

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result Protocols RustTcpLedger
open RustTcpLedger.alloc.collections.btree.map RustTcpLedger.tcp_ledger

/-- Flow slots with no remaining segments disappear from the outer map. -/
def publish (bank : Bank) (flow : U64) (xs : Segments) : Bank :=
  update flow (if xs.isEmpty then none else some xs) bank

theorem publish_spec (bank : Bank) (flow : U64) (xs : Segments) (ho : Ordered bank) :
    Ordered (publish bank flow xs) ∧
    lookup flow (publish bank flow xs) = (if xs.isEmpty then none else some xs) ∧
    atFlow (publish bank flow xs) flow = xs ∧
    ∀ q, q ≠ flow → atFlow (publish bank flow xs) q = atFlow bank q := by
  let v := if xs.isEmpty then none else some xs
  have hl := (update_spec flow v bank).2.1
  refine ⟨update_ordered _ _ _ ho, hl, ?_, ?_⟩
  · unfold atFlow publish
    rw [hl]
    cases xs <;> rfl
  · intro q hne
    unfold publish atFlow
    rw [lookup_other flow q v bank ho hne]

private theorem published (bank : Bank) (flow : U64) (xs : Segments) (ho : Ordered bank) :
    (do
      let empty ← BTreeMap.is_empty global xs
      if empty then
        let (_, out) ← BTreeMap.remove global borrow flowOrder flowOrder
          (update flow (some xs) bank) flow
        ok (core.result.Result.Ok (), out)
      else ok (core.result.Result.Ok (), update flow (some xs) bank)) =
    (ok (.Ok (), publish bank flow xs) :
      Result (core.result.Result Unit TcpSegmentConflict × Bank)) := by
  have he := remove_spec flow_order flow _ (update_ordered flow (some xs) bank ho)
  cases h : xs.isEmpty <;>
    simp [BTreeMap.is_empty, h, publish, flowOrder, he, update_twice]

/-- A boundary ACK either skips an absent flow or retains precisely the
    rows with key at least the ACK. All packet fields of those rows survive. -/
theorem acknowledge_boundary (bank : Bank) (flow ack : U64)
    (ho : Ordered bank) (hi : Ordered (atFlow bank flow))
    (hb : ∀ x, (lower ack (atFlow bank flow)).getLast? = some x →
      x.1.val + x.2.size_bytes.val ≤ ack.val) :
    acknowledge_segments bank flow ack =
      ok (.Ok (), publish bank flow (retain ack (atFlow bank flow))) := by
  have eget := get_mut_spec flow_order flow bank ho
  unfold global borrow at eget
  cases h : lookup flow bank with
  | none =>
    have hu := update_same flow bank ho
    rw [h] at hu
    simp [acknowledge_segments, eget, h, atFlow, retain, publish, hu]
  | some xs =>
    have hs : atFlow bank flow = xs := by simp [atFlow, h]
    rw [hs] at hi hb ⊢
    have es := split_spec sequence_order ack xs hi
    unfold global borrow at es
    cases hl : (lower ack xs).getLast? with
    | none =>
      simp [acknowledge_segments, eget, h, es, BTreeMap.pop_last, hl]
      exact published bank flow _ ho
    | some x =>
      rcases x with ⟨k, p⟩
      obtain ⟨_, hk⟩ := List.mem_filter.mp (List.mem_of_getLast? hl)
      have hk' : k.val < ack.val := of_decide_eq_true hk
      have hb' : k.val + p.size_bytes.val ≤ ack.val := hb (k, p) hl
      obtain ⟨n, en, vn, _⟩ := success (U64.sub_spec hk'.le)
      have hfull : ¬ n.val < p.size_bytes.val := by omega
      simp [acknowledge_segments, eget, h, es, BTreeMap.pop_last, hl, en, hfull]
      exact published bank flow _ ho

/-- Partial ACKs lie outside the witness domain. The Rust helper rekeys
    the remaining tail unless a matching suffix already exists. A size
    conflict returns both the error and the exact mutable poststate. -/
theorem acknowledge_partial (bank : Bank) (flow ack key : U64)
    (p : image.PacketDescriptor) (header : image.TcpDataHeader)
    (ho : Ordered bank) (hi : Ordered (atFlow bank flow))
    (hlast : (lower ack (atFlow bank flow)).getLast? = some (key, p))
    (hcut : ack.val < key.val + p.size_bytes.val)
    (hkind : p.kind = .TcpData header) :
    let live := retain ack (atFlow bank flow)
    ∃ size : U64, size.val = key.val + p.size_bytes.val - ack.val ∧
      acknowledge_segments bank flow ack = ok (match lookup ack live with
        | none =>
          let tail := {p with size_bytes := size, kind := .TcpData {header with sequence := ack}}
          (.Ok (), publish bank flow (update ack (some tail) live))
        | some prior =>
          if prior.size_bytes = size then (.Ok (), publish bank flow live)
          else (.Err ⟨flow, ack, prior.size_bytes, size⟩,
            update flow (some (lower ack (atFlow bank flow)).dropLast) bank)) := by
  have eget := get_mut_spec flow_order flow bank ho
  unfold global borrow at eget
  cases h : lookup flow bank with
  | none => simp [atFlow, h, lower] at hlast
  | some xs =>
    have hs : atFlow bank flow = xs := by simp [atFlow, h]
    rw [hs] at hi hlast ⊢
    have es := split_spec sequence_order ack xs hi
    have hretain : Ordered (retain ack xs) := hi.filter _
    have efind := get_spec sequence_order ack _ hretain
    unfold global borrow at es efind
    obtain ⟨_, hk⟩ := List.mem_filter.mp (List.mem_of_getLast? hlast)
    have hk' : key.val < ack.val := of_decide_eq_true hk
    obtain ⟨n, en, vn, _⟩ := success (U64.sub_spec hk'.le)
    have hpartial : n.val < p.size_bytes.val := by omega
    obtain ⟨size, esize, vsize, _⟩ := success (U64.sub_spec hpartial.le)
    refine ⟨size, by omega, ?_⟩
    simp [acknowledge_segments, eget, h, es, BTreeMap.pop_last, hlast, en, hpartial, esize,
      hkind, efind]
    cases hhit : lookup ack (retain ack xs) with
    | none =>
      have eins := insert_spec sequence_order ack
        {p with size_bytes := size, kind := .TcpData {header with sequence := ack}} _ hretain
      unfold global at eins
      simp [eins]
      exact published bank flow _ ho
    | some prior =>
      by_cases heq : prior.size_bytes.val = size.val
      · simp [UScalar.eq_equiv, heq]
        exact published bank flow _ ho
      · simp [heq]

end TcpLedgerProof
