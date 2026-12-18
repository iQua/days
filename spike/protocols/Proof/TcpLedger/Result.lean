import Proof.TcpLedger.Burst
import Proof.TcpRx.History

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger.image RustTcpLedger.tcp_ledger
open RustTcpRx.image RustTcpRx.scalar
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Ledger Flow Flow.state Flow.ledger State State.next State.control allowance
  LeanGuard.Days.TcpWitness.initial retire from LeanGuard.Days.TcpWitness

private theorem allowance_first (src : Source) (s : State) (hn : State.next s = 0)
    (hc : src.size ≤ (State.control s).cwndBytes) :
    allowance src s = min src.size src.total := by
  have h : min src.size src.total ≤ (State.control s).cwndBytes :=
    (Nat.min_le_left _ _).trans hc
  simp [allowance, hn, Nat.not_lt.mpr h, min_eq_left h]

/-- Both gated and scheduled initializations establish the burst invariant. -/
theorem initial_ready (src : Source) (start : Option (Event × Packet)) (f : Flow)
    (hsize : src.size ≤ maxU64)
    (accepted : LeanGuard.Days.TcpWitness.initial src start = .ok f) :
    Ready src (Flow.state f) (Flow.ledger f) := by
  simp only [LeanGuard.Days.TcpWitness.initial, accepted_bind] at accepted
  obtain ⟨algo, _, ha⟩ := accepted
  cases start with
  | none =>
    simp only at ha
    split at ha
    · simp [throw, throwThe] at ha
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ha
      subst f
      intro k p h
      change (∅ : Ledger)[k]? = some p at h
      simp at h
  | some pair =>
    rcases pair with ⟨e, p⟩
    simp only at ha
    split at ha
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hbytes : p.bytes = min src.size src.total := beq_iff_eq.mp h.1.1.1.2
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at ha
      subst f
      intro k q hq
      change ((∅ : Ledger).insert 0 p)[k]? = some q at hq
      simp only [_root_.Std.TreeMap.getElem?_insert, compare_eq_iff_eq] at hq
      split at hq
      · next heq =>
        subst k
        have e := Option.some.inj hq
        subst q
        refine ⟨Nat.le_refl _, fun _ => ?_⟩
        rw [hbytes]
        symm
        apply allowance_first src _ rfl
        change src.size ≤ (initialSnapshot algo src.size).cwndBytes
        cases algo <;> simp [initialSnapshot, saturatingMul, saturatingU64]
        omega
      · simp at hq
    · simp [throw, throwThe] at ha

/-- Outstanding and delivered segments belong to a common segmentation.
    A segment may be absent from either collection or repeated verbatim. -/
def Compatible (w : Ledger) (xs : List TcpReceiveRange) : Prop :=
  ∀ e ∈ w.toList, ∀ x ∈ xs,
    (e.1 = x.start.val ∧ e.1 + e.2.bytes = x.end.val) ∨
      e.1 + e.2.bytes ≤ x.start.val ∨ x.end.val ≤ e.1

private theorem prefix_aligned {w : Ledger} {xs : List TcpReceiveRange}
    {ack : Nat} {pending : List TcpRxProof.Span}
    (hc : Compatible w xs) (hr : TcpRxProof.Runs (ack + 1) pending)
    (he : ∀ i, TcpRxProof.Seen ack pending i ↔ TcpRxProof.Covers (xs.map TcpRxProof.span) i) :
    Aligned ack w.toList := by
  intro e hm hk
  by_contra! hlt
  obtain ⟨z, hz, hz₁, hz₂⟩ := (he e.1).mp (.inl hk)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  change x.start.val ≤ e.1 at hz₁
  change e.1 < x.end.val at hz₂
  have hp := hc e hm x hx
  have hh : TcpRxProof.Covers (xs.map TcpRxProof.span) ack :=
    ⟨TcpRxProof.span x, List.mem_map_of_mem hx, show x.start.val ≤ ack by omega,
      show ack < x.end.val by omega⟩
  have hs := ((he ack).mpr hh).resolve_left (Nat.lt_irrefl _)
  have := TcpRxProof.covers_floor hr hs
  omega

/-- Compose the actual receiver and ACK ledger helpers. A compatible
    arrival history forces the cumulative ACK onto a segment boundary,
    even after arbitrary reordering, losses, and exact retransmissions. -/
theorem acknowledge_history_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (w : Ledger) (s : TcpReceiverState) (xs : List TcpReceiveRange)
    (ho : Ordered bank) (h : Paired R (atFlow bank s.flow) w.toList)
    (h64 : U64.max ≤ Usize.max) (hf : s.next_expected_sequence.val = 0)
    (hx : s.out_of_order.val = [])
    (hp : ∀ x ∈ xs, x.start.val < x.end.val)
    (hd : xs.Pairwise (fun x y => x = y ∨ x.end.val ≤ y.start.val ∨ y.end.val ≤ x.start.val))
    (hc : Compatible w xs) :
    ∃ rx out w', xs.foldlM (fun t x => tcp_receive_range t x.start x.end) s = ok rx ∧
      acknowledge_segments bank s.flow rx.next_expected_sequence = ok (.Ok (), out) ∧
      retire w rx.next_expected_sequence.val = .ok w' ∧
      Ordered out ∧ Paired R (atFlow out s.flow) w'.toList ∧
      ∀ other, other ≠ s.flow → atFlow out other = atFlow bank other := by
  obtain ⟨rx, er, _, _, ef, ex, hr, he⟩ :=
    TcpRxProof.receive_history_refines s xs h64 hf hx hp hd
  have aligned := prefix_aligned hc (by rw [ef, ex]; exact hr) he
  obtain ⟨out, w', eo, ew, _, hordered, hp', hother⟩ :=
    acknowledge_refines R bank s.flow rx.next_expected_sequence w ho h aligned
  exact ⟨rx, out, w', er, eo, ew, hordered, hp', hother⟩

end TcpLedgerProof
