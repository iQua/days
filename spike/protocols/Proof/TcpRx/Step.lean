import Proof.TcpRx.Rust
import Proof.TcpRx.Witness

namespace TcpRxProof

open Aeneas Aeneas.Std Result
open RustTcpRx.image RustTcpRx.scalar
open private Receiver Receiver.frontier Receiver.ranges LeanGuard.Days.TcpWitness.insert
  from LeanGuard.Days.TcpWitness

private theorem run_count {n top : Nat} {xs : List Span} (h : Runs n xs)
    (hb : ∀ x ∈ xs, x.2 ≤ top) : xs = [] ∨ n + xs.length ≤ top := by
  induction xs generalizing n with
  | nil => exact .inl rfl
  | cons x xs ih =>
    obtain ⟨hn, hp, ht⟩ := runs_cons.mp h
    obtain ⟨hx, hb⟩ := List.forall_mem_cons.mp hb
    right
    rw [List.length_cons]
    rcases ih ht hb with hnil | hlen
    · rw [hnil, List.length_nil]
      omega
    · omega

/-- On 64-bit targets strict gaps between u64 ranges guarantee room for
    the temporary append in Aeneas's abstract Vec length model. -/
theorem canonical_space (s : TcpReceiverState) (h64 : U64.max ≤ Usize.max)
    (hc : Runs (s.next_expected_sequence.val + 1) (s.out_of_order.val.map span)) :
    s.out_of_order.val.length < Usize.max := by
  have hb : ∀ x ∈ s.out_of_order.val.map span, x.2 ≤ U64.max := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    rw [U64.max_eq]
    exact U64.le_max y.end
  have hcount := run_count hc hb
  simp only [List.map_eq_nil_iff, List.length_map] at hcount
  rcases hcount with hnil | hlen
  · rw [hnil, List.length_nil]
    rw [U64.max_eq] at h64
    omega
  · omega

/-- Equality with the actual LeanGuard receiver, including the full ordered
    range list and the size observed at stream boundaries. Stale arrivals
    need only a matching prestate. -/
theorem receive_range_refines (s : TcpReceiverState) (r : Receiver) (a b : U64)
    (hf : s.next_expected_sequence.val = Receiver.frontier r)
    (hx : s.out_of_order.val.map span = (Receiver.ranges r).toList)
    (hactive : Receiver.frontier r < b.val →
      Runs (Receiver.frontier r + 1) (Receiver.ranges r).toList ∧
      Receiver.frontier r ≤ a.val ∧ a.val < b.val ∧
      (∀ x ∈ (Receiver.ranges r).toList, a.val < x.1 → b.val ≤ x.1) ∧
      s.out_of_order.val.length < Usize.max) :
    ∃ out, tcp_receive_range s a b = ok out ∧
      out.flow = s.flow ∧ out.ack_size_bytes = s.ack_size_bytes ∧
      out.next_expected_sequence.val =
        Receiver.frontier (LeanGuard.Days.TcpWitness.insert r a.val b.val) ∧
      out.out_of_order.val.map span =
        (Receiver.ranges (LeanGuard.Days.TcpWitness.insert r a.val b.val)).toList ∧
      out.out_of_order.val.length =
        (Receiver.ranges (LeanGuard.Days.TcpWitness.insert r a.val b.val)).size := by
  have count : ∀ (out : TcpReceiverState) (r' : Receiver),
      out.out_of_order.val.map span = (Receiver.ranges r').toList →
      out.out_of_order.val.length = (Receiver.ranges r').size := by
    intro out r' h
    rw [← List.length_map span, h, _root_.Std.TreeMap.length_toList]
  by_cases hstale : b.val ≤ Receiver.frontier r
  · rw [witness_ignore r a.val b.val hstale]
    exact ⟨s, receive_ignore s a b (.inr (by omega)), rfl, rfl, hf, hx, count s r hx⟩
  obtain ⟨hr, ha, hab, hseg, hspace⟩ := hactive (by omega)
  have valid : ∀ x ∈ s.out_of_order.val, x.start.val < x.end.val := by
    intro x hx'
    have hm : span x ∈ (Receiver.ranges r).toList := hx ▸ List.mem_map_of_mem hx'
    exact (hr.1 _ hm).2
  obtain ⟨out, eo, flow, ack, ho, hc⟩ := receive_normalizes s a b ⟨hab, by omega⟩ valid hspace
  obtain ⟨hw, hu⟩ := witness_normalizes r a.val b.val hr ha hab hseg
  have he := seen_unique ho hw (fun i => by rw [hc, hu, hx, hf])
  exact ⟨out, eo, flow, ack, he.1, he.2, count out _ he.2⟩

/-- On a live, nonempty arrival these segment conditions are both necessary
    and sufficient. They exclude exactly the noncanonical witness outputs. -/
theorem receive_active_iff (s : TcpReceiverState) (r : Receiver) (a b : U64)
    (hf : s.next_expected_sequence.val = Receiver.frontier r)
    (hx : s.out_of_order.val.map span = (Receiver.ranges r).toList)
    (hr : Canonical r) (hspace : s.out_of_order.val.length < Usize.max)
    (hab : a.val < b.val) (hnew : Receiver.frontier r < b.val) :
    (∃ out, tcp_receive_range s a b = ok out ∧
      out.next_expected_sequence.val =
        Receiver.frontier (LeanGuard.Days.TcpWitness.insert r a.val b.val) ∧
      out.out_of_order.val.map span =
        (Receiver.ranges (LeanGuard.Days.TcpWitness.insert r a.val b.val)).toList) ↔
    (Receiver.frontier r ≤ a.val ∧
      ∀ x ∈ (Receiver.ranges r).toList, a.val < x.1 → b.val ≤ x.1) := by
  constructor
  · rintro ⟨out, eo, ef, ex⟩
    have valid : ∀ x ∈ s.out_of_order.val, x.start.val < x.end.val := by
      intro x hx'
      have hm : span x ∈ (Receiver.ranges r).toList := hx ▸ List.mem_map_of_mem hx'
      exact (hr.1 _ hm).2
    obtain ⟨out', eo', _, _, ho, _⟩ := receive_normalizes s a b ⟨hab, by omega⟩ valid hspace
    have he : out' = out := ok_injective (eo'.symm.trans eo)
    rw [he, ef, ex] at ho
    exact (witness_canonical_iff r a.val b.val hr hab hnew).mp ho
  · rintro ⟨ha, hseg⟩
    obtain ⟨out, eo, _, _, ef, ex, _⟩ := receive_range_refines s r a b hf hx
      (fun _ => ⟨hr, ha, hab, hseg, hspace⟩)
    exact ⟨out, eo, ef, ex⟩

end TcpRxProof
