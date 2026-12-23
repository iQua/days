import Proof.Tcp.HostBase

/-! Consuming a reserved send and extending the outstanding interval.
The emitted byte count and SND.NXT start equal, as checked by
`remaining_generator_packets`. Both remain equal. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 800000

def advance (s : Sender) (seq flight id : U64) : Sender :=
  {s with next_sequence := seq, bytes_in_flight := flight, last_attempt := id}

theorem advanced_valid {s : Sender} (v : Valid s) (size seq flight id : U64)
    (endPos : s.next_sequence.val + size.val ≤ s.total_bytes.val)
    (n : seq.val = s.next_sequence.val + size.val)
    (f : flight.val = s.bytes_in_flight.val + size.val) :
    Valid (advance s seq flight id) := by
  have a := v.ack
  have b := v.flight
  exact ⟨by change s.highest_ack.val ≤ seq.val; omega, n ▸ endPos,
    by change flight.val = seq.val - s.highest_ack.val; omega, v.mss,
    Control.valid_mono v.control (by change s.next_sequence.val ≤ seq.val; omega)⟩

theorem advance_counters (node : Node) {s : Sender} (v : Valid s) (size : U64)
    (endPos : s.next_sequence.val + size.val ≤ s.total_bytes.val) :
    ∃ n f, scalar.tcp.add node s.next_sequence size = ok (.Ok n) ∧
      scalar.tcp.add node s.bytes_in_flight size = ok (.Ok f) ∧
      n.val = s.next_sequence.val + size.val ∧ f.val = s.bytes_in_flight.val + size.val := by
  have cap := fits s.total_bytes
  have flight := v.flight
  obtain ⟨n, seq, nv⟩ := add node s.next_sequence size (by omega)
  obtain ⟨f, up, fv⟩ := add node s.bytes_in_flight size (by omega)
  exact ⟨n, f, seq, up, nv, fv⟩

def reservation (g : Gen) (s : Sender) (p : Packet) (h : Header) (now : U64) : Prop :=
  Reserved (Admit.scheduled g.next_emission.status) g.next_emission.payload.val
    g.next_emission.departure_time_ns.val s.next_sequence.val p.id.val now.val
    h.sequence.val h.sent_time_ns.val h.retransmission

theorem is_scheduled (e : Emit) :
    Admit.scheduled e.status = true ↔ e.status = .Scheduled := by
  cases e.status <;> simp [Admit.scheduled]

def blocked (g : Gen) (packets bytes : U64) : Gen :=
  { g with
    packets_emitted := packets, bytes_emitted := bytes
    next_emission := {g.next_emission with status := .Blocked} }

theorem initial_send (node : Node) (now : U64) (p : Packet) (h : Header) (g : Gen)
    (s : Sender) (sourced : U64) (kind : g.kind = .Tcp s) (v : Valid s)
    (reserved : reservation g s p h now) (emitted : g.bytes_emitted = s.next_sequence)
    (whole : p.size_bytes.val = min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val))
    (count : g.packets_emitted.val < word) (source : sourced.val < word) :
    ∃ a b n f, scalar.tcp.initial node now p h g sourced =
      ok (.Ok (), stored (blocked g a n) (advance s n f p.id), b) ∧
      a.val = g.packets_emitted.val + 1 ∧ b.val = sourced.val + 1 ∧
      n.val = s.next_sequence.val + p.size_bytes.val ∧
      f.val = s.bytes_in_flight.val + p.size_bytes.val ∧ Valid (advance s n f p.id) := by
  obtain ⟨hs, hp, ht, hn, hm, hr⟩ := reserved
  have endPos : s.next_sequence.val + p.size_bytes.val ≤ s.total_bytes.val := by
    have := v.sent
    omega
  have sched := (is_scheduled g.next_emission).mp hs
  have id : g.next_emission.payload = p.id := UScalar.eq_of_val_eq hp.symm
  have dep : g.next_emission.departure_time_ns = now := UScalar.eq_of_val_eq ht.symm
  have seq : h.sequence = s.next_sequence := UScalar.eq_of_val_eq hn
  have sent : h.sent_time_ns = now := UScalar.eq_of_val_eq hm
  obtain ⟨a, pk, av⟩ := inc node g.packets_emitted count
  obtain ⟨b, src, bv⟩ := inc node sourced source
  obtain ⟨n, f, up, fly, nv, fv⟩ := advance_counters node v p.size_bytes endPos
  refine ⟨a, b, n, f, ?_, av, bv, nv, fv, advanced_valid v _ _ _ _ endPos nv fv⟩
  simp only [scalar.tcp.initial, kind, SourceProof.ne_status, SourceProof.ne_payload, sched, id,
    dep, seq, sent, hr, emitted, ne_eq, not_true_eq_false, decide_false, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, SourceProof.next_packet_checks, whole, pk, up, fly, store, src, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, advance, blocked]

theorem initial_mismatch (node : Node) (now : U64) (p : Packet) (h : Header)
    (g : Gen) (s : Sender) (sourced : U64) (kind : g.kind = .Tcp s)
    (bad : ¬reservation g s p h now) :
    scalar.tcp.initial node now p h g sourced =
      ok (.Err (.UnexpectedGeneratorEmission node p.flow p.id), g, sourced) := by
  simp only [reservation, Reserved, is_scheduled] at bad
  have status :
      (SourceProof.status g.next_emission.status ≠ SourceProof.status .Scheduled) ↔
        g.next_emission.status ≠ .Scheduled := by
    cases g.next_emission.status <;> simp [SourceProof.status]
  simp only [scalar.tcp.initial, kind, SourceProof.ne_status, SourceProof.ne_payload,
    bind_ok, decide_eq_true_eq, status, bne_iff_ne]
  split_ifs <;> try rfl
  exfalso
  apply bad
  simp_all

/-- **A first segment that the source sends is the reserved send of the specification**, from the success of the call. -/
theorem initial_sent {node : Node} {now : U64} {p : Packet} {h : Header} {g g' : Gen} {s : Sender} {sourced b : U64}
    (kind : g.kind = .Tcp s) (v : Valid s) (emitted : g.bytes_emitted = s.next_sequence)
    (run : scalar.tcp.initial node now p h g sourced = ok (.Ok (), g', b)) :
    reservation g s p h now ∧ p.size_bytes.val = min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val) ∧
    ∃ a n f, g' = stored (blocked g a n) (advance s n f p.id) ∧ a.val = g.packets_emitted.val + 1 ∧ b.val = sourced.val + 1 ∧
      n.val = s.next_sequence.val + p.size_bytes.val ∧ f.val = s.bytes_in_flight.val + p.size_bytes.val ∧
      Valid (advance s n f p.id) := by
  have res : reservation g s p h now := by
    by_contra bad
    rw [initial_mismatch node now p h g s sourced kind bad] at run
    simp at run
  have ⟨hs, hp, ht, hn, hm, hr⟩ := res
  have sched := (is_scheduled g.next_emission).mp hs
  have id : g.next_emission.payload = p.id := UScalar.eq_of_val_eq hp.symm
  have dep : g.next_emission.departure_time_ns = now := UScalar.eq_of_val_eq ht.symm
  have seq : h.sequence = s.next_sequence := UScalar.eq_of_val_eq hn
  have sent : h.sent_time_ns = now := UScalar.eq_of_val_eq hm
  simp only [scalar.tcp.initial, kind, SourceProof.ne_status, SourceProof.ne_payload, sched, id,
    dep, seq, sent, hr, emitted, ne_eq, not_true_eq_false, decide_false, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, SourceProof.next_packet_checks, bind_ok] at run
  by_cases whole : p.size_bytes.val = min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val)
  case neg =>
    rw [ite_eq_right whole] at run
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  have endPos : s.next_sequence.val + p.size_bytes.val ≤ s.total_bytes.val := by
    have := v.sent
    omega
  obtain ⟨n, f, up, fly, nv, fv⟩ := advance_counters node v p.size_bytes endPos
  by_cases count : g.packets_emitted.val < word
  case neg =>
    rw [ite_eq_left whole, overflow node g.packets_emitted 1#u64 (by simp; omega)] at run
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨a, pk, av⟩ := inc node g.packets_emitted count
  by_cases source : sourced.val < word
  case neg =>
    simp [whole, pk, up, fly, store, overflow node sourced 1#u64 (by simp; omega), core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨a', b', n', f', run', av, bv, nv, fv, valid⟩ := initial_send node now p h g s sourced kind v res emitted whole count source
  have ran : scalar.tcp.initial node now p h g sourced = ok (.Ok (), g', b) := by
    simp only [scalar.tcp.initial, kind, SourceProof.ne_status, SourceProof.ne_payload, sched, id,
      dep, seq, sent, hr, emitted, ne_eq, not_true_eq_false, decide_false, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, SourceProof.next_packet_checks, bind_ok]
    exact run
  have eq := run'.symm.trans ran
  simp only [ok.injEq, Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨res, whole, a', n', f', rfl, av, bv, nv, fv, valid⟩

end TcpProof.Host
