import Proof.Bbr.First
import Proof.Dispatch.OnSpec.BbrHistory
import Proof.Tcp.Initial

/-!
# The history of an accepted flow begins

* `fresh_dormant`: a sender that passes the comparison of the validator is `Dormant`, before its first packet. This is so for a flow that
  starts at once and for a stage that waits.
* `first_packet`: if the event that starts the flow also sends its first packet, the sender is `Dormant` with this packet. `begins` goes on
  from both.
-/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result Protocols RustTime
open BbrProof BbrProof.Host
open SackProof (controlOf)

variable {a : Rows}

/-- **An accepted sender that has sent nothing.** The premises are those of `BbrProof.fresh_opens`. -/
theorem fresh_dormant (run : validate.bbr.fresh a.tcp a.board a.row = ok true)
    (accepted : bbr.accept a.tcp.mss_bytes a.tcp.total_bytes a.row.initial_rtt_ns = ok (.Ok ()))
    (octets : 0 < a.tcp.total_bytes.val) (memory : a.tcp.total_bytes.val + 5 ≤ Usize.max)
    (good : SackProof.Ring.Good a.board.ranges) (store : Ring a.row.packets 0 0) : Dormant a false :=
  have ⟨opens, timer, armed⟩ := fresh_opens run accepted octets memory good store
  ⟨opens, timer, armed⟩

/-! ## The first packet of a flow that starts at once -/

/-- **The event that starts a flow sends its first packet** (`tcp::initial`), and `host_bbr` then calls the step `Start`. `emitted` says
that the generator has counted no octets. It is a check of the validator for all TCP flows. -/
theorem first_packet {node : event.NodeId} {now : U64} {p : Packet} {h : image.TcpDataHeader} {g' : Generator} {sourced sourced' : U64}
    (d : Dormant a false) (kind : a.gen.kind = .Tcp a.tcp) (emitted : a.gen.bytes_emitted.val = 0)
    (run : scalar.tcp.initial node now p h a.gen sourced = ok (.Ok (), g', sourced')) :
    ∃ t', g'.kind = .Tcp t' ∧ Dormant { a with gen := g', tcp := t' } true ∧ g'.flow = a.gen.flow ∧
      h.sequence.val = 0 ∧ h.retransmission = false ∧ h.sent_time_ns.val = now.val ∧
      p.size_bytes.val = min a.tcp.mss_bytes.val a.tcp.total_bytes.val ∧
      g'.packets_emitted.val = a.gen.packets_emitted.val + 1 ∧ g'.bytes_emitted.val = p.size_bytes.val ∧ sourced'.val = sourced.val + 1 ∧
      t'.last_attempt = p.id := by
  have o := d.opens
  have una := o.una
  have nxt : a.tcp.next_sequence.val = 0 := o.nxt
  have flight := o.flight
  have valid : TcpProof.Host.Valid a.tcp := by
    refine ⟨by omega, by omega, by omega, o.admitted.1, ?_⟩
    have c := o.control
    cases e : a.tcp.control with
    | Cubic _ => rw [e] at c; cases c
    | Dctcp _ _ => rw [e] at c; cases c
    | Reno r =>
      rw [e] at c
      have c : TcpProof.renoOf r = { TcpSpec.Reno.initial a.tcp.mss_bytes.val with
          phase := .avoidance, cwnd := min (10 * a.tcp.mss_bytes.val) (max (2 * a.tcp.mss_bytes.val) 14600) } := by injection c
      rw [show TcpProof.controlOf (.Reno r) = .reno (TcpProof.renoOf r) from rfl, c]
      exact ⟨o.admitted.1, rfl, Nat.zero_le _⟩
  obtain ⟨res, whole, x, n, f, eq, v1, v2, v3, v4, -⟩ :=
    TcpProof.Host.initial_sent kind valid (UScalar.eq_of_val_eq (by rw [emitted, nxt])) run
  obtain ⟨-, -, -, hn, hm, hr⟩ := res
  rw [nxt, Nat.sub_zero] at whole
  rw [nxt, Nat.zero_add] at v3
  refine ⟨TcpProof.Host.advance a.tcp n f p.id, by rw [eq]; rfl, ?_, by rw [eq]; rfl, by rw [← nxt]; exact hn, hr, hm, whole, by rw [eq]; exact v1,
    by rw [eq]; exact v3, v2, rfl⟩
  refine ⟨⟨o.admitted, o.octets, o.memory, o.control, una, ?_, ?_, o.estimate, o.rto, o.good, o.empty, o.zero, o.first, o.store⟩, d.timer, d.armed⟩
  · show n.val = min _ _
    rw [v3, whole]; rfl
  · show f.val = n.val
    rw [v4, v3, flight, nxt]; omega

end DispatchProof.OnSpec.Bbr
