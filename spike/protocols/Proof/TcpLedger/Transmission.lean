import Proof.TcpLedger.Attempts

namespace TcpSendProof

open Aeneas.Std Result RustTcp.tcp
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Flow Flow.state Flow.ledger Flow.sent Flow.mk State State.ack State.next State.control
  State.last State.mk State.srtt State.variation State.rto State.timer State.generation
  allowance send from LeanGuard.Days.TcpWitness

def settle (src : Source) (f : Flow) : Flow :=
  let s := Flow.state f
  let flight := State.next s - State.ack s
  let status := if State.ack s = src.total then "finished" else "blocked"
  Flow.mk s {Flow.sent f with
    bytes := State.next s, outstanding := flight, unacked := flight, status} (Flow.ledger f)

def push (f : Flow) (p : Packet) (seq n : Nat) (retry : Bool) : Flow :=
  let s := Flow.state f
  let next := if retry then State.next s else State.next s + n
  let count := (Flow.sent f).packets
  let packets := if retry then count else count + 1
  Flow.mk (State.mk (State.control s) next (State.ack s) p.payload (State.generation s)
    (State.srtt s) (State.variation s) (State.rto s) (State.timer s))
    {Flow.sent f with packets} ((Flow.ledger f).insert seq p)

theorem stop_send (src : Source) (now : Nat) (f : Flow) (fill : Bool)
    (stop : fill = true → allowance src (Flow.state f) = 0) :
    send src now f [] false fill = .ok (settle src f) := by
  cases fill <;> simp [send, settle, stop, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem fresh_send (src : Source) (now : Nat) (f : Flow) (p : Packet) (rest : List Packet)
    (seq : p.sequence = some (State.next (Flow.state f)))
    (n : p.bytes = allowance src (Flow.state f)) (positive : 0 < p.bytes)
    (time : p.sentTime = some now) (retry : p.retransmission = some false) :
    send src now f (p :: rest) false true =
    send src now (push f p (State.next (Flow.state f)) p.bytes false) rest false
      (decide ((State.control (Flow.state f)).phase ≠ .fastRecovery)) := by
  simp only [send, List.forIn_cons, Bool.false_eq_true, Bool.false_or, Bool.true_and,
    ↓reduceIte, ← n, time, seq, retry, positive, decide_true, beq_self_eq_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, push]
  cases h : (State.control (Flow.state f)).phase <;> rfl

theorem retry_send (src : Source) (now : Nat) (f : Flow) (p : Packet) (rest : List Packet)
    (fill : Bool) (seq : p.sequence = some (State.ack (Flow.state f)))
    (n : ∃ old, (Flow.ledger f)[State.ack (Flow.state f)]? = some old ∧ old.bytes = p.bytes)
    (positive : 0 < p.bytes) (time : p.sentTime = some now) (retry : p.retransmission = some true) :
    send src now f (p :: rest) true fill =
    send src now (push f p (State.ack (Flow.state f)) p.bytes true) rest false fill := by
  obtain ⟨old, found, size⟩ := n
  simp only [send, List.forIn_cons, Bool.true_or, Bool.true_and,
    ↓reduceIte, _root_.Std.TreeMap.get?_eq_getElem?, found, Option.map_some, Option.getD_some,
    size, time, seq, retry, positive, decide_true, beq_self_eq_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, push]
  rfl

end TcpSendProof
