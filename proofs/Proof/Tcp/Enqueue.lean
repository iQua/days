import Proof.Tcp.Send

/-! The publication order at install_tcp_attempts. Publication can
stop at a failed sink. On success, readiness is decided from the queue
*after* publication, and the timer is emitted before the wakeup. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost
open EventProof (Children)

theorem install_attempts {T Q : Type} {spray : Bool} {node : image.NodeDescriptor} {now : U64}
    (sink : Sink T) (send : T → Packet → Sent × T)
    (call : Sends sink spray node now send) (ps : Packets) (initial final : T)
    (sent : enqueue send initial ps.val = (.Ok (),final))
    (queue : scalar.pfc.host.Queue Q) (q : T → Q) (busy : Option U64)
    (pending : Bool) (head : Option U64) (peek : queue.head (q final) = ok head)
    (p : event.Event) (x : Source) (s : Sender) (tm : Option Timer) (reserved : Bool)
    (time : Timed s) (eq : tm.map clock = install x s reserved) (parent : x.now = p.key.time_ns)
    (phase : p.key.phase.val < 2) (seq : U64) (out : Children)
    (room : seq.val + (order p tm (ready busy pending head)).length ≤ U64.max)
    (space : out.val.length + (order p tm (ready busy pending head)).length ≤ Usize.max) :
    let next := ready busy pending head
    scalar.tcp.publish spray sink initial node now ps.slice = ok (.Ok (),final) ∧
    scalar.tcp.wake queue (q final) busy pending = ok (next, pending || next.isSome) ∧
    ∃ seq' out', scalar.tcp.issue p.target p tm next seq out = ok (.Ok (),seq',out') ∧
      seq'.val = seq.val + (order p tm next).length ∧
      out'.val.map tagged = out.val.map tagged ++ events p.target.val seq.val (order p tm next) := by
  have later := timer_later time eq
  rw [parent] at later
  exact ⟨(publish sink send call ps.slice initial).trans (congrArg ok sent),
    wake queue _ busy pending head peek, issue p tm _ seq out later phase room space⟩

end TcpProof.Host
