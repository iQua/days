import Proof.Tcp.Commit
import Proof.Dispatch.Contracts

/-! # The one TCP timer identity pushed by an ACK, in the `Shown.pushed` shape

`scalar::tcp::commit` (`executor/src/scalar/tcp.rs`) appends to the host's
own buffer of superseded timers. On the extracted code it appends exactly
the optional request built from the disarmed timer: zero or one
`SupersededTimer` naming this node, the timer's attempt and its
deadline. This is the `pushed` field of `Shown` for the TCP feedback
path with `req` that option. The RoCE pacing push and their mutual
exclusion in `host_remote_arrival` remain unbound. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger
open Aeneas.Std.alloc.vec (Vec)

/-- The request a disarmed TCP timer becomes, by named fields. -/
def _root_.DispatchProof.tcpRequest (node : event.NodeId) (timer : Timer) : scalar.SupersededTimer :=
  { target := node, payload := timer.attempt, deadline_ns := timer.deadline_ns }

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Bank.Flow → Option S}

theorem _root_.DispatchProof.tcp_commit_request (c : Bank.Contract ops view read) (l : L)
    (cs : Vec Cancel) (rs : Vec Record) (node : Node) (f : Bank.Flow)
    (full : Bool) (note : Note) (s t : Sender) (v : Valid t) (next : t.next_sequence = s.next_sequence)
    (ack : Retires s t note.through)
    (adm : Ledger.Admitted s.highest_ack.val s.next_sequence.val (Bank.content view read l f))
    (room : cs.length < Usize.max) (space : rs.length < Usize.max) :
    ∃ l' cs' rs', scalar.tcp.commit ops l cs rs node f full note = ok (.Ok (), l', cs', rs') ∧
      cs'.val = cs.val ++ (note.superseded.map (DispatchProof.tcpRequest node)).toList ∧
      (note.superseded.map (DispatchProof.tcpRequest node)).toList.length ≤ 1 := by
  obtain ⟨l', cs', rs', run, _, _, pushed, _⟩ :=
    commit c l cs rs node f full note s t v next ack adm room space
  refine ⟨l', cs', rs', run, ?_, ?_⟩
  · rw [pushed]; rfl
  · cases note.superseded <;> simp

end TcpProof.Host
