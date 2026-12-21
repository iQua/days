import Proof.Tcp.Segments

/-! Composition at the ACK call site and the receiving host's claim.
The stage observer can inspect the note between feedback and commit.
The queue, stage and trace storage belong to the executor. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 950000

theorem reply_claim (busy : Option U64) (pending : Bool) (ack : Packet) :
    ∃ take next, scalar.source.claim busy pending = ok (take,next) ∧
      (if take then some ack.id else none) = ready busy pending (some ack.id) ∧
      next = (pending || take) := by
  cases busy <;> cases pending <;> exact ⟨_,_,rfl,rfl,rfl⟩

theorem ack_arrival {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
    {read : L → Flow → Option S}
    (c : Contract ops view read) (l : L) (cs : Vec Cancel) (rs : Vec Record) (node : Node)
    (key : Key) (h : AckHeader) (stage full : Bool) (g : Gen) (s : Sender)
    (kind : g.kind = .Tcp s) (v : Valid s) (time : Timed s)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val (reservedSize s g.next_emission)
      (content view read l g.flow))
    (count : g.feedback.arrivals.val < word) (room : cs.length < Usize.max)
    (space : rs.length < Usize.max) :
    ∃ a t n l' cs' rs',
      let note := report node key g.flow s t a (Admit.scheduled g.next_emission.status) stage
      scalar.tcp.feedback (mode s.control) node key g.flow h stage g =
        ok (.Ok note, stored (arrived g n) t) ∧
      scalar.tcp.commit ops l cs rs node g.flow full note = ok (.Ok (),l',cs',rs') ∧
      n.val = g.feedback.arrivals.val + 1 ∧ ActionResult s t a key.time_ns.val (onAck s h key.time_ns) ∧
      Timed t ∧ Admit.Balanced t (stored (arrived g n) t).feedback ∧
      content view read l' = trimmed (content view read l) g.flow note.through ∧
      Tiled t.highest_ack.val t.next_sequence.val (reservedSize t g.next_emission)
        (content view read l' g.flow) ∧
      cs'.val = cs.val ++ (note.superseded.map (cancel node)).toList ∧
      rs'.val = rs.val ++ (if full then note.transition.toList else []) ∧
      (∀ r ∈ note.request, (∀ k ∈ r.retry, Gap t k) ∧
        ((reservedSize t g.next_emission).isSome → r.fill = false)) := by
  obtain ⟨a,t,n,step,inc,p,bal⟩ := feedback node key g.flow h stage g s kind v count
  let note := report node key g.flow s t a (Admit.scheduled g.next_emission.status) stage
  obtain ⟨l',cs',rs',cmd,eq,_,sup,log⟩ :=
    commit c l cs rs node g.flow full note s t p.state p.frame.next (retires p) tiled.adm room space
  have slot : reservedSize t g.next_emission = reservedSize s g.next_emission := by
    simp only [reservedSize,left,p.frame.total,p.frame.next,p.frame.mss]
  refine ⟨a,t,n,l',cs',rs',step,cmd,inc,p,time.feedback p,bal,eq,?_,sup,log,?_⟩
  · rw [slot]
    exact ack_record note.through (retires p) p.frame.next p.state (ordered c l g.flow) tiled eq
  · intro r plan
    have eq : request a (Admit.scheduled g.next_emission.status) = some r := plan
    refine ⟨requested_gap p eq,fun live => (Runtime.ack_move v time p r eq).2.2 ?_⟩
    unfold reservedSize at live
    split at live
    · assumption
    · contradiction

end TcpProof.Host
