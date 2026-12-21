import Proof.Tcp.Projection

/-! No output of a send plan leaves the stream. This discharges the
end-of-segment premise for later deliveries, including retransmissions of
trimmed segments. Neither retry length nor starting offset is assumed
to be a multiple of the MSS. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std RustTime TcpHost Ledger

set_option maxHeartbeats 850000

def InStream (x : Source) (limit : ℕ) (p : Packet) : Prop :=
  p.flow = x.flow ∧ 0 < size p ∧ ∃ h, p.kind = .TcpData h ∧
    h.sequence.val + size p ≤ limit

theorem fresh_range (x : Source) (ns : List ℕ) (nxt cursor total : ℕ) (ps : List Packet)
    (pos : ∀ n ∈ ns, 0 < n) (endPos : nxt + ns.sum ≤ total)
    (sent : List.Forall₂ wire ps (fresh x.node.val x.nodes.val x.flow.val x.now.val nxt cursor ns)) :
    ∀ p ∈ ps, InStream x total p := by
  induction ns generalizing nxt cursor ps with
  | nil => cases sent; simp
  | cons n ns ih =>
    rw [fresh] at sent
    rw [List.sum_cons] at endPos
    cases sent with
    | @cons p _ ps _ w rest =>
      intro packet mem
      rcases List.mem_cons.mp mem with rfl | more
      · obtain ⟨flow, sz, hd, kind, seq⟩ := wire_fields (x := x) w
        exact ⟨flow,by rw [sz]; exact pos n (by simp),hd,kind,by rw [seq,sz]; omega⟩
      · exact ih (nxt+n) (cursor+1) ps (fun k hk => pos k (List.mem_cons_of_mem _ hk))
          (by omega) rest packet more

theorem batch_range {x : Source} {s t : Sender} {c a c' a' : U64} {ps : Packets}
    {r : Retry} {enable : Bool} {q : Queue}
    (v : Valid s) (adm : Ledger.Admitted s.highest_ack.val s.next_sequence.val q)
    (sel : Selected s q r) (b : BatchResult x s c a r enable t c' a' ps) :
    ∀ p ∈ ps.val, InStream x s.total_bytes.val p := by
  have fit := chosen_fits s v enable
  have pos := fun n hn => (fit.sizes n hn).1
  have bound : s.next_sequence.val + (chosen enable s).sum ≤ s.total_bytes.val := by
    have := fit.bytes
    have := v.sent
    unfold left at *
    omega
  have sent := b.data
  generalize ps.val = packets at sent ⊢
  cases r with
  | none => exact fresh_range x _ _ c.val _ _ pos bound sent
  | some pair =>
    obtain ⟨k,n⟩ := pair
    obtain ⟨⟨rfl,live⟩,d,mem,rfl⟩ := sel
    simp only [batch,retryOf,Option.map_some,burst] at sent
    cases sent with
    | @cons p _ tail _ w rest =>
      intro packet h
      rcases List.mem_cons.mp h with rfl | more
      · obtain ⟨flow,sz,hd,kind,seq⟩ := wire_fields (x := x) w
        refine ⟨flow,by rw [sz]; exact adm.pos _ mem,hd,kind,?_⟩
        rw [seq,sz]
        exact (within_flight adm _ mem live).trans v.sent
      · exact fresh_range x _ _ (c.val+1) _ _ pos bound rest packet more

theorem timer_later {s : Sender} {x : Source} {timer : Option Host.Timer} {reserved : Bool}
    (time : Timed s) (installed : timer.map clock = install x s reserved) :
    ∀ t ∈ timer, x.now.val < t.deadline_ns.val := by
  intro t mem
  change timer = some t at mem
  subst timer
  have en := (installs_iff x s reserved).mp (by rw [← installed]; rfl)
  rw [install_eq x s reserved en] at installed
  simp only [clock,Option.map_some,Option.some.injEq,TcpHost.Timer.mk.injEq] at installed
  rw [installed.2.2.1]
  exact Nat.lt_add_of_pos_right time.positive

end TcpProof.Host
