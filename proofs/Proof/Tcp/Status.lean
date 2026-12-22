import Proof.Tcp.Resources

/-! Read the status cases from V. The only arguments for a blocked
sender are a successful unreleased-stage validation or the positive
flight of the active-timer check. In particular, the normalization and
runtime proofs require no extra restriction on overlapping packets. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime Bank Ledger

set_option maxHeartbeats 800000

/-- The four successful arms of the TCP generator status match in
validate.rs. The Boolean says whether a first emission is still due. -/
inductive StatusCheck (g : Gen) (s : Sender) (a : Admit.Acks) : Bool → Prop
  | scheduled (enabled : g.next_emission.status = .Scheduled) (off : s.active_timer = none)
      (left : s.next_sequence.val < s.total_bytes.val) : StatusCheck g s a true
  | stage (blocked : g.next_emission.status = .Blocked)
      (okStage : validate.tcp.unreleased g s a = ok (.Ok ())) : StatusCheck g s a true
  | live (blocked : g.next_emission.status = .Blocked)
      (flight : 0 < s.bytes_in_flight.val) : StatusCheck g s a false
  | finished (done : g.next_emission.status = .Finished)
      (acked : s.highest_ack = s.total_bytes) : StatusCheck g s a false

variable {g : Gen} {s : Sender} {a : Admit.Acks} {held : Bool}

theorem StatusCheck.entry (h : StatusCheck g s a held) : Runtime.Entry g s held a := by
  cases h with
  | scheduled eq => constructor <;> simp [eq,Admit.done,Admit.scheduled]
  | stage eq call => constructor <;> simp [eq,Admit.done,Admit.scheduled,call]
  | live eq => constructor <;> simp [eq,Admit.done,Admit.scheduled]
  | finished eq acked => constructor <;> simp [eq,Admit.done,Admit.scheduled,acked]

theorem StatusCheck.before_start (h : StatusCheck g s a held)
    (diff : held ≠ Admit.scheduled g.next_emission.status) :
    Admit.Pristine g s ∧ a.total = 0#u64 := by
  cases h with
  | stage _ call =>
    obtain ⟨_,run,yes,_⟩ := Admit.unreleased g s a
    rw [call,ok.injEq] at run
    exact yes.mp run.symm
  | scheduled eq | live eq | finished eq => simp [eq,Admit.scheduled] at diff

theorem StatusCheck.no_flight (h : StatusCheck g s a held) (v : Valid s)
    (empty : s.highest_ack.val = s.next_sequence.val) :
    s.next_sequence.val = 0 ∨ s.next_sequence = s.total_bytes ∨
      Admit.scheduled g.next_emission.status = true := by
  cases h with
  | scheduled eq => exact Or.inr (Or.inr (by rw [eq]; rfl))
  | stage eq call =>
    have pristine := (StatusCheck.stage eq call).before_start (by rw [eq]; decide)
    exact Or.inl (by rw [pristine.1.2.2.2.1]; rfl)
  | live _ flight => have := v.flight; omega
  | finished _ acked => exact Or.inr (Or.inl ((UScalar.eq_of_val_eq empty.symm).trans acked))

/-- The scheduled metadata, length and ID checks are scalar comparisons.
The packet loop ranges over the actual generator's subsequence of the
packet table. -/
theorem source_of_checks {P : Type} {pk : Next P D} {p : P} {ps : List Packet}
    (v : Valid s) (h : StatusCheck g s a held)
    (pos : ∀ d ∈ ps, 0 < size d)
    (ids : ∀ x ∈ ps, ∀ y ∈ ps, x.id = y.id → x = y)
    (scheduled : g.next_emission.status = .Scheduled →
      ∃ d ∈ ps, ∃ hd, d.kind = .TcpData hd ∧ d.flow = g.flow ∧
        d.id = g.next_emission.payload ∧ hd.sequence = s.next_sequence ∧
        d.size_bytes.val = min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val))
    (it : Reads pk p (ps.filter (fun d => decide (d.flow = g.flow))))
    (test : validate.tcp.sequences pk s g.next_emission p = ok (.Ok ())) :
    SourceImage g s ps := by
  obtain ⟨r,call,all⟩ := Admit.sequences s g.next_emission it
  rw [test,ok.injEq] at call
  refine ⟨pos,fun d mem flow => all.mp call.symm _ (List.mem_filter.mpr ⟨mem,decide_eq_true flow⟩),
    h.no_flight v,?_,ids⟩
  intro enabled
  obtain ⟨d,mem,hd,kind,flow,id,seq,len⟩ := scheduled ((is_scheduled _).mp enabled)
  exact ⟨d,mem,⟨flow,hd,kind,congrArg UScalar.val seq⟩,id,len⟩

end TcpProof.Host
