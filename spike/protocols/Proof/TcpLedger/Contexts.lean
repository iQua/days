import Proof.TcpLedger.Insert

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger RustTcpLedger.image RustTcpLedger.tcp_ledger
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Ledger Flow Flow.state Flow.ledger State.ack State.next
  LeanGuard.Days.TcpWitness.initial feedback retire from LeanGuard.Days.TcpWitness

theorem accepted_bind {α β : Type} {m : Except String α} {f : α → Except String β} {x : β} :
    (m >>= f) = .ok x ↔ ∃ y, m = .ok y ∧ f y = .ok x := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem initial_ledger (src : Source) (e : Event) (p : Packet) (f : Flow)
    (accepted : LeanGuard.Days.TcpWitness.initial src (some (e, p)) = .ok f) :
    p.sequence = some 0 ∧ Flow.ledger f = (∅ : Ledger).insert 0 p := by
  simp only [LeanGuard.Days.TcpWitness.initial, accepted_bind] at accepted
  obtain ⟨algo, _, ha⟩ := accepted
  split at ha
  · next h =>
    simp only [Bool.and_eq_true] at h
    have hseq : p.sequence = some 0 := beq_iff_eq.mp h.1.1.2
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at ha
    subst f
    exact ⟨hseq, rfl⟩
  · simp [throw, throwThe] at ha

/-- A successful fresh-image initialization supplies the exact reference
    ledger for the Rust seed operation. -/
theorem seed_initial_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (p : PacketDescriptor) (header : TcpDataHeader)
    (src : Source) (e : Event) (q : Packet) (f : Flow)
    (accepted : LeanGuard.Days.TcpWitness.initial src (some (e, q)) = .ok f)
    (ho : Ordered bank) (hempty : atFlow bank p.flow = [])
    (hk : p.kind = .TcpData header) (hseq : q.sequence = some header.sequence.val)
    (hb : p.size_bytes.val = q.bytes) (hr : R {p with ecn_marked := false} q) :
    ∃ out, seed_segment bank p = ok (.Ok (), out) ∧ Ordered out ∧
      Paired R (atFlow out p.flow) (Flow.ledger f).toList ∧
      ∀ other, other ≠ p.flow → atFlow out other = atFlow bank other := by
  obtain ⟨h₀, hledger⟩ := initial_ledger src e q f accepted
  have hs := Option.some.inj (hseq.symm.trans h₀)
  rw [hledger, ← hs]
  apply seed_insert_refines R bank (∅ : Ledger) p header q ho _ hk hb hr
  · change ∀ e ∈ ([] : Entries), _
    simp
  · rw [hempty]
    exact .nil

private theorem feedback_ledger (src : Source) (step : Step) (p : Packet)
    (f g : Flow) (rows rest : List Row) (retry fill : Bool) (ack : Nat)
    (hp : step.packet = some p) (ha : p.ack = some ack)
    (ht : step.row.event.kind ≠ "timeout")
    (hnew : State.ack (Flow.state f) < ack)
    (hflight : State.next (Flow.state f) ≠ State.ack (Flow.state f))
    (accepted : feedback src f step rows = .ok (g, rest, retry, fill)) :
    retire (Flow.ledger f) ack = .ok (Flow.ledger g) := by
  have hlt := Nat.not_lt_of_le hnew.le
  have hne := beq_eq_false_iff_ne.mpr (Ne.symm hnew.ne)
  simp only [feedback, hp, ha, Option.getD_some, beq_eq_false_iff_ne.mpr ht, hlt,
    beq_eq_false_iff_ne.mpr hflight, hne, decide_false, Bool.false_or, Bool.and_false,
    Bool.false_eq_true, ite_false] at accepted
  cases rows with
  | nil => contradiction
  | cons row rest' =>
    cases he : p.echoTime with
    | none =>
      simp [he, throw, throwThe, accepted_bind] at accepted
    | some sent =>
      simp only [he, accepted_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at accepted
      obtain ⟨_, _, _, _, _, _, live, hret, hg, _⟩ := accepted
      subst g
      exact hret

/-- The witness's fresh ACK check implies segment alignment. For this
    branch no separate boundary-ACK premise is needed. -/
theorem acknowledge_feedback_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (flow ack : U64) (src : Source) (step : Step) (p : Packet)
    (f g : Flow) (rows rest : List Row) (retry fill : Bool)
    (ho : Ordered bank) (h : Paired R (atFlow bank flow) (Flow.ledger f).toList)
    (hp : step.packet = some p) (ha : p.ack = some ack.val)
    (ht : step.row.event.kind ≠ "timeout")
    (hnew : State.ack (Flow.state f) < ack.val)
    (hflight : State.next (Flow.state f) ≠ State.ack (Flow.state f))
    (accepted : feedback src f step rows = .ok (g, rest, retry, fill)) :
    ∃ out, acknowledge_segments bank flow ack = ok (.Ok (), out) ∧ Ordered out ∧
      Paired R (atFlow out flow) (Flow.ledger g).toList ∧
      ∀ other, other ≠ flow → atFlow out other = atFlow bank other := by
  have hret := feedback_ledger src step p f g rows rest retry fill ack.val hp ha ht hnew hflight accepted
  have hal : Aligned ack.val (Flow.ledger f).toList := by
    by_contra hbad
    rw [retire_partial _ _ hbad] at hret
    contradiction
  obtain ⟨out, w, eo, ew, _, hordered, hm, hother⟩ :=
    acknowledge_refines R bank flow ack (Flow.ledger f) ho h hal
  have hw := Except.ok.inj (ew.symm.trans hret)
  subst w
  exact ⟨out, eo, hordered, hm, hother⟩

end TcpLedgerProof
