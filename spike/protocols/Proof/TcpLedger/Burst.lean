import Proof.TcpLedger.Contexts

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger RustTcpLedger.image RustTcpLedger.tcp_ledger
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Ledger Flow Flow.state Flow.ledger Flow.sent State State.ack State.next
  State.control allowance send from LeanGuard.Days.TcpWitness

/-- No future keys, except a possible reserved initial descriptor at next
    with exactly the size the witness permits for that send. -/
def Ready (src : Source) (s : State) (w : Ledger) : Prop :=
  ∀ k p, w[k]? = some p → k ≤ State.next s ∧ (k = State.next s → p.bytes = allowance src s)

/-- Each Rust descriptor represents the corresponding witness attempt. -/
def Attempt (R : PacketDescriptor → Packet → Prop) (flow : U64)
    (p : PacketDescriptor) (q : Packet) : Prop :=
  p.flow = flow ∧ ∃ h, p.kind = .TcpData h ∧ q.sequence = some h.sequence.val ∧
    p.size_bytes.val = q.bytes ∧ R {p with ecn_marked := false} q

/-- One successful call of the extracted helper for every descriptor. -/
def Seeds (bank : Bank) : List PacketDescriptor → Bank → Prop
  | [], out => out = bank
  | p :: ps, out => ∃ mid, seed_segment bank p = ok (.Ok (), mid) ∧ Seeds mid ps out

private abbrev Frame := State × Ledger × Nat × Bool × Bool

private def Safe (src : Source) (q : Packet) (s : Frame) (step : ForInStep Frame) : Prop :=
  ∃ next key, step = .yield next ∧ q.sequence = some key ∧
    next.2.1 = s.2.1.insert key q ∧ Ready src next.1 next.2.1 ∧
    ∀ e ∈ s.2.1.toList, e.1 = key → e.2.bytes = q.bytes

private theorem fresh_safe (src : Source) (q : Packet) (s t : Frame)
    (hr : Ready src s.1 s.2.1) (hs : q.sequence = some (State.next s.1))
    (hb : q.bytes = allowance src s.1) (hp : 0 < allowance src s.1)
    (hn : State.next t.1 = State.next s.1 + allowance src s.1)
    (hw : t.2.1 = s.2.1.insert (State.next s.1) q) :
    Safe src q s (.yield t) := by
  refine ⟨t, _, rfl, hs, hw, ?_, ?_⟩
  · intro k p h
    rw [hw, _root_.Std.TreeMap.getElem?_insert] at h
    simp only [compare_eq_iff_eq] at h
    have hbound : k ≤ State.next s.1 := by
      split at h
      · omega
      · exact (hr k p h).1
    exact ⟨by omega, fun he => by omega⟩
  · rintro ⟨k, p⟩ hm he
    rw [_root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some] at hm
    exact ((hr k p hm).2 he).trans hb.symm

private theorem retry_safe (src : Source) (q : Packet) (s t : Frame)
    (hr : Ready src s.1 s.2.1) (hs : q.sequence = some (State.ack s.1))
    (hb : q.bytes = ((s.2.1.get? (State.ack s.1)).map (·.bytes)).getD 0)
    (hp : 0 < ((s.2.1.get? (State.ack s.1)).map (·.bytes)).getD 0)
    (hn : State.next t.1 = State.next s.1) (ha : allowance src t.1 = allowance src s.1)
    (hw : t.2.1 = s.2.1.insert (State.ack s.1) q) :
    Safe src q s (.yield t) := by
  rw [_root_.Std.TreeMap.get?_eq_getElem?] at hb hp
  cases h : s.2.1[State.ack s.1]? with
  | none => simp [h] at hp
  | some old =>
    simp [h] at hb
    refine ⟨t, _, rfl, hs, hw, ?_, ?_⟩
    · intro k p hm
      rw [hw, _root_.Std.TreeMap.getElem?_insert] at hm
      simp only [compare_eq_iff_eq] at hm
      rw [hn, ha]
      split at hm
      · next he =>
        subst k
        have heq := Option.some.inj hm
        subst p
        exact ⟨(hr _ old h).1, fun e => hb.trans ((hr _ old h).2 e)⟩
      · exact hr k p hm
    · rintro ⟨k, p⟩ hm he
      change k = State.ack s.1 at he
      subst k
      rw [_root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some, h] at hm
      rw [← Option.some.inj hm]
      exact hb.symm

variable {R : PacketDescriptor → Packet → Prop} {flow : U64} {src : Source}

private theorem seed_loop {body : Packet → Frame → Except String (ForInStep Frame)}
    {bank : Bank} {s t : Frame} {ps : List PacketDescriptor} {qs : List Packet}
    (hs : forIn qs s body = .ok t)
    (ho : Ordered bank) (hl : Paired R (atFlow bank flow) s.2.1.toList)
    (hr : Ready src s.1 s.2.1) (hp : List.Forall₂ (Attempt R flow) ps qs)
    (hstep : ∀ q s step, Ready src s.1 s.2.1 → body q s = .ok step → Safe src q s step) :
    ∃ out, Seeds bank ps out ∧ Ordered out ∧ Paired R (atFlow out flow) t.2.1.toList ∧
      Ready src t.1 t.2.1 ∧ ∀ other, other ≠ flow → atFlow out other = atFlow bank other := by
  induction hp generalizing bank s with
  | nil =>
    have heq : s = t := Except.ok.inj hs
    subst t
    exact ⟨bank, rfl, ho, hl, hr, fun _ _ => rfl⟩
  | @cons p q ps qs hp _ ih =>
    rw [List.forIn_cons, accepted_bind] at hs
    obtain ⟨step, he, hs⟩ := hs
    obtain ⟨u, key, rfl, hseq, hu, hready, hsizes⟩ := hstep q s step hr he
    obtain ⟨hf, header, hk, hq, hb, hpacket⟩ := hp
    have hkey := Option.some.inj (hseq.symm.trans hq)
    subst key
    rw [← hf] at hl
    obtain ⟨mid, em, hm, hpaired, hother⟩ :=
      seed_insert_refines R bank s.2.1 p header q ho hl hk hb hpacket hsizes
    rw [hf, ← hu] at hpaired
    obtain ⟨out, eo, ho', hl', hr', hother'⟩ := ih hs hm hpaired hready
    refine ⟨out, ⟨mid, em, eo⟩, ho', hl', hr', ?_⟩
    intro other hne
    exact (hother' other hne).trans (hother other (by rwa [hf]))

/-- Projection of an accepted witness burst onto the ledger. This covers
    both retransmissions and fresh sends, including a reserved first packet.
    The descriptor list is supplied, as the sender allocates it inline. -/
theorem seed_send_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (flow : U64) (src : Source) (now : Nat) (f g : Flow)
    (ps : List PacketDescriptor) (qs : List Packet) (retry fill : Bool)
    (accepted : send src now f qs retry fill = .ok g)
    (ho : Ordered bank) (hl : Paired R (atFlow bank flow) (Flow.ledger f).toList)
    (hr : Ready src (Flow.state f) (Flow.ledger f))
    (hp : List.Forall₂ (Attempt R flow) ps qs) :
    ∃ out, Seeds bank ps out ∧ Ordered out ∧ Paired R (atFlow out flow) (Flow.ledger g).toList ∧
      Ready src (Flow.state g) (Flow.ledger g) ∧
      ∀ other, other ≠ flow → atFlow out other = atFlow bank other := by
  simp only [send, accepted_bind] at accepted
  obtain ⟨final, hloop, hend⟩ := accepted
  have heq : Flow.ledger g = final.2.1 ∧ Flow.state g = final.1 := by
    split at hend
    · simp [throw, throwThe] at hend
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hend
      subst g
      exact ⟨rfl, rfl⟩
  rw [heq.1, heq.2]
  refine seed_loop hloop ho hl hr hp ?_
  rintro q ⟨state, w, n, retransmit, fresh⟩ step hready he
  cases retransmit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true,
    Bool.not_false, Bool.false_or, Bool.true_or] at he
  · split at he
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hseq := beq_iff_eq.mp h.1.2
      have hb := beq_iff_eq.mp h.1.1.1.2
      have hpos := of_decide_eq_true h.1.1.1.1.2
      split at he <;> simp only [Pure.pure, Except.pure, Except.ok.injEq] at he <;>
        subst step <;> exact fresh_safe src q _ _ hready hseq hb hpos rfl rfl
    · simp [throw, throwThe, accepted_bind] at he
  · split at he
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hseq := beq_iff_eq.mp h.1.2
      have hb := beq_iff_eq.mp h.1.1.1.2
      have hpos := of_decide_eq_true h.1.1.1.1.2
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at he
      subst step
      exact retry_safe src q _ _ hready hseq hb hpos rfl rfl rfl
    · simp [throw, throwThe] at he

end TcpLedgerProof
