import Proof.Time.Service

namespace ServiceProof

open Aeneas.Std (U64)
open EventProof LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.transmit LeanGuard.Days.LinkReplay.route
  LeanGuard.Days.LinkReplay.forward LeanGuard.Days.LinkReplay.physical
  LeanGuard.Days.LinkReplay.checkOrigin from LeanGuard.Days.LinkReplay

private theorem bind_ok {α β : Type} (m : Except String α) (f : α → Except String β) (y : β) :
    (m >>= f) = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem guard_ok (line : Nat) (b : Bool) (msg : String) (u : Unit) :
    LeanGuard.Shared.require line b msg = .ok u ↔ b = true := by
  cases u
  cases b <;> simp [LeanGuard.Shared.require, Pure.pure, Except.pure, throw]

/-- Flow and route agreement at just this hop. No uniqueness or
    injectivity requirement on the whole network. -/
def Route (net : Network) (q : Queue) (p : Packet) (hop target : Nat) : Prop :=
  ∃ f, lookup net.flows p.flow "flow" = .ok f ∧
    (LeanGuard.Days.LinkReplay.route p f)[hop]? = some q.link ∧
    (match (LeanGuard.Days.LinkReplay.route p f)[hop + 1]? with
      | some id => ∃ l, lookup net.links id "next hop" = .ok l ∧ l.source = target
      | none => (if LeanGuard.Days.LinkReplay.forward p then f.target else f.source) = target)

def Allows (net : Network) (cs : Channels) (q : Queue) (p : Packet)
    (hop target start arrival : Nat) : Prop :=
  LeanGuard.Days.LinkReplay.physical p = true ∧ Route net q p hop target ∧
    ∃ bound, lookup cs.delays (q.link, target) "physical channel" = .ok bound ∧
      start + bound ≤ arrival

variable {s : Service} {before out : Children} {d a next last : U64}

theorem transmit_iff (sent : Sent s before d a next last out)
    (net : Network) (cs : Channels) (q : Queue) (l : RunLink) (p : Packet) (line : Nat)
    (origin : l.source = s.parent.target.val) (rate : l.rate = s.link.rate_bps.val)
    (delay : l.delay = s.link.propagation_ns.val) (size : p.bytes = s.bytes.val)
    (payload : p.payload = s.payload.val) :
    LeanGuard.Days.LinkReplay.transmit net cs q l p s.hop s.start.val s.seq.val line =
        .ok ((s.pair d a next).map Recorded.witness) ↔
      Allows net cs q p s.hop s.target.val s.start.val a.val := by
  obtain ⟨due, dest, count, _, _⟩ := sent_result sent
  simp only [LeanGuard.Days.LinkReplay.transmit, size, payload, origin, rate, delay, ← due,
    ← dest, Service.pair, Service.done, Service.arrival, List.map_cons, List.map_nil,
    Recorded.witness, witness, witnessKey, witnessKind, count,
    show (1#u16).val = 1 from rfl, show (0#u16).val = 0 from rfl,
    Pure.pure, Except.pure, Allows, Route]
  cases read : lookup net.flows p.flow "flow" with
  | error => simp [Bind.bind, Except.bind]
  | ok f =>
    simp only [bind_ok, guard_ok, Bool.and_eq_true, beq_iff_eq, Except.ok.injEq,
      exists_eq_left', exists_const]
    cases h : (LeanGuard.Days.LinkReplay.route p f)[s.hop + 1]? <;>
      simp only [bind_ok, guard_ok, decide_eq_true_eq, Except.ok.injEq, exists_eq_left',
        exists_const, List.cons.injEq, LeanGuard.Shared.Witness.Event.mk.injEq, true_and,
        and_true]
    · constructor
      · rintro ⟨⟨slot, valid⟩, bound, channel, delay, dest⟩
        exact ⟨valid, ⟨slot, dest⟩, bound, by rwa [dest] at channel, delay⟩
      · rintro ⟨valid, ⟨slot, dest⟩, bound, channel, delay⟩
        exact ⟨⟨slot, valid⟩, bound, by rwa [dest], delay, dest⟩
    · constructor
      · rintro ⟨⟨slot, valid⟩, nextLink, link, bound, channel, delay, dest⟩
        exact ⟨valid, ⟨slot, nextLink, link, dest⟩, bound, by rwa [dest] at channel, delay⟩
      · rintro ⟨valid, ⟨slot, nextLink, link, dest⟩, bound, channel, delay⟩
        exact ⟨⟨slot, valid⟩, nextLink, link, bound, by rwa [dest], delay, dest⟩

end ServiceProof
