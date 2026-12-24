import Proof.Tcp.Feedback

/-! The attempt and the absolute deadline jointly identify a live timer.
Only a hit consumes it. Backoff uses the expired value, independently of
the current RTT estimator. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 800000

abbrev Expiry := event.Event
abbrev Hit := Bank.Flow × U64 × Record

def clock (t : Timer) : TcpHost.Timer :=
  ⟨t.attempt.val, t.sequence.val, t.deadline_ns.val, t.generation.val, t.rto_ns.val⟩

def fires (e : Expiry) (g : Gen) : Bool :=
  match g.kind with
  | .Tcp s => s.active_timer.any (fun t => matchesExpiry e.payload.val e.key.time_ns.val (clock t))
  | _ => false

theorem match_eq (e : Expiry) (t : Timer) :
    matchesExpiry e.payload.val e.key.time_ns.val (clock t) = true ↔
      t.attempt = e.payload ∧ t.deadline_ns = e.key.time_ns := by
  simp [matchesExpiry, clock, UScalar.eq_equiv]

theorem timeout_miss (g : Gen) (node : Node) (e : Expiry) (miss : fires e g = false) :
    scalar.tcp.timeout g node e = ok (none, g) := by
  cases k : g.kind <;> simp only [scalar.tcp.timeout, k]
  rename_i s
  cases atimer : s.active_timer with
  | none => rfl
  | some t =>
    simp only [fires, k, atimer, Option.any, ← Bool.not_eq_true, match_eq] at miss
    simp only [SourceProof.ne_payload, bind_ok, decide_eq_true_eq, bne_iff_ne]
    split_ifs <;> first | rfl | exact False.elim (miss ⟨by tauto, by tauto⟩)

def expired (s : Sender) (c : Controller) (rto : U64) : Sender :=
  {s with
    duplicate_acks := 0#u64, recovery_high_sequence := s.next_sequence
    active_timer := none, rto_ns := rto, control := c}

def loss (node : Node) (e : Expiry) (g : Gen) (s t : Sender) : Hit :=
  (g.flow, s.highest_ack, entry node e.key g.flow s t (.Timeout s.bytes_in_flight s.next_sequence))

structure LossResult (g : Gen) (node : Node) (e : Expiry) (r : Hit) (g' : Gen) : Prop where
  effect : ∃ s t c rto,
    g.kind = .Tcp s ∧ s.active_timer = some t ∧
    t.attempt = e.payload ∧ t.deadline_ns = e.key.time_ns ∧
    r = loss node e g s (expired s c rto) ∧
    g' = {g with kind := .Tcp (expired s c rto)} ∧
    rto.val = TcpSpec.backoff t.rto_ns.val ∧
    controlOf c = (controlOf s.control).timeout s.bytes_in_flight.val s.next_sequence.val ∧
    Valid (expired s c rto)

/-- **The timer sends the segment that `TcpHost.again` names**: `r.2.1` is the byte that the
handler sends again. -/
theorem LossResult.again {g g' : Gen} {node : Node} {e : Expiry} {r : Hit} (l : LossResult g node e r g') :
    ∃ s, g.kind = .Tcp s ∧ TcpHost.again s.highest_ack.val s.next_sequence.val false
      (.expiry s.bytes_in_flight.val s.next_sequence.val) = some r.2.1.val := by
  obtain ⟨s, _, _, _, kind, _, _, _, rfl, _⟩ := l.effect
  exact ⟨s, kind, rfl⟩

theorem backed_off (t : Timer) :
    (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add t.rto_ns t.rto_ns)
      tcp.MAX_RTO_NS).val = TcpSpec.backoff t.rto_ns.val := by
  have cap : tcp.MAX_RTO_NS.val = TcpSpec.maxRto := by simp [tcp.MAX_RTO_NS, TcpSpec.maxRto]
  rw [core.cmp.impls.OrdU64.min_val, sat_add_val, cap]
  unfold TcpSpec.backoff TcpSpec.sat TcpSpec.maxRto TcpSpec.word
  omega

def Good (g : Gen) : Prop := ∀ s, g.kind = .Tcp s → Valid s

theorem timeout (g : Gen) (node : Node) (e : Expiry) (good : Good g) (hit : fires e g = true) :
    ∃ r g', scalar.tcp.timeout g node e = ok (some r, g') ∧ LossResult g node e r g' := by
  unfold fires at hit
  cases k : g.kind <;> rw [k] at hit <;> try contradiction
  rename_i s
  cases atimer : s.active_timer with
  | none => simp [atimer] at hit
  | some t =>
    simp only [atimer, Option.any, match_eq] at hit
    obtain ⟨id, time⟩ := hit
    have v := good s k
    obtain ⟨b, c, run, set, val⟩ := timeout_refines s.control s.bytes_in_flight e.key.time_ns
      s.next_sequence v.control.1
    let rto := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add t.rto_ns t.rto_ns) tcp.MAX_RTO_NS
    have valid : Valid (expired s c rto) := by
      refine ⟨v.ack, v.sent, v.flight, v.mss, ?_⟩
      simp only [expired, val]
      exact Control.timeout_valid v.control _ _ (le_refl _)
    refine ⟨loss node e g s (expired s c rto), {g with kind := .Tcp (expired s c rto)}, ?_,
      ⟨s, t, c, rto, k, atimer, id, time, rfl, rfl, backed_off t, val, valid⟩⟩
    simp only [scalar.tcp.timeout, k, atimer, SourceProof.ne_payload, id, time, ne_eq,
      not_true_eq_false, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      run, set, lift, bind_ok, expired, loss, entry, rto]

end TcpProof.Host
