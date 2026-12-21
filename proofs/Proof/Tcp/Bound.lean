import Proof.Tcp.Scan

/-! The validator's trigger allowance bounds *demand* in every prefix,
including the final operation before its checked additions. No premise
on the number of transmissions, installations or duplicate ACKs. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Admit Host

set_option maxHeartbeats 850000

/-- A source is held for a scheduled first send or a stage dependency.
The latter has passed the validator's unreleased-stage check. -/
structure Entry (g : Gen) (s : Sender) (held : Bool) (a : Acks) : Prop where
  finished : done g.next_emission.status → s.total_bytes.val ≤ s.highest_ack.val
  reserved : scheduled g.next_emission.status → held
  stage : held → scheduled g.next_emission.status = false →
    validate.tcp.unreleased g s a = ok (.Ok ())

def earliest (e : Emit) : ℕ := if scheduled e.status then e.departure_time_ns.val else 0

/-- The per-flow projection of an inclusive run. D1 provides the FEL
order and source targeting. Q1 supplies the final egress services, and
S1 may open an unreleased stage. The span need only reach the end of
the prefix under inspection. An empty FEL has no work. -/
inductive Run (stop : U64) (e : Emit) (imp : List Arrival) (p : Point) :
    Option U64 → Point → ℕ → ℕ → Prop
  | idle : Run stop e imp p none p 0 0
  | active {first : U64} {prop len n k : ℕ} {services : List Service}
      {lookup : event.EventKey → Option event.Event} {q : Point}
      (channel : Channel first.val prop imp services lookup)
      (horizon : len ≤ stop.val - first.val + 1)
      (history : Span (traffic stop.val prop imp services) (earliest e)
        first.val len p q n k) :
      Run stop e imp p (some first) q n k

variable {stop : U64} {f : Option U64} {g : Gen} {s : Sender} {held : Bool}
  {a : Acks} {q : Point} {imp : List Arrival} {n k : ℕ}

theorem Entry.no_preload (entry : Entry g s held a) (counts_eq : counts a = index stop.val imp)
    (h : held) (unscheduled : scheduled g.next_emission.status = false) :
    (index stop.val imp).total = 0 := by
  obtain ⟨r,run,good,_⟩ := unreleased g s a
  rw [entry.stage h unscheduled, ok.injEq] at run
  rw [← counts_eq, counts, (good.mp run.symm).2]
  rfl

def attemptLimit (s : Sender) (e : Emit) (triggers : ℕ) : ℕ :=
  if done e.status ∨ s.total_bytes.val ≤ s.highest_ack.val then 0
  else TcpStream.attemptBound (remaining s) triggers

theorem runtime_bound (entry : Entry g s held a) (counts_eq : counts a = index stop.val imp)
    (order : ordered imp) (within : Within stop f)
    (run : Run stop g.next_emission imp (point s held) f q n k) :
    let lim := budget stop f g.next_emission.status a
    n ≤ attemptLimit s g.next_emission lim ∧ k ≤ installations s g.next_emission stop lim := by
  cases run with
  | idle => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @active first prop len n k services lookup q channel horizon history =>
    intro lim
    have early := within first rfl
    obtain ⟨xs, num, per, release⟩ := tickets channel order (scheduled g.next_emission.status)
      held (entry.no_preload counts_eq)
    have size : len + xs.length ≤ lim := by
      rw [num, ← counts_eq]
      exact Nat.add_le_add_right horizon _
    obtain ⟨tx,tm⟩ := history.bound xs per release
    change n + q.remaining ≤ remaining s + 2 * (len + xs.length) at tx
    by_cases closed : s.total_bytes.val ≤ s.highest_ack.val
    · obtain ⟨rfl,rfl⟩ := history.closed (decide_eq_true closed)
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    have active := mt entry.finished closed
    simp only [attemptLimit, installations, TcpStream.installBound, TcpStream.installs, active,
      closed, Bool.false_eq_true, false_or, ↓reduceIte, TcpStream.attemptBound]
    refine ⟨by omega, ?_⟩
    have lt := not_le.mp closed
    by_cases late : scheduled g.next_emission.status ∧ stop.val < g.next_emission.departure_time_ns.val
    · have delay : first.val + len ≤ earliest g.next_emission := by
        simp only [earliest,late.1,↓reduceIte]
        omega
      have zero := history.postponed (entry.reserved late.1) delay
      rw [zero]
      exact Nat.zero_le _
    · have ok : (scheduled g.next_emission.status &&
          decide (stop.val < g.next_emission.departure_time_ns.val)) = false := by
        exact Bool.eq_false_iff.mpr (fun h => late (by simpa using h))
      simpa [lt,ok] using tm.trans size

end TcpProof.Runtime
