import Proof.Tcp.Checked

/-! The timer assumptions on entry are the comparisons in validation:
both timeouts positive, the timer at SND.UNA on a nonempty flight and
the current generation. Its attempt need not be the latest attempt. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std RustTime TcpHost

set_option maxHeartbeats 850000

structure Timed (s : Sender) : Prop where
  positive : 0 < s.rto_ns.val
  live : ∀ tm ∈ s.active_timer, 0 < tm.rto_ns.val ∧ tm.sequence = s.highest_ack ∧
    tm.generation = s.timer_generation ∧ s.highest_ack.val < s.next_sequence.val

variable {s t : Sender} {a : Action} {i : Option Input} {now : ℕ}

theorem timed_of_checks (v : Valid s) (rto : 0 < s.rto_ns.val)
    (timer : ∀ tm ∈ s.active_timer, 0 < tm.rto_ns.val ∧ tm.sequence = s.highest_ack ∧
      tm.generation = s.timer_generation ∧ 0 < s.bytes_in_flight.val) : Timed s := by
  refine ⟨rto,fun tm h => ?_⟩
  obtain ⟨pos,seq,gen,flight⟩ := timer tm h
  exact ⟨pos,seq,gen,by have := v.flight; omega⟩

theorem Timed.feedback (time : Timed s) (p : ActionResult s t a now i) : Timed t := by
  have d := p.detail
  constructor
  · cases i with
    | none => rw [show t = s from d]; exact time.positive
    | some i =>
      cases i with
      | progress =>
        rw [d.2.2.2.2]
        unfold TcpSpec.Estimator.rto TcpSpec.maxRto TcpSpec.minRto
        omega
      | duplicate => rw [d.2.2.2]; exact time.positive
      | expiry => exact False.elim d
  · intro tm h
    rw [p.timer] at h
    split at h
    · cases h
    rename_i keep
    have same : t.highest_ack = s.highest_ack := by
      cases i with
      | none => rw [show t = s from d]
      | some i =>
        cases i with
        | progress => exact False.elim (keep rfl)
        | duplicate => exact d.1
        | expiry => exact False.elim d
    rw [same,p.frame.generation,p.frame.next]
    exact time.live tm h

theorem Timed.advance (time : Timed s) (n f id : U64) (mono : s.next_sequence.val ≤ n.val) :
    Timed (Host.advance s n f id) := by
  refine ⟨time.positive,fun tm h => ?_⟩
  obtain ⟨pos,seq,gen,live⟩ := time.live tm h
  exact ⟨pos,seq,gen,live.trans_le mono⟩

theorem Timed.batch {x : Source} {c a c' a' : U64} {ps : Packets}
    {r : Retry} {fill : Bool} (time : Timed s) (b : BatchResult x s c a r fill t c' a' ps) :
    Timed t := by
  have mono : s.next_sequence.val ≤ t.next_sequence.val := by rw [b.seq]; omega
  exact b.frame.symm ▸ time.advance t.next_sequence t.bytes_in_flight t.last_attempt mono

theorem Timed.install {x : Source} {reserved : Bool} {timer : Option Host.Timer}
    (time : Timed s) (eq : timer.map clock = Host.install x s reserved) :
    Timed (armed s timer) := by
  cases timer with
  | none => exact time
  | some tm =>
    have en := (installs_iff x s reserved).mp (by rw [← eq]; rfl)
    rw [install_eq x s reserved en] at eq
    simp only [clock,Option.map_some,Option.some.injEq,TcpHost.Timer.mk.injEq] at eq
    refine ⟨time.positive, ?_⟩
    intro r h
    have same : r = tm := (Option.some.inj h).symm
    subst r
    exact ⟨by rw [eq.2.2.2.2]; exact time.positive, UScalar.eq_of_val_eq eq.2.1, rfl, en.2.2⟩

theorem Timed.expired {tm : Host.Timer} {rto : U64} (time : Timed s)
    (was : s.active_timer = some tm) (backoff : rto.val = TcpSpec.backoff tm.rto_ns.val)
    (c : Controller) : Timed (Host.expired s c rto) := by
  refine ⟨?_,by simp [Host.expired]⟩
  have := (time.live tm was).1
  change 0 < rto.val
  rw [backoff,TcpSpec.backoff,TcpSpec.maxRto]
  omega

end TcpProof.Host
