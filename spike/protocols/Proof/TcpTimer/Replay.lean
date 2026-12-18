import Proof.TcpTimer.Batch

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar
open LeanGuard.Days.Transport
open private Timer matchesTimer isTimer from LeanGuard.Days.TcpWitness

/-- Mixed cancellation buffers may also contain non-TCP obligations.
    The witness classifies them using the descriptor of the attempt. -/
def tcpObligation (trace : Trace) (t : SupersededTimer) : Bool :=
  (trace.packets.get? t.payload.val).any (·.kind == "tcp_data")

variable {xs ys : List Entry} {ts : List SupersededTimer} {es : List Event}

/-- The output rows are counted by the real TCP witness predicate. Each
    obligation also supplies the existential cancellation row for any
    source and old timer with the indicated identity. -/
theorem removed_rows (trace : Trace) (hs : Ordered xs) (ix : Indexed xs)
    (run : Removed xs ts es ys) :
    (es.map view).countP (isTimer trace) = ts.countP (tcpObligation trace) ∧
    ∀ t ∈ ts, ∀ (src : Source) (old : Timer), Describes t src old →
      ∃ e ∈ es, matchesTimer src old (view e) = true := by
  induction run with
  | nil xs => simp
  | @cons xs mid ys t ts e es step rest ih =>
    obtain ⟨x, hx, _, hit, rfl, rfl⟩ := removed_entry hs step
    have indexed : Indexed (xs.eraseP (eligible t)) := fun y hy =>
      ix y (List.mem_of_mem_eraseP hy)
    obtain ⟨count, each⟩ := ih (List.Pairwise.eraseP _ hs) indexed
    constructor
    · have classifies : isTimer trace (view x.2) = tcpObligation trace t := by
        simp only [eligible, candidate, Bool.and_eq_true, beq_iff_eq] at hit
        simp [isTimer, view, tcpObligation, hit.2.1.1, hit.2.2]
      rw [List.map_cons, List.countP_cons, List.countP_cons, classifies, count]
    · intro u hu src old id
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨x.2, List.mem_cons_self, ((eligible_iff id ix x hx).mp hit).1⟩
      obtain ⟨ev, hev, hmatch⟩ := each u hu src old id
      exact ⟨ev, List.mem_cons_of_mem _ hev, hmatch⟩

/-- Transport.dispatches prepends each cancellation. Given those rows,
    both the per-flow and aggregate checks in TcpWitness.check follow for
    every successful sequence of calls, including repeated identities. -/
theorem batch_refines (trace : Trace) (step : Step) (hs : Ordered xs)
    (ix : Indexed xs) (run : Removed xs ts es ys)
    (rows : step.cancelled = es.reverse.map view) :
    Ordered ys ∧ Indexed ys ∧
    step.cancelled.countP (isTimer trace) = ts.countP (tcpObligation trace) ∧
    ∀ t ∈ ts, ∀ (src : Source) (old : Timer), Describes t src old →
      step.cancelled.any (matchesTimer src old) = true := by
  obtain ⟨sorted, sub, _⟩ := counts hs run
  obtain ⟨count, each⟩ := removed_rows trace hs ix run
  refine ⟨sorted, fun x hx => ix x (sub.subset hx), ?_, ?_⟩
  · rw [rows, List.map_reverse, List.countP_reverse, count]
  intro t ht src old id
  obtain ⟨e, he, hit⟩ := each t ht src old id
  rw [rows]
  exact List.any_eq_true.mpr ⟨view e, List.mem_map_of_mem (List.mem_reverse.mpr he), hit⟩

end TcpTimerProof
