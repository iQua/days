import Proof.Credit.Units

/-! The ready preview on a credited switch output. The discipline chooses
the physical winner first. The grant is tested on that winner only, so a
shortage never lets a smaller packet bypass it. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec

abbrev PacketRead (T : Type) :=
  core.ops.function.FnOnce T PayloadId (core.result.Result PacketDescriptor ExecutionError)
abbrev TrialRead (T : Type) :=
  core.ops.function.FnOnce T Unit (core.result.Result (Option PacketDescriptor) ExecutionError)

def proposal (w : PacketDescriptor) : Nat × Nat := (w.id.val, w.size_bytes.val)

variable {Fair T1 T2 : Type} {read : PacketRead T1} {trial : TrialRead T2}

/-- An empty queue has nothing to signal, with or without a grant. -/
theorem next_empty (out : Option CreditEgressState) (kind : model.SchedulerKind Fair)
    (p : T1) (t : T2) : credit.next read trial none out kind p t = ok (.Ok none) := rfl

/-- An output without a grant of its own signals any waiting label. -/
theorem next_open (head : Option PayloadId) (kind : model.SchedulerKind Fair) (p : T1) (t : T2) :
    credit.next read trial head none kind p t = ok (.Ok head) ∧
      head.map UScalar.val = CreditSpec.next none (head.map UScalar.val) none := by
  cases head <;> exact ⟨rfl, rfl⟩

private theorem decide_fit (c : CreditEgressState) (w : PacketDescriptor)
    (hq : 0 < c.unit_bytes.val) (positive : 0 < w.size_bytes.val) :
    ∃ n r, c.packet_units w.size_bytes = ok n ∧
      core.bool.Bool.then_some (c.available_credits >= n) w.id = ok r ∧
      r.map UScalar.val = eligible (balance c) (some (proposal w)) ∧
      (c.available_credits = 0#u64 → r = none) := by
  obtain ⟨n, units, value⟩ := egress_units c w.size_bytes hq
  have le := cost_le hq w.size_bytes.val c.available_credits.val
  rw [← value] at le
  refine ⟨n, if c.available_credits >= n then some w.id else none, units,
    by simp only [core.bool.Bool.then_some]; split <;> simp_all, ?_, ?_⟩
  · simp only [ge_iff_le, UScalar.le_equiv, eligible, proposal, balance, Option.bind_some, ← le]
    split_ifs <;> simp
  · intro zero
    have : ¬ n.val ≤ c.available_credits.val := by
      rw [le, zero]; simp; omega
    simp [ge_iff_le, UScalar.le_equiv, this]

/-- Head-serving disciplines (FIFO, strict priority, WFQ) keep their
waiters in service order. The physical head is the winner. -/
theorem next_head (c : CreditEgressState) (kind : model.SchedulerKind Fair) (id : PayloadId)
    (w : PacketDescriptor) (p : T1) (t : T2) (hq : 0 < c.unit_bytes.val)
    (serves : scheduler_serves_head kind = ok true)
    (get : read.call_once p id = ok (.Ok w)) (positive : 0 < w.size_bytes.val) :
    ∃ r, credit.next read trial (some id) (some c) kind p t = ok (.Ok r) ∧
      r.map UScalar.val = CreditSpec.next (some (balance c)) (some id.val) (some (proposal w)) := by
  obtain ⟨n, r, units, fit, eq, short⟩ := decide_fit c w hq positive
  by_cases zero : c.available_credits = 0#u64
  · refine ⟨none, by simp [credit.next, zero], ?_⟩
    rw [CreditSpec.next, ← eq, short zero]
  · refine ⟨r, ?_, eq⟩
    simp only [credit.next, zero, ↓reduceIte, serves, bind_ok, get, units, fit,
      core.result.Result.Insts.CoreOpsTry.branch]

/-- Round-robin disciplines run a trial on a copy of the scheduler. Only
its winner is tested against the grant. No trial winner means no token. -/
theorem next_trial (c : CreditEgressState) (kind : model.SchedulerKind Fair) (id : PayloadId)
    (winner : Option PacketDescriptor) (p : T1) (t : T2) (hq : 0 < c.unit_bytes.val)
    (serves : scheduler_serves_head kind = ok false)
    (run : trial.call_once t () = ok (.Ok winner)) (positive : ∀ w ∈ winner, 0 < w.size_bytes.val) :
    ∃ r, credit.next read trial (some id) (some c) kind p t = ok (.Ok r) ∧
      r.map UScalar.val = CreditSpec.next (some (balance c)) (some id.val) (winner.map proposal) := by
  by_cases zero : c.available_credits = 0#u64
  · refine ⟨none, by simp [credit.next, zero], ?_⟩
    cases winner with
    | none => rfl
    | some w =>
      have := positive w rfl
      simp [CreditSpec.next, eligible, proposal, balance, zero]
      omega
  · cases winner with
    | none =>
      exact ⟨none, by simp [credit.next, zero, serves, run, core.result.Result.Insts.CoreOpsTry.branch], rfl⟩
    | some w =>
      obtain ⟨n, r, units, fit, eq, _⟩ := decide_fit c w hq (positive w rfl)
      refine ⟨r, ?_, eq⟩
      simp only [credit.next, zero, ↓reduceIte, serves, bind_ok, run, units, fit,
        Bool.false_eq_true, core.result.Result.Insts.CoreOpsTry.branch]

end CreditProof
