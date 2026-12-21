import Proof.Tcp.Charge

/-! All work for one flow at a single instant. The executor orders
arrivals before timeout events. The induction allows any number of
arrivals, timeouts and ties within a phase. Stale expiries cost nothing. -/

namespace TcpProof.Runtime

set_option maxHeartbeats 850000

inductive Tick (now : ℕ) : Point → Point → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (p : Point) : Tick now p p 0 0 0 0
  | cons {tag : Cause} {p q r : Point} {a b ac op n k : ℕ}
      (step : Move now tag p q a b) (rest : Tick now q r ac op n k)
      (phase : tag = .timeout → ac + op = 0) :
      Tick now p r (feedbackCount tag + ac) (opening tag + op) (a+n) (b+k)

variable {now : ℕ} {p q : Point} {ac op n k : ℕ}

theorem Tick.release (h : Tick now p q ac op n k) :
    p.held.toNat = q.held.toNat + op ∧ (q.held → k = 0) := by
  induction h with
  | nil p => exact ⟨rfl, fun _ => rfl⟩
  | @cons tag p m q a b ac op n k step _ _ ih =>
    have c := charge step
    obtain ⟨rem, wait⟩ := ih
    refine ⟨by have := c.openingOnce; omega, fun held => ?_⟩
    have keep : m.held = true := by
      rw [held, Bool.toNat_true] at rem
      cases val : m.held
      · rw [val, Bool.toNat_false] at rem; omega
      · rfl
    rw [c.held keep, wait held, Nat.zero_add]

theorem Tick.closed (h : Tick now p q ac op n k) (done : p.closed) :
    q.closed ∧ n = 0 ∧ k = 0 := by
  induction h with
  | nil p => exact ⟨done,rfl,rfl⟩
  | cons step _ _ ih =>
    obtain ⟨next, a, b⟩ := (charge step).closed done
    simpa [a,b] using ih next

theorem Tick.idle (h : Tick now p q ac op n k) (quiet : ac + op = 0) (off : ¬due p now) :
    p = q ∧ n = 0 ∧ k = 0 := by
  cases h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons tag p m q a b ac op n k step rest phase =>
    have loss : tag = .timeout := by
      cases tag <;> simp [feedbackCount,opening] at quiet ⊢
    exact False.elim (off ((charge step).expires loss).1)

theorem Tick.only_expiry (h : Tick now p q ac op n k) (quiet : ac + op = 0) :
    n + q.remaining ≤ p.remaining + 1 ∧ k ≤ 1 := by
  cases h with
  | nil => simp
  | @cons tag p m q a b ac op n k step rest phase =>
    have loss : tag = .timeout := by
      cases tag <;> simp [feedbackCount,opening] at quiet ⊢
    have c := charge step
    obtain ⟨_,off,work⟩ := c.expires loss
    obtain ⟨rfl,rfl,rfl⟩ := rest.idle (phase loss) off
    exact ⟨work,c.timer⟩

/-- With any arrival, a matching timeout can only spend the retry
and timer left unused by the final arrival. -/
theorem Tick.active (h : Tick now p q ac op n k) (atLeast : 0 < ac + op) :
    n + q.remaining ≤ p.remaining + 2 * (ac + op) ∧ k ≤ ac + op := by
  induction h with
  | nil => omega
  | @cons tag p m q a b ac op n k step rest phase ih =>
    have c := charge step
    have one : feedbackCount tag + opening tag = 1 := by
      cases tag <;> simp [feedbackCount,opening] at atLeast ⊢
      have := phase rfl
      omega
    have ca := c.attempts
    have cb := c.timer
    by_cases more : 0 < ac + op
    · obtain ⟨na,nb⟩ := ih more
      constructor <;> omega
    have quiet : ac + op = 0 := by omega
    by_cases live : due m now
    · obtain ⟨_, zero, limit⟩ := c.same live
      obtain ⟨na, nb⟩ := rest.only_expiry quiet
      constructor <;> omega
    · obtain ⟨rfl,rfl,rfl⟩ := rest.idle quiet live
      constructor <;> omega

theorem Tick.limit (h : Tick now p q ac op n k) {budget : ℕ}
    (acks : ac + op ≤ budget) (timer : due p now → 0 < budget) :
    n + q.remaining ≤ p.remaining + 2 * budget ∧ k ≤ budget := by
  by_cases has : 0 < ac + op
  · obtain ⟨a,b⟩ := h.active has
    constructor <;> omega
  by_cases old : due p now
  · obtain ⟨a,b⟩ := h.only_expiry (by omega)
    have := timer old
    constructor <;> omega
  obtain ⟨rfl,rfl,rfl⟩ := h.idle (by omega) old
  simp

end TcpProof.Runtime
