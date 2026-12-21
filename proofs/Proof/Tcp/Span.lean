import Proof.Tcp.Tick

/-! Account for a prefix of the run by consecutive absolute instants,
including instants with no work. A held source can spend the first
instant only once, even if the release itself happens later. -/

namespace TcpProof.Runtime

set_option maxHeartbeats 800000

inductive Span (arrivals : ℕ → ℕ) (earliest : ℕ) :
    ℕ → ℕ → Point → Point → ℕ → ℕ → Prop
  | nil (time : ℕ) (p : Point) : Span arrivals earliest time 0 p p 0 0
  | cons {time len : ℕ} {p q r : Point} {ac op a b n k : ℕ}
      (tick : Tick time p q ac op a b)
      (incoming : ac ≤ arrivals time)
      (schedule : 0 < op → earliest ≤ time)
      (rest : Span arrivals earliest (time+1) len q r n k) :
      Span arrivals earliest time (len+1) p r (a+n) (b+k)

def slack (xs : List ℕ) (now : ℕ) := (xs.filter (fun t => decide (now ≤ t))).length

theorem slack_step (xs : List ℕ) (now : ℕ) :
    xs.count now + slack xs (now+1) = slack xs now := by
  induction xs with
  | nil => simp [slack]
  | cons x xs ih =>
    simp only [slack, List.count_cons, beq_iff_eq, List.filter_cons, decide_eq_true_eq] at *
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem slack_le (xs : List ℕ) (now : ℕ) : slack xs now ≤ xs.length := List.length_filter_le _ _

variable {arrivals : ℕ → ℕ} {earliest time len : ℕ} {p q : Point} {n k : ℕ}

theorem Span.closed (h : Span arrivals earliest time len p q n k) (done : p.closed) :
    n = 0 ∧ k = 0 := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons tick _ _ _ ih =>
    obtain ⟨d, a, b⟩ := tick.closed done
    simpa [a,b] using ih d

theorem Span.postponed (h : Span arrivals earliest time len p q n k)
    (held : p.held) (late : time + len ≤ earliest) : k = 0 := by
  induction h with
  | nil => rfl
  | @cons time len p mid q ac op a b n k tick _ schedule _ ih =>
    obtain ⟨one, off⟩ := tick.release
    have zero : op = 0 := by by_contra ne; have := schedule (by omega); omega
    have keep : mid.held = true := by
      rw [held, Bool.toNat_true,zero,Nat.add_zero] at one
      cases t : mid.held <;> simp [t] at one ⊢
    rw [off keep, ih keep (by omega)]

/-- In a suffix, the yet-to-be-consumed first send is one independent
claim. The initial instant below supplies it. -/
theorem Span.suffix (h : Span arrivals earliest time len p q n k) (xs : List ℕ)
    (per : ∀ t, arrivals t ≤ xs.count t + 1) :
    n + q.remaining ≤ p.remaining + 2 * (len + slack xs time + p.held.toNat) ∧
    k ≤ len + slack xs time + p.held.toNat := by
  induction h with
  | nil => simp
  | @cons time len p mid q ac op a b n k tick incoming _ _ ih =>
    have split := slack_step xs time
    have hold := tick.release.1
    have traffic := per time
    obtain ⟨first, timer⟩ := tick.limit (budget := xs.count time + 1 + op)
      (by omega) (fun _ => by omega)
    obtain ⟨tail, later⟩ := ih
    constructor <;> omega

theorem Span.bound (h : Span arrivals earliest time len p q n k) (xs : List ℕ)
    (per : ∀ t, arrivals t ≤ xs.count t + 1)
    (early : p.held → arrivals time ≤ xs.count time) :
    n + q.remaining ≤ p.remaining + 2 * (len + xs.length) ∧ k ≤ len + xs.length := by
  cases h with
  | nil => simp
  | @cons time len p mid q ac op a b n k tick incoming _ rest =>
    have split := slack_step xs time
    have cap := slack_le xs time
    have hold := tick.release.1
    obtain ⟨tail, later⟩ := rest.suffix xs per
    cases status : p.held with
    | false =>
      rw [status, Bool.toNat_false] at hold
      have traffic := per time
      obtain ⟨first, timer⟩ := tick.limit (budget := xs.count time + 1)
        (by omega) (fun _ => by omega)
      constructor <;> omega
    | true =>
      rw [status, Bool.toNat_true] at hold
      have traffic := early status
      obtain ⟨first, timer⟩ := tick.limit (budget := xs.count time + op) (by omega)
        (fun h => by have := h.1; rw [status] at this; contradiction)
      constructor <;> omega

end TcpProof.Runtime
