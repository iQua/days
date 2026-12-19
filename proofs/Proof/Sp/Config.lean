import Proof.Sp.Certificate

/-! The checker learns the fixed class table lazily. A previously unseen
class adds a binding. It cannot change an earlier observation. -/
namespace SpSpec

open LeanGuard.Days.Sp.Semantics LeanGuard.Shared

def Config (levels : List Nat) (st : SchedulerState) : Prop :=
  (st.classCount = 0 ∨ st.classCount = levels.length) ∧
  ∀ k v : Nat, st.priorities[k]? = some v → levels[k]? = some v

theorem initial_config (levels : List Nat) (rate : Option Nat) : Config levels {rate} := by
  simp [Config]

theorem class_config {levels : List Nat} (valid : levels ≠ []) (p : LeanGuard.Days.Semantics.Packet)
    (physical : Nat) {st : SchedulerState} (prior : Config levels st) (line : Nat)
    (key : DaysExecutor.EventKey) (kind : Kind) (id : Nat) (departure rate : Option Nat) :
    ∃ next, ensureClassConfig line st
      (event key kind id levels.length (row levels p physical) departure rate) = .ok next ∧
      Config levels next ∧ next.classCount = levels.length ∧ next.queue = st.queue ∧
      next.pending = st.pending ∧ next.paused = st.paused ∧ next.rate = st.rate ∧
      next.observed = st.observed := by
  let k := p.flow % levels.length
  have positive := List.length_pos_iff.mpr valid
  have bound : k < levels.length := Nat.mod_lt _ positive
  have value : levels[k]? = some (priority levels p.flow) := by
    simp [priority, List.getD, ← show k = p.flow % levels.length from rfl,
      List.getElem?_eq_getElem bound]
  simp only [ensureClassConfig, event, row, LeanGuard.Days.Semantics.packetClass,
    show p.flow % levels.length = k from rfl]
  cases seen : st.priorities[k]? with
  | none =>
    refine ⟨{st with
      classCount := levels.length
      priorities := st.priorities.insert k (priority levels p.flow)}, ?_, ⟨.inr rfl, ?_⟩,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases prior.1 with zero | init <;>
        simp [require, pure, bind, Except.pure, Except.bind,
          Std.HashMap.get?_eq_getElem?, *]
    · intro j v h
      by_cases same : k = j
      · subst j
        simp at h
        exact h ▸ value
      · exact prior.2 j v (by simpa [Std.HashMap.getElem?_insert, same] using h)
  | some v =>
    have eq := Option.some.inj ((prior.2 k v seen).symm.trans value)
    refine ⟨{st with classCount := levels.length}, ?_, ⟨.inr rfl, prior.2⟩,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases prior.1 with zero | init <;>
      simp [require, pure, bind, Except.pure, Except.bind,
        Std.HashMap.get?_eq_getElem?, *]
    rw [← init]

end SpSpec
