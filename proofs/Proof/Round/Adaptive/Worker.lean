import Proof.Round.Adaptive.RoundTwo

/-! # What the worker sends and receives in the complete run

The last batch is merged before the worker returns its six LPs. The
two messages for the spines stay pending beyond the horizon. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo none₃ v wires copies₁ copies₂ copies₃ mut_at)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem back₄ {A : Type} (a b c d e f x : A) :
    (lit [a, b, c, d, e, f]).set_opt 4#usize (some x) = lit [a, b, c, d, x, f] := by
  have small : [a, b, c, d, x, f].length ≤ Usize.max := of_eq_true (LocalCase.within 6 rfl)
  rw [Slice.set_opt, ← from_lit _ small]
  congr 1
  rw [lit_val _ rfl]
  rfl

theorem back₅ {A : Type} (a b c d e f x : A) :
    (lit [a, b, c, d, e, f]).set_opt 5#usize (some x) = lit [a, b, c, d, e, x] := by
  have small : [a, b, c, d, e, x].length ≤ Usize.max := of_eq_true (LocalCase.within 6 rfl)
  rw [Slice.set_opt, ← from_lit _ small]
  congr 1
  rw [lit_val _ rfl]
  rfl

/-- Neither spine slot can be the absent-slot sentinel of the worker index. -/
theorem below_max (n : Nat) (small : Nat.ble n 4294967294 = true) :
    (Usize.max ≤ n) = False ∧ (Usize.max < n) = False ∧ (n < Usize.max) = True := by
  have := Nat.le_of_ble_eq_true small
  have limit : n + 1 ≤ Usize.max := of_eq_true (LocalCase.within (n + 1) (Nat.ble_eq_true_of_le (by omega)))
  exact ⟨eq_false (by omega), eq_false (by omega), eq_true (by omega)⟩

value took₃ := cpu.rounds.take false true false heap timers ops wires early₁.2.1 (.Batch toSpines) solo
    (ThreadCase.after early₁.2.2 (.Batch toSpines)) by
  outside [early₁, ThreadCase.after, toSpines, data₀, data₁, finish, mut_at, back₄, back₅, below_max,
    solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃,
    List.replicate, Lists.storage]

value took₄ := cpu.rounds.take false true false heap timers ops wires took₃.2.1 finish solo (ThreadCase.after took₃.2.2 finish) by
  outside [took₃, ThreadCase.after, finish, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires,
    copies₁, copies₂, copies₃, List.replicate, Lists.storage]

theorem due₀ : cpu.rounds.ready took₀.2.1.command took₀.2.1.merged = ok (.Ok (some (.Run 101#u64 0#u64))) := by
  simp only [took₀]
  outside [go₀]

theorem due₁ : cpu.rounds.ready took₂.2.1.command took₂.2.1.merged = ok (.Ok (some (.Run 201#u64 1#u64))) := by
  simp only [took₂]
  outside [go₁]

theorem due₂ : cpu.rounds.ready took₄.2.1.command took₄.2.1.merged = ok (.Ok (some (.Finish 1#u64))) := by
  simp only [took₄]
  outside [finish]

/-- The worker runs both rounds and merges the messages sent in each. -/
theorem works : cpu.rounds.work false true false heap timers ops wires ready solo ⟨comes, [], [], []⟩ =
    ok (.Ok (), took₄.2.1, took₄.2.2) :=
  ThreadCase.takes rfl rfl took₀_eq (ThreadCase.turns due₀ round₀_eq early₀_eq
    (ThreadCase.takes rfl rfl took₁_eq (ThreadCase.takes rfl rfl took₂_eq
      (ThreadCase.turns due₁ round₁_eq early₁_eq (ThreadCase.takes rfl rfl took₃_eq
        (ThreadCase.takes rfl rfl took₄_eq (ThreadCase.stops due₂)))))))

end DispatchProof.Accept.Adaptive.Whole
