import Proof.Round.Adaptive.RoundOne

/-! # The first batch enters the leaf

Both envelopes and both path choices belong to process 2. The next
round reuses the empty batch buffer. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo none₃ v wires copies₁ copies₂ copies₃ mut_at)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Updating the process at a switch slot in the worker's six-element table. -/
theorem back₂ {A : Type} (a b c d e f x : A) :
    (lit [a, b, c, d, e, f]).set_opt 2#usize (some x) = lit [a, b, x, d, e, f] := by
  have small : [a, b, x, d, e, f].length ≤ Usize.max := of_eq_true (LocalCase.within 6 rfl)
  rw [Slice.set_opt, ← from_lit _ small]
  congr 1
  rw [lit_val _ rfl]
  rfl

value took₁ := cpu.rounds.take false true false heap timers ops wires early₀.2.1 (.Batch toLeaf) solo
    (ThreadCase.after early₀.2.2 (.Batch toLeaf)) by
  outside [early₀, ThreadCase.after, toLeaf, six.event, eight.event, data₀, data₁, go₀, go₁, finish, comes,
    mut_at, back₂, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃,
    List.replicate, Lists.storage]

value took₂ := cpu.rounds.take false true false heap timers ops wires took₁.2.1 go₁ solo (ThreadCase.after took₁.2.2 go₁) by
  outside [took₁, ThreadCase.after, go₁, mut_at, back₂, solo, heap, timers, ops, Accept.containers, wires,
    ThreadCase.wires, copies₁, copies₂, copies₃, List.replicate, Lists.storage]

evaluation lp2 := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (cpu.CpuLp L L)) took₂.2.1.lps 2#usize
  using [took₂]

worker_call openBatch := cpu.rounds.Outgoing.open took₂.2.1.outgoing using [took₂]

end DispatchProof.Accept.Adaptive.Whole
