import Proof.Round.Adaptive.Uplinks

/-! # Second worker round up to the inclusive stop at 200 ns

The leaf compares the loads before each enqueue. It sends the second
packet to a different spine at the same time as the first completion. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo none₃ v wires copies₁ copies₂ copies₃)
open DispatchProof.Accept.Reno.Whole (mut_at)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

worker_call leafDone := cpu.rounds.next_event heap timers ops ran10.2.1 none 201#u64 using [ran10]

theorem leaf_runs :
    cpu.rounds.run_process lpProcess lp2 201#u64 none₃ solo openBatch =
      ok (.Ok (5#u64, 0#u64), leafDone.2, none₃, ran10.2.2.2) :=
  turns next6_eq ran6_eq rfl rfl
    (turns next7_eq ran7_eq rfl rfl
      (turns next8_eq ran8_eq rfl rfl
        (turns next9_eq ran9_eq rfl rfl
          (turns next10_eq ran10_eq rfl rfl (ends leafDone_eq)))))

theorem hosts₂ : lp2.transitions.hosts = lp2.transitions.hosts := rfl

value round₁ := cpu.rounds.run_round false true false heap timers ops wires took₂.2.1 201#u64 solo took₂.2.2 by
  round leaf_runs hosts₂ [took₂, mut_at, back₂, heap, timers, ops, wires, solo, lp2, openBatch, search,
    ran10, leafDone, copies₁, copies₂, copies₃, List.replicate]

value early₁ := cpu.rounds.merge_early false true false heap timers ops wires round₁.2.1 201#u64 solo round₁.2.2 by
  outside [round₁, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃,
    List.replicate, Lists.storage]

end DispatchProof.Accept.Adaptive.Whole
