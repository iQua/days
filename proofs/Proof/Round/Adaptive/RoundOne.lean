import Proof.Round.Adaptive.Batches
import Proof.Round.Adaptive.Rest

/-! # First worker round up to 101 ns

The host sends two packets. Its first completion hands TxReady to the
next handler without putting the event back on the heap. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo none₃ v wires copies₁ copies₂ copies₃)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

worker_call hostDone := cpu.rounds.next_event heap timers ops ran5.2.1 none 101#u64 using [ran5]

theorem host_runs :
    cpu.rounds.run_process lpProcess lp0 101#u64 none₃ solo Reno.Whole.quiet =
      ok (.Ok (5#u64, 1#u64), hostDone.2, none₃, ran5.2.2.2) :=
  turns next1_eq ran1_eq rfl rfl
    (turns next2_eq ran2_eq rfl rfl
      (turns next3_eq ran3_eq rfl rfl
        (turns next4_eq ran4_eq rfl rfl
          (turns next5_eq ran5_eq rfl rfl (ends hostDone_eq)))))

theorem hosts₀ : lp0.transitions.hosts = lp0.transitions.hosts := rfl

value round₀ := cpu.rounds.run_round false true false heap timers ops wires took₀.2.1 101#u64 solo took₀.2.2 by
  round host_runs hosts₀ [took₀, heap, timers, ops, wires, solo, lp0, Reno.Whole.quiet, search,
    ran5, hostDone, copies₁, copies₂, copies₃, List.replicate]

value early₀ := cpu.rounds.merge_early false true false heap timers ops wires round₀.2.1 101#u64 solo round₀.2.2 by
  outside [round₀, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃,
    List.replicate, Lists.storage]

end DispatchProof.Accept.Adaptive.Whole
