import Proof.Round.Threads.Setting

/-! # Worker 0 runs

Lean evaluates each call of the loop. -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

set_option maxHeartbeats 40000000

/-! ## Worker 0 -/

value opened₀ := cpu.rounds.open_worker lists.store.heap lists.store.map lists.search.ops 0#usize 2#usize (v lps₀) by outside [lps₀, ThreadCase.leaves₂]
literal began₀ := match opened₀ with | .Ok w => w | .Err _ => RoundCase.worker ThreadCase.switch₂ RoundCase.switch₃
value least₀ := cpu.rounds.least_pending lists.store.heap lists.store.map lists.search.ops began₀ by outside [began₀]
/-- The worker at the start of `work`. -/
noncomputable abbrev start₀ : cpu.rounds.Worker Lists.L Lists.L := { least₀.2 with counters := { least₀.2.counters with probes := 0#u64 } }

value ran₂ := cpu.rounds.run_process process ⟨0#usize, n₂, ThreadCase.switch₂, ⟨[ThreadCase.leaves₂], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ by steps [lists]
-- Switch 2 after it started packet 13.
literal starts₂ := ran₂.2.1.transitions
/-- Switch 2 handles two events in the first round. -/
theorem ran₂' : cpu.rounds.run_process process ⟨0#usize, n₂, ThreadCase.switch₂, ⟨[ThreadCase.leaves₂], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ = ok (.Ok (2#u64, 1#u64), { ran₂.2.1 with transitions := starts₂ }, RoundCase.idle, ran₂.2.2.2) := ran₂_eq
theorem hosts₂ : ThreadCase.switch₂.hosts = .Empty := rfl
/-- Host 1 has one packet. -/
theorem packets₁ : RoundCase.host₁.packets = .Small (vec [⟨⟨8#u64, 1#u64, 1000#u64, false, .Data⟩, none, 0#u64, 0#u32, false⟩]) := rfl

value take₀ := take start₀ (.Batch batch₁) ThreadCase.owners ⟨comes₀.tail, [.Batch batch₁], [], []⟩ by outside [least₀]
value take₁ := take take₀.2.1 (.Command (.Run 13500#u64 0#u64)) ThreadCase.owners (after take₀.2.2 (.Command (.Run 13500#u64 0#u64))) by outside [take₀]
value round₀ := cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₁.2.1 13500#u64 ThreadCase.owners take₁.2.2 by
  round ran₂' hosts₂ [take₁, ran₂]
value early₀ := cpu.rounds.merge_early false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires round₀.2.1 13500#u64 ThreadCase.owners round₀.2.2 by
  outside [round₀, packets₁, Lists.same, FelProof.Live.place, RoundCase.first, EventKey.lexLE, EventProof.key]
value take₂ := take early₀.2.1 (.Command (.Run 13600#u64 1#u64)) ThreadCase.owners (after early₀.2.2 (.Command (.Run 13600#u64 1#u64))) by outside [early₀]
value round₁ := cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₂.2.1 13600#u64 ThreadCase.owners take₂.2.2 by outside [take₂]
value early₁ := cpu.rounds.merge_early false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires round₁.2.1 13600#u64 ThreadCase.owners round₁.2.2 by outside [round₁]
value take₃ := take early₁.2.1 (.Command (.Finish 0#u64)) ThreadCase.owners (after early₁.2.2 (.Command (.Finish 0#u64))) by outside [early₁]

/-- **Worker 0 runs**: it takes the batch of worker 1 early, and makes two rounds. -/
theorem runs₀ : cpu.rounds.work false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires start₀ ThreadCase.owners ⟨comes₀, [], [], []⟩ = ok (.Ok (), take₃.2.1, take₃.2.2) :=
  takes rfl rfl take₀_eq (takes rfl rfl take₁_eq (turns (by outside [take₁]) round₀_eq early₀_eq (takes rfl rfl take₂_eq (turns (by outside [take₂]) round₁_eq early₁_eq (takes rfl rfl take₃_eq (stops (by outside [take₃])))))))

-- What worker 0 tells the coordinator after each round, and at the end.
literal said₀ := take₃.2.2.said
literal reply₀ := match said₀ with | a :: _ => a | _ => silent
literal reply₁ := match said₀ with | _ :: a :: _ => a | _ => silent
literal report₀ := (⟨0#usize, take₃.2.1.lps, { take₃.2.1.counters with envelopes := take₃.2.1.outgoing.envelopes }⟩ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L))

end ThreadCase
