import Proof.Round.Threads.Setting

/-! # The two workers run -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

set_option maxHeartbeats 40000000

value opened₀ := cpu.rounds.open_worker lists.store.heap lists.store.map lists.search.ops 0#usize 2#usize (v lps₀) by
  runs [copies₁, copies₂, copies₃, lps₀, leaves₂, lists, Accept.containers, Lists.store, Lists.heap, Lists.timers]
literal began₀ := match opened₀ with | .Ok w => w | .Err _ => RoundCase.worker ThreadCase.switch₂ RoundCase.switch₃
value least₀ := cpu.rounds.least_pending lists.store.heap lists.store.map lists.search.ops began₀ by
  runs [began₀, lists, Accept.containers, Lists.store, Lists.heap, Lists.timers]

/-! ## Worker 0 -/

value ran₂ := cpu.rounds.run_process process ⟨0#usize, n₂, ThreadCase.switch₂, ⟨[ThreadCase.leaves₂], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ by steps [lists]
-- Switch 2 after it started packet 13.
literal starts₂ := ran₂.2.1.transitions

value take₀ := cpu.rounds.take false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires { least₀.2 with counters := { least₀.2.counters with probes := 0#u64 } } (.Batch batch₁) ThreadCase.owners
    ⟨comes₀.tail, [.Batch batch₁], [], []⟩ by runs [ThreadCase.wires, least₀, batch₁, mail', comes₀]
value take₁ := cpu.rounds.take false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₀.2.1 (.Command (.Run 13500#u64 0#u64)) ThreadCase.owners
    ⟨take₀.2.2.comes.tail, take₀.2.2.heard ++ [.Command (.Run 13500#u64 0#u64)], [], []⟩ by runs [ThreadCase.wires, take₀]

theorem ran₂' : cpu.rounds.run_process process ⟨0#usize, n₂, ThreadCase.switch₂, ⟨[ThreadCase.leaves₂], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ = ok (.Ok (2#u64, 1#u64), { ran₂.2.1 with transitions := starts₂ }, RoundCase.idle, ran₂.2.2.2) := ran₂_eq
theorem hosts₂ : ThreadCase.switch₂.hosts = .Empty := rfl
value round₀ := cpu.rounds.run_round false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₁.2.1 13500#u64 ThreadCase.owners take₁.2.2 by
  round ran₂' hosts₂ [take₁, ran₂]

end ThreadCase
