import Proof.Round.Threads.Setting

/-! # Worker 1 runs

Lean evaluates each call of the loop. -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

set_option maxHeartbeats 40000000

/-! ## Worker 1 -/

value opened₁ := cpu.rounds.open_worker lists.store.heap lists.store.map lists.search.ops 1#usize 2#usize (v lps₁) by
  outside [lps₁, leaves₃, lands₃, Lists.same, FelProof.Live.place, RoundCase.first, EventKey.lexLE, EventProof.key]
literal began₁ := match opened₁ with | .Ok w => w | .Err _ => RoundCase.worker ThreadCase.switch₂ RoundCase.switch₃
value least₁ := cpu.rounds.least_pending lists.store.heap lists.store.map lists.search.ops began₁ by outside [began₁]
/-- The worker at the start of `work`. -/
noncomputable abbrev start₁ : cpu.rounds.Worker Lists.L Lists.L := { least₁.2 with counters := { least₁.2.counters with probes := 0#u64 } }

value ran₃ := cpu.rounds.run_process process ⟨2#usize, n₃, RoundCase.switch₃, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ by steps [leaves₃, lands₃]
-- Switch 3 after it started packet 12.
literal starts₃ := ran₃.2.1.transitions
/-- Switch 3 handles two events in the first round. -/
theorem ran₃' : cpu.rounds.run_process process ⟨2#usize, n₃, RoundCase.switch₃, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩ 13500#u64 RoundCase.idle ThreadCase.owners
    ⟨v [RoundCase.empty, RoundCase.empty], v [], none, 0#u64⟩ = ok (.Ok (2#u64, 1#u64), { ran₃.2.1 with transitions := starts₃ }, RoundCase.idle, ran₃.2.2.2) := ran₃_eq
/-- Switch 3 has packets 12 and 11. -/
theorem packets₃ : starts₃.packets = .Small ⟨lit [⟨⟨12#u64, 0#u64, 1000#u64, false, .Data⟩, none, 1#u64, 0#u32, false⟩, ⟨⟨11#u64, 0#u64, 1000#u64, false, .Data⟩, none, 0#u64, 0#u32, false⟩]⟩ := rfl
theorem hosts₃ : RoundCase.switch₃.hosts = .Empty := rfl

value take₄ := take start₁ (.Command (.Run 13500#u64 0#u64)) ThreadCase.owners (after ⟨comes₁, [], [], []⟩ (.Command (.Run 13500#u64 0#u64))) by outside [least₁]
value round₂ := cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₄.2.1 13500#u64 ThreadCase.owners take₄.2.2 by
  round ran₃' hosts₃ [take₄, ran₃, leaves₃, lands₃]
value early₂ := cpu.rounds.merge_early false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires round₂.2.1 13500#u64 ThreadCase.owners round₂.2.2 by outside [round₂]
value take₅ := take early₂.2.1 (.Batch batch₀) ThreadCase.owners (after early₂.2.2 (.Batch batch₀)) by
  outside [early₂, packets₃, Lists.same, FelProof.Live.place, RoundCase.first, EventKey.lexLE, EventProof.key]

value kept₃ := scalar.TransitionState.install_packet starts₃ ⟨13#u64, 0#u64, 1000#u64, false, .Data⟩ by outside [starts₃]
-- Switch 3 with packet 13, which is on its way to it.
literal later₃ := kept₃.2
theorem hosts₃' : starts₃.hosts = .Empty := rfl
/-- The arrival of packet 13. -/
def lands₃' : Raw := ⟨⟨14000#u64, 0#u16, 2#u64, 7#u64⟩, 3#u64, .RemoteArrival, 13#u64⟩
/-- The events of switch 3 in the second round: packet 11 is due. -/
def waits₃ : List Raw := [lands₃, lands₃', leaves₃']
value ran₄ := cpu.rounds.run_process process ⟨2#usize, n₃, later₃, ⟨waits₃, []⟩, ⟨[]⟩⟩ 13600#u64 RoundCase.idle ThreadCase.owners
    ⟨⟨lit [⟨0#u64, ⟨lit []⟩, none⟩, RoundCase.empty]⟩, ⟨lit []⟩, none, 1#u64⟩ by steps [waits₃, lands₃, lands₃', leaves₃', later₃]
-- Switch 3 after packet 11 arrived.
literal ends₃ := ran₄.2.1.transitions
/-- Switch 3 handles one event in the second round. -/
theorem ran₄' : cpu.rounds.run_process process ⟨2#usize, n₃, later₃, ⟨waits₃, []⟩, ⟨[]⟩⟩ 13600#u64 RoundCase.idle ThreadCase.owners
    ⟨⟨lit [⟨0#u64, ⟨lit []⟩, none⟩, RoundCase.empty]⟩, ⟨lit []⟩, none, 1#u64⟩ = ok (ran₄.1, { ran₄.2.1 with transitions := ends₃ }, RoundCase.idle, ran₄.2.2.2) := ran₄_eq

value take₆ := take take₅.2.1 (.Command (.Run 13600#u64 1#u64)) ThreadCase.owners (after take₅.2.2 (.Command (.Run 13600#u64 1#u64))) by outside [take₅]
value round₃ := cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires take₆.2.1 13600#u64 ThreadCase.owners take₆.2.2 by
  round ran₄' hosts₃' [take₆, ran₄, lands₃]
value early₃ := cpu.rounds.merge_early false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires round₃.2.1 13600#u64 ThreadCase.owners round₃.2.2 by outside [round₃]
value take₇ := take early₃.2.1 (.Command (.Finish 0#u64)) ThreadCase.owners (after early₃.2.2 (.Command (.Finish 0#u64))) by outside [early₃]

/-- **Worker 1 runs**: it makes a round, takes the batch of worker 0, and makes another round. -/
theorem runs₁ : cpu.rounds.work false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires start₁ ThreadCase.owners ⟨comes₁, [], [], []⟩ = ok (.Ok (), take₇.2.1, take₇.2.2) :=
  takes rfl rfl take₄_eq (turns (by outside [take₄]) round₂_eq early₂_eq (takes rfl rfl take₅_eq (takes rfl rfl take₆_eq (turns (by outside [take₆]) round₃_eq early₃_eq
    (takes rfl rfl take₇_eq (stops (by outside [take₇])))))))

-- What worker 1 tells the coordinator after each round, and at the end.
literal said₁ := take₇.2.2.said
literal reply₂ := match said₁ with | a :: _ => a | _ => silent
literal reply₃ := match said₁ with | _ :: a :: _ => a | _ => silent
literal report₁ := (⟨1#usize, take₇.2.1.lps, { take₇.2.1.counters with envelopes := take₇.2.1.outgoing.envelopes }⟩ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L))

end ThreadCase
