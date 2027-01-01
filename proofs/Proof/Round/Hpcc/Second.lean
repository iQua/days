import Proof.Round.Hpcc.Worker0

/-! # Worker 0 of the run with HPCC, the second round

The second round goes up to 1096 ns. Host 0 builds the second packet and starts to send it, and port 3 gets the first packet and starts to send it on to port 4. Port 3 puts the length of its queue into
a telemetry record for port 4. `place_telemetry` puts this record into the batch for worker 1, beside the packet. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof
open DispatchProof.Small DispatchProof.Accept
open RoundCase (lists v)
open ThreadCase (Wire after takes turns stops)

namespace DispatchProof.Accept.Hpcc.Whole

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

kept told₁ := take taken₀.2.1 (.Command (.Run 1096#u64 1#u64)) shares (after taken₀.2.2 (.Command (.Run 1096#u64 1#u64))) by acts [taken₀]
kept round₁ := round told₁.2.1 1096#u64 shares told₁.2.2 by acts [told₁, round₀_state0, taken₀_state0, local3]
kept early₁ := early round₁.2.1 1096#u64 shares round₁.2.2 by acts [round₁]
/-- Port 3 has only the packet that it sends. -/
theorem holds₃ : round₁_state1.packets = .Small ⟨lit [⟨first', none, 1#u64, 0#u32, false⟩]⟩ := rfl
kept taken₁ := take early₁.2.1 (.Batch own₁) shares (after early₁.2.2 (.Batch own₁)) by acts [early₁, own₁, first', second', holds₃]
kept end₀ := take taken₁.2.1 (.Command (.Finish 1#u64)) shares (after taken₁.2.2 (.Command (.Finish 1#u64))) by acts [taken₁]

/-- **Worker 0 runs**: it makes two rounds, and after each it takes the batch that it sent to itself. -/
theorem runs₀ : cpu.rounds.work true false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires start₀ shares ⟨comes₀, [], [], []⟩ = ok (.Ok (), end₀.2.1, end₀.2.2) :=
  takes rfl rfl told₀_eq (turns (by acts [told₀]) round₀_eq early₀_eq (takes rfl rfl taken₀_eq (takes rfl rfl told₁_eq (turns (by acts [told₁]) round₁_eq early₁_eq (takes rfl rfl taken₁_eq
    (takes rfl rfl end₀_eq (stops (by acts [end₀]))))))))

-- What worker 0 tells the coordinator after each round, and at the end.
literal said₀ := end₀.2.2.said
literal reply₀ := match said₀ with | a :: _ => a | _ => ThreadCase.silent
literal reply₁ := match said₀ with | _ :: a :: _ => a | _ => ThreadCase.silent
literal report₀ := (⟨0#usize, end₀.2.1.lps, { end₀.2.1.counters with envelopes := end₀.2.1.outgoing.envelopes }⟩ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L))

end DispatchProof.Accept.Hpcc.Whole
