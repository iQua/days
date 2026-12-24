import Proof.Round.Hpcc.Setting
import Proof.Round.Hpcc.Workers

/-! # Worker 0 of the run with HPCC, the first round

Worker 0 opens, runs its first round up to 80 ns, and takes the batch that it sent to itself: host 0 builds the first packet and starts to send it to port 3. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof
open DispatchProof.Small DispatchProof.Accept
open RoundCase (lists v)
open ThreadCase (Wire after)

namespace DispatchProof.Accept.Hpcc.Whole

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

/-- The tick of the sender. -/
def tick : event.Event := ⟨⟨0#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, .PacingTimer, 0#u64⟩
/-- The LPs of worker 0. Host 0 pins the timer packet of its queue pair. -/
noncomputable def lps₀ : List (cpu.CpuLp Lists.L Lists.L) := [⟨0#usize, ⟨0#u64, .Host, 0#u32⟩, local0, ⟨[tick], []⟩, ⟨[0#u64]⟩⟩,
  ⟨2#usize, ⟨2#u64, .Switch, 0#u32⟩, local2, ⟨[], []⟩, ⟨[]⟩⟩, ⟨3#usize, ⟨3#u64, .Switch, 1#u32⟩, local3, ⟨[], []⟩, ⟨[]⟩⟩]

kept opened₀ := cpu.rounds.open_worker lists.store.heap lists.store.map lists.search.ops 0#usize 2#usize (v lps₀) by acts [lps₀, tick]
literal began₀ := match opened₀ with | .Ok w => w | .Err _ => RoundCase.worker local2 local3
kept least₀ := cpu.rounds.least_pending lists.store.heap lists.store.map lists.search.ops began₀ by acts [began₀]
/-- The worker at the start of `work`. -/
noncomputable abbrev start₀ : cpu.rounds.Worker Lists.L Lists.L := { least₀.2 with counters := { least₀.2.counters with probes := 0#u64 } }

kept told₀ := take start₀ (.Command (.Run 80#u64 0#u64)) shares (after ⟨comes₀, [], [], []⟩ (.Command (.Run 80#u64 0#u64))) by acts [least₀]
kept round₀ := round told₀.2.1 80#u64 shares told₀.2.2 by acts [told₀, local0, tick]
kept early₀ := early round₀.2.1 80#u64 shares round₀.2.2 by acts [round₀]
/-- Port 3 has no packet at the start. -/
theorem empty₃ : local3.packets = .Small ⟨lit []⟩ := rfl
kept taken₀ := take early₀.2.1 (.Batch own₀) shares (after early₀.2.2 (.Batch own₀)) by acts [early₀, own₀, first', empty₃]

end DispatchProof.Accept.Hpcc.Whole
