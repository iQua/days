import Proof.Round.Hpcc.Second

/-! # Worker 1 of the run with HPCC

Worker 1 has nothing to do in the two rounds. After the second one it takes the batch with the first packet and its telemetry record. `merge_batch` installs the record at port 4, and then it puts the packet
and its arrival there. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof
open DispatchProof.Small DispatchProof.Accept
open RoundCase (lists v)
open ThreadCase (Wire after takes turns stops)

namespace DispatchProof.Accept.Hpcc.Whole

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

/-- The LPs of worker 1. None has an event. -/
noncomputable def lps₁ : List (cpu.CpuLp Lists.L Lists.L) := [⟨1#usize, ⟨1#u64, .Host, 1#u32⟩, local1, ⟨[], []⟩, ⟨[]⟩⟩,
  ⟨4#usize, ⟨4#u64, .Switch, 2#u32⟩, local4, ⟨[], []⟩, ⟨[]⟩⟩, ⟨5#usize, ⟨5#u64, .Switch, 3#u32⟩, local5, ⟨[], []⟩, ⟨[]⟩⟩]

kept opened₁ := cpu.rounds.open_worker lists.store.heap lists.store.map lists.search.ops 1#usize 2#usize (v lps₁) by acts [lps₁]
literal began₁ := match opened₁ with | .Ok w => w | .Err _ => RoundCase.worker local4 local5
kept least₁ := cpu.rounds.least_pending lists.store.heap lists.store.map lists.search.ops began₁ by acts [began₁]
/-- The worker at the start of `work`. -/
noncomputable abbrev start₁ : cpu.rounds.Worker Lists.L Lists.L := { least₁.2 with counters := { least₁.2.counters with probes := 0#u64 } }

kept told₂ := take start₁ (.Command (.Run 80#u64 0#u64)) shares (after ⟨comes₁, [], [], []⟩ (.Command (.Run 80#u64 0#u64))) by acts [least₁]
kept round₂ := round told₂.2.1 80#u64 shares told₂.2.2 by acts [told₂]
kept early₂ := early round₂.2.1 80#u64 shares round₂.2.2 by acts [round₂]
kept told₃ := take early₂.2.1 (.Command (.Run 1096#u64 0#u64)) shares (after early₂.2.2 (.Command (.Run 1096#u64 0#u64))) by acts [early₂]
kept round₃ := round told₃.2.1 1096#u64 shares told₃.2.2 by acts [told₃]
kept early₃ := early round₃.2.1 1096#u64 shares round₃.2.2 by acts [round₃]
-- The telemetry record enters worker 1.
kept taken₂ := take early₃.2.1 (.Batch across) shares (after early₃.2.2 (.Batch across)) by acts [early₃, across, record, first', local4]
kept end₁ := take taken₂.2.1 (.Command (.Finish 1#u64)) shares (after taken₂.2.2 (.Command (.Finish 1#u64))) by acts [taken₂]

/-- **Worker 1 runs**: it makes two rounds without an event, and then it takes the batch with the telemetry record. -/
theorem runs₁ : cpu.rounds.work true false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires start₁ shares ⟨comes₁, [], [], []⟩ = ok (.Ok (), end₁.2.1, end₁.2.2) :=
  takes rfl rfl told₂_eq (turns (by acts [told₂]) round₂_eq early₂_eq (takes rfl rfl told₃_eq (turns (by acts [told₃]) round₃_eq early₃_eq (takes rfl rfl taken₂_eq
    (takes rfl rfl end₁_eq (stops (by acts [end₁])))))))

-- What worker 1 tells the coordinator after each round, and at the end.
literal said₁ := end₁.2.2.said
literal reply₂ := match said₁ with | a :: _ => a | _ => ThreadCase.silent
literal reply₃ := match said₁ with | _ :: a :: _ => a | _ => ThreadCase.silent
literal report₁ := (⟨1#usize, end₁.2.1.lps, { end₁.2.1.counters with envelopes := end₁.2.1.outgoing.envelopes }⟩ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L))

end DispatchProof.Accept.Hpcc.Whole
