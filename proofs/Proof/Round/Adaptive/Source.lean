import Proof.Round.Adaptive.Process
import Proof.Round.Adaptive.Two

/-! # Events at the host in the first round -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo quiet none₃)
open scoped DispatchProof.Accept.SprayTcp.Whole

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

worker_call next1 := cpu.rounds.next_event heap timers ops lp0 none 101#u64 using [lp0]
worker_call ran1 := cpu.rounds.run_event false true false false heap timers ops next1.2 one.event none₃ solo Reno.Whole.quiet
  using [next1, one.event]

worker_call next2 := cpu.rounds.next_event heap timers ops ran1.2.1 none 101#u64 using [ran1]
worker_call ran2 := cpu.rounds.run_event false true false false heap timers ops next2.2 two.event none₃ solo ran1.2.2.2
  using [next2, two.event, ran1]

end DispatchProof.Accept.Adaptive.Whole
