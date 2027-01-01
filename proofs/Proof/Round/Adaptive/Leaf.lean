import Proof.Round.Adaptive.Merge
import Proof.Round.Adaptive.Seven

/-! # Events at the leaf in the second round -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo quiet none₃)
open scoped DispatchProof.Accept.SprayTcp.Whole

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

worker_call next6 := cpu.rounds.next_event heap timers ops lp2 none 201#u64 using [lp2]
worker_call ran6 := cpu.rounds.run_event false true false false heap timers ops next6.2 six.event none₃ solo openBatch
  using [next6, six.event, openBatch]

worker_call next7 := cpu.rounds.next_event heap timers ops ran6.2.1 none 201#u64 using [ran6]
worker_call ran7 := cpu.rounds.run_event false true false false heap timers ops next7.2 seven.event none₃ solo ran6.2.2.2
  using [next7, seven.event, ran6]

end DispatchProof.Accept.Adaptive.Whole
