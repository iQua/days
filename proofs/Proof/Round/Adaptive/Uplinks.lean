import Proof.Round.Adaptive.Leaf
import Proof.Round.Adaptive.Ten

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

worker_call next8 := cpu.rounds.next_event heap timers ops ran7.2.1 none 201#u64 using [ran7]
worker_call ran8 := cpu.rounds.run_event false true false false heap timers ops next8.2 eight.event none₃ solo ran7.2.2.2
  using [next8, eight.event, ran7]

worker_call next9 := cpu.rounds.next_event heap timers ops ran8.2.1 none 201#u64 using [ran8]
worker_call ran9 := cpu.rounds.run_event false true false false heap timers ops next9.2 nine.event none₃ solo ran8.2.2.2
  using [next9, nine.event, ran8]

worker_call next10 := cpu.rounds.next_event heap timers ops ran9.2.1 none 201#u64 using [ran9]
worker_call ran10 := cpu.rounds.run_event false true false false heap timers ops next10.2 ten.event none₃ solo ran9.2.2.2
  using [next10, ten.event, ran9]

end DispatchProof.Accept.Adaptive.Whole
