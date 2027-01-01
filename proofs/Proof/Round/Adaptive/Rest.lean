import Proof.Round.Adaptive.Source
import Proof.Round.Adaptive.Five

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

worker_call next3 := cpu.rounds.next_event heap timers ops ran2.2.1 none 101#u64 using [ran2]
worker_call ran3 := cpu.rounds.run_event false true false false heap timers ops next3.2 three.event none₃ solo ran2.2.2.2
  using [next3, three.event, ran2]

worker_call next4 := cpu.rounds.next_event heap timers ops ran3.2.1 (some four.event) 101#u64 using [ran3, four.event]
worker_call ran4 := cpu.rounds.run_event false true false false heap timers ops next4.2 four.event none₃ solo ran3.2.2.2
  using [next4, four.event, ran3]

worker_call next5 := cpu.rounds.next_event heap timers ops ran4.2.1 none 101#u64 using [ran4]
worker_call ran5 := cpu.rounds.run_event false true false false heap timers ops next5.2 five.event none₃ solo ran4.2.2.2
  using [next5, five.event, ran4]

end DispatchProof.Accept.Adaptive.Whole
