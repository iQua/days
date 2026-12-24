import Proof.Accept.Concrete
import Proof.Accept.Images.HpccShort

/-! # The image of the run with HPCC

The tables of the image `Hpcc` with its stop at 1499 ns in place of 100000 ns ([HpccShort.lean](../../Accept/Images/HpccShort.lean)). The host sends a packet to port 3, and this port starts to send
it on at 1016 ns. There the first telemetry record of the run comes into being: a host makes none. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem stop_is : compiled.stop_time_ns = 1499#u64 := rfl
theorem nodes_is : compiled.nodes = vec nodes := rfl
theorem hosts_is : compiled.host_states = vec hosts := rfl
theorem switches_is : compiled.switch_states = vec switches := rfl
theorem flows_is : compiled.flows = vec flows := rfl
theorem packets_is : compiled.initial_packets = vec packets := rfl
theorem links_is : compiled.links = vec links := rfl
theorem channels_is : compiled.channels = vec channels := rfl
theorem events_is : compiled.initial_events = vec events := rfl
theorem spray_is : compiled.spray = none := rfl
theorem joins_is : compiled.stage_joins = vec [] := rfl
theorem streams_is : compiled.stage_streams = slice [] := rfl

end DispatchProof.Accept.Hpcc.Whole
