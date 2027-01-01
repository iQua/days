import Proof.Round.SprayTcp.Route
import Proof.Accept.Images.Adaptive

/-! # The start of the adaptive run

Use the same rail fabric and route at rank zero as the permutation case. The switches in this image have one LP each, with several output ports. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open DispatchProof.Accept.SprayTcp.Whole (caches_lit flows_lit memory_lit)

theorem stop_is : compiled.stop_time_ns = 200#u64 := rfl
theorem nodes_is : compiled.nodes = vec nodes := rfl
theorem hosts_is : compiled.host_states = vec hosts := rfl
theorem switches_is : compiled.switch_states = vec switches := rfl
theorem flows_is : compiled.flows = vec flows := rfl
theorem packets_is : compiled.initial_packets = vec packets := rfl
theorem links_is : compiled.links = vec links := rfl
theorem channels_is : compiled.channels = vec channels := rfl
theorem events_is : compiled.initial_events = vec events := rfl
theorem spray_is : compiled.spray = some
  { config := { mode := .Adaptive , entropy_count := #0, saturated_pct := #0, hold_ns := #0 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #12903372171996978297, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := #none, plb := #none }], packet_choices := list![], switches := list![{ memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }, { memory := #none, decisions := #0 }] } := rfl
theorem joins_is : compiled.stage_joins = vec [] := rfl
theorem streams_is : compiled.stage_streams = slice [] := rfl

evaluation start.state := started compiled using [started, caches_lit, flows_lit, memory_lit, core.default.DefaultBool.default]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)

/-- The initial packet is resident, but no packet has a path before the first call. -/
theorem start.undrawn (p : event.PayloadId) : drawnFor start.state p = none := rfl

end DispatchProof.Accept.Adaptive.Whole
