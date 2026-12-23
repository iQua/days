import Proof.Accept.Literal

/-! # The compiled image of a small configuration in the mode `Feedback`

`tests/accept_images.rs` wrote the terms from this configuration. It is `tests/accept/Spray.toml` with other values for `[routing]`.

```toml
# As Spray.toml, in the mode feedback with four values.
seed = 26
duration = 0.0005

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 2
gpus_per_server = 1
nics_per_asw = 1
psws = 2
gpu_type = "H100"
nic_rate_bps = 8000000000
uplink_rate_bps = 8000000000
nvlink_rate_bps = 8000000000
link_delay_ns = 100
nvlink_delay_ns = 25

[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 4
hold_ns = 5000
saturated_pct = 50

[switch]
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 500000
```
-/

namespace DispatchProof.Accept.FeedbackWitness

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Switch , state_slot := #0 },
  { id := #3, kind := .Switch , state_slot := #1 },
  { id := #4, kind := .Switch , state_slot := #2 },
  { id := #5, kind := .Switch , state_slot := #3 },
  { id := #6, kind := .Switch , state_slot := #4 },
  { id := #7, kind := .Switch , state_slot := #5 },
  { id := #8, kind := .Switch , state_slot := #6 },
  { id := #9, kind := .Switch , state_slot := #7 },
  { id := #10, kind := .Switch , state_slot := #8 },
  { id := #11, kind := .Switch , state_slot := #9 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #3131937439074739746, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Roce ({ pacer := { first_pacing_time_ns := #0, pacing_interval_ns := #1000, mtu_bytes := #1000, total_bytes := #4000, credit_quanta := #0 }, controller := { config := { initial_rate_bps := #8000000000, minimum_rate_bps := #8000000000, maximum_rate_bps := #8000000000, additive_rate_bps := #0, hyper_rate_bps := #0, g_q63 := #0, alpha_interval_ns := #18446744073709551615, decrease_interval_ns := #18446744073709551615, increase_interval_ns := #18446744073709551615, fast_recovery_steps := #0, clamp_target_rate := false }, alpha_q63 := #9223372036854775808, current_rate_bps := #8000000000, target_rate_bps := #8000000000, next_alpha_ns := #0, next_decrease_ns := #0, next_increase_ns := #0, stage := #0, armed := false, alpha_pending := false, decrease_pending := false, increase_armed := false }, pacing_timer_payload := #0, next_psn := #0, snd_una := #0, rto_deadline_ns := #0, rto_ns := #500000, window_bytes := #0, pacer_armed := true, variable_window := false, window_parked := false, congestion_control := #none }) }], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := some ({ senders := list![{ flow := #0, reorder_packets := #32, retry_limit := #16, una_ord := #0, high_ord := #0, acked := list![#0], pending_repairs := list![#0], pending_repair_count := #0, repair_cursor := #0, timer_generation := #0, active_timer_generation := #0, retry_count := #0, exhausted := false, first_send_time_ns := #none }], receivers := list![] }), swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![], dcqcn_receivers := #none, roce_receivers := #none, roce_selective := some ({ senders := list![], receivers := list![{ flow := #0, total_bytes := #4000, mtu_bytes := #1000, reorder_packets := #32, ack_size_bytes := #64, expected_ord := #0, expected_psn := #0, high_ord := #0, received := list![#0] }] }), swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #9, #5], reverse_route := list![#1, #6, #8, #2] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer  }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #1, source := #1, target := #5, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #3, source := #3, target := #8, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #4, source := #4, target := #10, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #5, source := #5, target := #1, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #6, source := #6, target := #9, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #7, source := #7, target := #11, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #8, source := #8, target := #3, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #9, source := #9, target := #6, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #10, source := #10, target := #4, rate_bps := #8000000000, propagation_ns := #100 },
  { id := #11, source := #11, target := #7, rate_bps := #8000000000, propagation_ns := #100 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #0, target := #4, link := #0, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #164 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #164 },
  { source := #3, target := #9, link := #3, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #4, target := #11, link := #4, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #6, target := #8, link := #6, event_kind := .RemoteArrival , min_delay_ns := #164 },
  { source := #8, target := #2, link := #8, event_kind := .RemoteArrival , min_delay_ns := #164 },
  { source := #9, target := #5, link := #9, event_kind := .RemoteArrival , min_delay_ns := #1100 },
  { source := #11, target := #5, link := #11, event_kind := .RemoteArrival , min_delay_ns := #1100 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #1, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacingTimer , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #500000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #26, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := some ({ config := { mode := .Feedback , entropy_count := #4, saturated_pct := #50, hold_ns := #5000 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #1640916603687081509, routed := true, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := some ({ cursor := #0, blocked_until := list![#0, #0, #0, #0], fifo_prev := list![#4294967295, #4294967295, #4294967295, #4294967295], fifo_next := list![#4294967295, #4294967295, #4294967295, #4294967295], fifo_head := #4294967295, fifo_tail := #4294967295, fifo_count := #0 }) }], packet_choices := list![] }) }

end DispatchProof.Accept.FeedbackWitness
