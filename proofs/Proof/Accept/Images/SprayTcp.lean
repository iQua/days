import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/SprayTcp.toml`. -/

namespace DispatchProof.Accept.SprayTcp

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
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #10497687940279419522, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #4000, mss_bytes := #1000, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #1000, cwnd_bytes := #2000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![], tcp_receivers := list![], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := list![{ flow := #0, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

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
  { id := #0, flow := #0, size_bytes := #1000, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) }]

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
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #0, target := #4, link := #0, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #1, target := #6, link := #1, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #1, target := #7, link := #1, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #3, target := #9, link := #3, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #4, target := #11, link := #4, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #5, target := #1, link := #5, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #6, target := #8, link := #6, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #7, target := #10, link := #7, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #8, target := #2, link := #8, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #9, target := #5, link := #9, event_kind := .RemoteArrival , min_delay_ns := #101 },
  { source := #10, target := #2, link := #10, event_kind := .RemoteArrival , min_delay_ns := #140 },
  { source := #11, target := #5, link := #11, event_kind := .RemoteArrival , min_delay_ns := #101 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #500000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #26, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := some ({ config := { mode := .Permute , entropy_count := #0, saturated_pct := #0, hold_ns := #0 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #8877935141253032688, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := #none, plb := #none }], packet_choices := list![], switches := list![] }) }

end DispatchProof.Accept.SprayTcp
