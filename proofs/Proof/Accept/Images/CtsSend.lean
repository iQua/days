import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `tests/accept/CtsSend.toml`. -/

namespace DispatchProof.Accept.CtsSend

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Switch , state_slot := #0 },
  { id := #3, kind := .Switch , state_slot := #1 },
  { id := #4, kind := .Switch , state_slot := #2 },
  { id := #5, kind := .Switch , state_slot := #3 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #2, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #10275477291864476076, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #1000, mss_bytes := #500, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #500, cwnd_bytes := #1000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }, { flow := #3, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #15635009190669516390, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #1000, mss_bytes := #500, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #500, cwnd_bytes := #1000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![some ({ role := .Collective ({ collective_id := #0, algorithm := .SendRecv , channel := #0, group_size := #2, declared_total_bytes := #2000, rank := #0, phase := .SendRecv , step := #1, chunk_policy := .EqualRemainderLast , channel_policy := .Pair , chunk_offset_bytes := #0, chunk_bytes := #1000, rendezvous := some { task := .Data , slots := #1, consumes := true, connection := #0, chunk := #0 } }), dependencies := { «local» := #none, inbound := .One (#0), inbound_predecessor_bytes := #64, inbound_bytes_received := #0, local_completed := #0 }, activated := false }), some ({ role := .Collective ({ collective_id := #0, algorithm := .SendRecv , channel := #0, group_size := #2, declared_total_bytes := #2000, rank := #0, phase := .SendRecv , step := #1, chunk_policy := .EqualRemainderLast , channel_policy := .Pair , chunk_offset_bytes := #1000, chunk_bytes := #1000, rendezvous := some { task := .Data , slots := #1, consumes := true, connection := #0, chunk := #1 } }), dependencies := { «local» := .One (#2), inbound := .One (#1), inbound_predecessor_bytes := #64, inbound_bytes_received := #0, local_completed := #0 }, activated := false })], tcp_receivers := list![{ flow := #0, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }, { flow := #1, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #1896727815206654446, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #64, mss_bytes := #500, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #500, cwnd_bytes := #1000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }, { flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #4710845393206969797, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #64, mss_bytes := #500, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #500, cwnd_bytes := #1000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }, { flow := #4, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #5219905815408959908, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #50, packet_size_bytes := #0, termination := .Bytes (#0) }) }, { flow := #5, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Blocked , departure_time_ns := #0, payload := #0 }, rng_state := #366204181042056073, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Constant ({ first_departure_ns := #0, interval_ns := #50, packet_size_bytes := #0, termination := .Bytes (#0) }) }], stages := list![some ({ role := .Collective ({ collective_id := #0, algorithm := .SendRecv , channel := #0, group_size := #2, declared_total_bytes := #2000, rank := #0, phase := .SendRecv , step := #1, chunk_policy := .EqualRemainderLast , channel_policy := .Pair , chunk_offset_bytes := #0, chunk_bytes := #64, rendezvous := some { task := .Cts , slots := #1, consumes := true, connection := #0, chunk := #0 } }), dependencies := { «local» := #none, inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := true }), some ({ role := .Collective ({ collective_id := #0, algorithm := .SendRecv , channel := #0, group_size := #2, declared_total_bytes := #2000, rank := #0, phase := .SendRecv , step := #1, chunk_policy := .EqualRemainderLast , channel_policy := .Pair , chunk_offset_bytes := #0, chunk_bytes := #64, rendezvous := some { task := .Cts , slots := #1, consumes := true, connection := #0, chunk := #1 } }), dependencies := { «local» := .One (#4), inbound := #none, inbound_predecessor_bytes := #0, inbound_bytes_received := #0, local_completed := #0 }, activated := false }), some ({ role := .Compute ({ compute_id := #2305843009213693952, group_size := #2, rank := #0, duration_ns := #50 }), dependencies := { «local» := #none, inbound := .One (#2), inbound_predecessor_bytes := #1000, inbound_bytes_received := #0, local_completed := #0 }, activated := false }), some ({ role := .Compute ({ compute_id := #2305843009213693952, group_size := #2, rank := #1, duration_ns := #50 }), dependencies := { «local» := .One (#4), inbound := .One (#3), inbound_predecessor_bytes := #1000, inbound_bytes_received := #0, local_completed := #0 }, activated := false })], tcp_receivers := list![{ flow := #2, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }, { flow := #3, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }], roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#2), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#3), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #100, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #1, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #5, #2], reverse_route := list![#0, #3, #4] },
  { id := #1, source := #1, target := #0, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #5, #2], reverse_route := list![#0, #3, #4] },
  { id := #2, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] },
  { id := #3, source := #0, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #3, #4], reverse_route := list![#1, #5, #2] },
  { id := #4, source := #1, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] },
  { id := #5, source := #1, target := #1, priority := #0, feedback_priority := #0, dctcp := false, route := list![], reverse_route := list![] }]

def packets : List image.PacketDescriptor := [
  { id := #1, flow := #0, size_bytes := #64, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #2, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #1, source := #1, target := #4, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #2, source := #2, target := #0, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #3, source := #3, target := #5, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #4, source := #4, target := #1, rate_bps := #8000000000, propagation_ns := #500 },
  { id := #5, source := #5, target := #3, rate_bps := #8000000000, propagation_ns := #500 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #3, link := #0, event_kind := .RemoteArrival , min_delay_ns := #501 },
  { source := #1, target := #5, link := #1, event_kind := .RemoteArrival , min_delay_ns := #501 },
  { source := #2, target := #0, link := #2, event_kind := .RemoteArrival , min_delay_ns := #501 },
  { source := #3, target := #4, link := #3, event_kind := .RemoteArrival , min_delay_ns := #501 },
  { source := #4, target := #1, link := #4, event_kind := .RemoteArrival , min_delay_ns := #501 },
  { source := #5, target := #2, link := #5, event_kind := .RemoteArrival , min_delay_ns := #501 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacketArrival , payload := #1 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #100000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #7, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.CtsSend
