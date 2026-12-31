import Proof.Accept.Literal

/-! `tests/accept_images.rs` makes this file from `configs/tcp_sack.toml`. -/

namespace DispatchProof.Accept.Sack

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

def nodes : List image.NodeDescriptor := [
  { id := #0, kind := .Host , state_slot := #0 },
  { id := #1, kind := .Host , state_slot := #1 },
  { id := #2, kind := .Host , state_slot := #2 },
  { id := #3, kind := .Host , state_slot := #3 },
  { id := #4, kind := .Switch , state_slot := #0 },
  { id := #5, kind := .Switch , state_slot := #1 },
  { id := #6, kind := .Switch , state_slot := #2 },
  { id := #7, kind := .Switch , state_slot := #3 },
  { id := #8, kind := .Switch , state_slot := #4 },
  { id := #9, kind := .Switch , state_slot := #5 },
  { id := #10, kind := .Switch , state_slot := #6 },
  { id := #11, kind := .Switch , state_slot := #7 },
  { id := #12, kind := .Switch , state_slot := #8 },
  { id := #13, kind := .Switch , state_slot := #9 },
  { id := #14, kind := .Switch , state_slot := #10 },
  { id := #15, kind := .Switch , state_slot := #11 }]

def hosts : List image.HostState := [
  { egress_link := #0, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #0, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #0 }, rng_state := #6039205698487045690, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #100000, mss_bytes := #1000, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #1000, cwnd_bytes := #2000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![], tcp_receivers := .WithSack ({ rows := list![], senders := list![(#0, freshSender)], receivers := list![], live := list![], bbr := #none }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #1, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #1, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #1 }, rng_state := #14386390995086673460, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #100000, mss_bytes := #1000, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #1000, cwnd_bytes := #2000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![], tcp_receivers := .WithSack ({ rows := list![], senders := list![(#1, freshSender)], receivers := list![], live := list![], bbr := #none }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #2, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![{ flow := #2, packets_emitted := #0, bytes_emitted := #0, next_emission := { status := .Scheduled , departure_time_ns := #0, payload := #2 }, rng_state := #2616448080011350303, feedback := { arrivals := #0, outstanding_bytes := #0, unacknowledged_bytes := #0 }, kind := .Tcp ({ total_bytes := #100000, mss_bytes := #1000, ack_size_bytes := #40, next_sequence := #0, highest_ack := #0, bytes_in_flight := #0, duplicate_acks := #0, recovery_high_sequence := #0, last_attempt := #0, timer_generation := #0, active_timer := #none, srtt_ns := #0, rtt_var_ns := #0, rto_ns := #1000000000, control := .Reno ({ mss_bytes := #1000, cwnd_bytes := #2000, ssthresh_bytes := #65535, phase := .SlowStart , duplicate_acks := #0, recovery_high_sequence := #0, ca_credit := #0 }) }) }], stages := list![], tcp_receivers := .WithSack ({ rows := list![], senders := list![(#2, freshSender)], receivers := list![], live := list![], bbr := #none }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #1, next_payload_seq := #1, sourced_packets := #0, departed_packets := #0, received_packets := #0 },
  { egress_link := #3, queue := list![], in_service := #none, tx_ready_pending := false, generators := list![], stages := list![], tcp_receivers := .WithSack ({ rows := list![{ flow := #0, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }, { flow := #1, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }, { flow := #2, ack_size_bytes := #40, next_expected_sequence := #0, out_of_order := list![] }], senders := list![], receivers := list![(#0, freshReceiver), (#1, freshReceiver), (#2, freshReceiver)], live := list![], bbr := #none }), roce_receivers := #none, roce_selective := #none, swift_receivers := #none, pfc := none, next_origin_seq := #0, next_payload_seq := #0, sourced_packets := #0, departed_packets := #0, received_packets := #0 }]

def switches : List image.SwitchState := [
  { physical_switch := #0, queues := list![{ egress_link := some (#4), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #0, queues := list![{ egress_link := some (#5), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#6), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #1, queues := list![{ egress_link := some (#7), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#8), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #2, queues := list![{ egress_link := some (#9), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#10), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#11), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#12), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #3, queues := list![{ egress_link := some (#13), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #4, queues := list![{ egress_link := some (#14), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := #none, queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 },
  { physical_switch := #4, queues := list![{ egress_link := some (#15), scheduler := .Fifo , queue_capacity_packets := #8, drop_mark := .TailDrop , pfc := some (.Sack ({ live := list![], pfc := #none, int := #none, trim := #none })), queue := list![], in_service := #none, tx_ready_pending := false }], next_origin_seq := #0, arrived_packets := #0, dropped_packets := #0, departed_packets := #0 }]

def flows : List image.FlowDescriptor := [
  { id := #0, source := #0, target := #3, priority := #0, feedback_priority := #0, dctcp := false, route := list![#0, #5, #13, #14], reverse_route := list![#3, #15, #10, #4] },
  { id := #1, source := #1, target := #3, priority := #0, feedback_priority := #0, dctcp := false, route := list![#1, #7, #13, #14], reverse_route := list![#3, #15, #11, #6] },
  { id := #2, source := #2, target := #3, priority := #0, feedback_priority := #0, dctcp := false, route := list![#2, #9, #13, #14], reverse_route := list![#3, #15, #12, #8] }]

def packets : List image.PacketDescriptor := [
  { id := #0, flow := #0, size_bytes := #1000, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) },
  { id := #1, flow := #1, size_bytes := #1000, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) },
  { id := #2, flow := #2, size_bytes := #1000, ecn_marked := false, kind := .TcpData ({ sequence := #0, sent_time_ns := #0, retransmission := false }) }]

def links : List image.LinkDescriptor := [
  { id := #0, source := #0, target := #4, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #1, source := #1, target := #6, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #2, source := #2, target := #8, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #3, source := #3, target := #14, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #4, source := #4, target := #0, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #5, source := #5, target := #10, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #6, source := #6, target := #1, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #7, source := #7, target := #11, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #8, source := #8, target := #2, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #9, source := #9, target := #12, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #10, source := #10, target := #5, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #11, source := #11, target := #7, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #12, source := #12, target := #9, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #13, source := #13, target := #15, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #14, source := #14, target := #3, rate_bps := #8000000000, propagation_ns := #5000 },
  { id := #15, source := #15, target := #13, rate_bps := #8000000000, propagation_ns := #5000 }]

def channels : List image.RemoteChannel := [
  { source := #0, target := #5, link := #0, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #1, target := #7, link := #1, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #2, target := #9, link := #2, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #3, target := #15, link := #3, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #4, target := #0, link := #4, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #5, target := #13, link := #5, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #6, target := #1, link := #6, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #7, target := #13, link := #7, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #8, target := #2, link := #8, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #9, target := #13, link := #9, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #10, target := #4, link := #10, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #11, target := #6, link := #11, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #12, target := #8, link := #12, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #13, target := #14, link := #13, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #14, target := #3, link := #14, event_kind := .RemoteArrival , min_delay_ns := #5001 },
  { source := #15, target := #10, link := #15, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #15, target := #11, link := #15, event_kind := .RemoteArrival , min_delay_ns := #5040 },
  { source := #15, target := #12, link := #15, event_kind := .RemoteArrival , min_delay_ns := #5040 }]

def events : List event.Event := [
  { key := { time_ns := #0, phase := #0, origin_node := #0, origin_seq := #0 }, target := #0, kind := .PacketArrival , payload := #0 },
  { key := { time_ns := #0, phase := #0, origin_node := #1, origin_seq := #0 }, target := #1, kind := .PacketArrival , payload := #1 },
  { key := { time_ns := #0, phase := #0, origin_node := #2, origin_seq := #0 }, target := #2, kind := .PacketArrival , payload := #2 }]

def compiled : image.SimulationImage := {
  stop_time_ns := #20000000000, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #43, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Sack
