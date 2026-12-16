//! LeanGuard checkers must reject invalid certificates. Build the checkers in lean/
//! before running this target. Mutations stay in memory so the fixtures remain intact.

use std::fs;
use std::path::Path;

use assert_cmd::Command;

const MECH: &str = "days_mechanisms_check";
const COLLECTIVE: &str = "days_collective_check";

fn fixture(name: &str) -> String {
    fs::read_to_string(Path::new("lean/fixtures/days/protocols").join(name)).unwrap()
}

fn reject(binary: &str, args: &[&str], csv: String) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("lean/.lake/build/bin")
        .join(binary);
    let result = Command::new(path)
        .current_dir("lean/fixtures/days/protocols")
        .args(args)
        .write_stdin(csv)
        .output()
        .unwrap();
    assert!(
        matches!(result.status.code(), Some(1 | 2)),
        "{binary} must reject this invalid certificate, got {}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn taildrop_must_account_for_a_fifo_delivery_even_when_both_drop_rows_are_missing() {
    // FIFO still shows LP 12 sending payload 83 to LP 19 at 105280 ns with zero propagation.
    let csv = fixture("taildrop_tcp_reno_compiled_executor_accept.csv");
    let rows: Vec<_> = csv
        .lines()
        .filter(|row| !row.starts_with("105280,0,12,14,"))
        .collect();
    assert_eq!(rows.len() + 2, csv.lines().count());
    let adjusted = rows.join("\n").replace(",69,16,", ",68,15,");
    reject(
        MECH,
        &[
            "taildrop",
            "/dev/stdin",
            "--fifo",
            "taildrop_tcp_reno_compiled_executor_accept.fifo.csv",
        ],
        adjusted,
    );
}

#[test]
fn ecmp_completion_must_follow_its_start_in_event_order() {
    // Positive-length service starting at (0,2,0,4) cannot finish at (0,1,0,7).
    let csv = fixture("ecmp_fattree_short_compiled_executor_accept.csv")
        .replacen("1000,80,7,580,8", "1000,0,7,580,8", 1)
        .replacen("tx_complete,80,1,0,7,", "tx_complete,0,1,0,7,", 1);
    reject(
        MECH,
        &[
            "ecmp",
            "/dev/stdin",
            "ecmp_fattree_short_compiled_executor_accept.manifest.csv",
        ],
        csv,
    );
}

#[test]
fn ecn_mark_cannot_disappear_on_the_next_hop() {
    // Payload 50 was marked at 47000 ns. Keep its kind, size and enqueue decision unchanged.
    let csv = fixture("aqm_roce_acks_compiled_executor_accept.csv")
        .replace("50,roce_data,0,1000,1,1,", "50,roce_data,0,1000,0,0,");
    reject("days_aqm_check", &["/dev/stdin"], csv);
}

#[test]
fn pfc_admission_cannot_emit_resume() {
    let csv = fixture("pfc_compiled_executor_accept.csv").replacen(
        "admit,0,0,1000,0,,,",
        "admit,0,1,1000,0,resume,,",
        1,
    );
    reject(MECH, &["pfc", "/dev/stdin"], csv);
}

#[test]
fn rate_tick_must_not_emit_after_the_stop_time() {
    // With a stop at 4 ns, the fifth tick is out of bounds.
    let csv = fixture("rate_executor_accept.csv").replace(",20,1,1,1,2,", ",4,1,1,1,2,");
    // Isolate the last (emitting) tick, with a before-state that is otherwise consistent.
    let tick = format!(
        "{}\n{}\n",
        csv.lines().next().unwrap(),
        csv.lines().last().unwrap()
    );
    reject(MECH, &["rate", "/dev/stdin"], tick);
}

#[test]
fn drr_cannot_overflow_the_deficit_before_subtracting_service() {
    // The wrap computes 1 + u64::MAX. Subtracting 500 would hide that overflow.
    let header = fixture("drr_compiled_executor_accept.csv");
    let csv = format!(
        "{}\n500,2,6,0,6,0,2,1;18446744073709551615,0;1,0,3,1:1:500,1,0;18446744073709551116,1\n",
        header.lines().next().unwrap()
    );
    reject(MECH, &["drr", "/dev/stdin"], csv);
}

#[test]
fn drr_must_not_serve_one_payload_twice_on_the_same_queue() {
    let csv = fixture("drr_compiled_executor_accept.csv").replacen("13:1:500,13,", "1:1:500,1,", 1);
    reject(MECH, &["drr", "/dev/stdin"], csv);
}

#[test]
fn wrr_must_not_serve_one_payload_twice_on_the_same_queue() {
    let csv = fixture("wrr_compiled_executor_accept.csv").replacen("13:1:500,13,", "1:1:500,1,", 1);
    reject(MECH, &["wrr", "/dev/stdin"], csv);
}

#[test]
fn wfq_must_not_reuse_a_completed_payload_on_the_same_queue() {
    let csv = fixture("wfq_compiled_executor_accept.csv")
        .lines()
        .map(|row| {
            if row.split(',').nth(5) == Some("6") {
                row.replace(",25,1,500,", ",1,1,500,")
                    .replace("25:1:500:", "1:1:500:")
            } else {
                row.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject(MECH, &["wfq", "/dev/stdin"], csv);
}

#[test]
fn sp_must_observe_a_departure_due_before_later_events() {
    // LP 6 scheduled payload 61 for 3500 ns. The trace continues through 11000 ns.
    let csv = fixture("../sp/sp_compiled_executor_accept.csv").replace(
        "3500,1,6,16,depart,25769803776,2,61,1,1,2,500,3500,6,0\n",
        "",
    );
    reject("days_sp_check", &["/dev/stdin"], csv);
}

#[test]
fn tcp_new_ack_cannot_run_in_the_service_selection_phase() {
    let csv = fixture("../tcp/reno-compiled-tcp-events.csv").replacen(
        "33280,0,5,2,new_ack",
        "33280,2,5,2,new_ack",
        1,
    );
    reject("days_tcp_check", &["/dev/stdin"], csv);
}

#[test]
fn dcqcn_flow_cannot_restart_after_freeze_on_another_node() {
    let mut csv = fixture("dcqcn_cnp_join_single_flow_accept.dcqcn.csv");
    let restart = csv
        .lines()
        .nth(1)
        .unwrap()
        .replace("0,1,0,0,0,0,tick,1,", "20000,1,1,0,1,0,tick,20001,");
    csv.push_str(&restart);
    reject(
        "days_dcqcn_check",
        &[
            "trace",
            "/dev/stdin",
            "dcqcn_cnp_join_single_flow_accept.cnp.csv",
        ],
        csv,
    );
}

#[test]
fn one_cnp_payload_must_not_arrive_twice() {
    let csv =
        fixture("dcqcn_cnp_join_single_flow_accept.cnp.csv").replace("10858,0,7", "10858,0,1");
    reject(
        "days_dcqcn_check",
        &[
            "trace",
            "dcqcn_cnp_join_single_flow_accept.dcqcn.csv",
            "/dev/stdin",
        ],
        csv,
    );
}

#[test]
fn unreliable_dcqcn_must_account_for_the_tick_between_two_grid_points() {
    // The pacer must tick every 1000 ns, even when the controller is idle at 2000 ns.
    let csv = fixture("dcqcn_cnp_join_single_flow_accept.dcqcn.csv")
        .lines()
        .filter(|row| !row.starts_with("2000,1,0,5,0,0,tick,"))
        .collect::<Vec<_>>()
        .join("\n");
    reject(
        "days_dcqcn_check",
        &[
            "trace",
            "/dev/stdin",
            "dcqcn_cnp_join_single_flow_accept.cnp.csv",
        ],
        csv,
    );
}

fn reject_receiver(csv: String) {
    reject(
        "days_roce_check",
        &[
            "trace",
            "roce_pending_timeout_twin.sender.csv",
            "/dev/stdin",
            "roce_pending_timeout_twin.dcqcn.csv",
            "--pfc",
            "roce_pending_timeout_twin.pfc.csv",
            "5000",
        ],
        csv,
    );
}

#[test]
fn roce_cannot_consume_an_ack_before_the_receiver_generates_it() {
    // The sender consumes this ACK at (3500,0,2,0), before sequence 5.
    reject_receiver(
        fixture("roce_pending_timeout_twin.receiver.csv").replace("3200,0,1,5,", "3500,0,2,5,"),
    );
}

#[test]
fn roce_receiver_must_respect_the_explicit_stop_time() {
    let mut csv = fixture("roce_pending_timeout_twin.receiver.csv");
    csv.push_str("5001,0,1,6,2,3,1000,1,500000,1,64,0,1000,1000,0,0,duplicate_ack,1000,11,0,1000,0,,,1000,0,,\n");
    reject_receiver(csv);
}

#[test]
fn roce_cannot_reset_the_receiver_frontier_by_changing_hosts() {
    let mut csv = fixture("roce_pending_timeout_twin.receiver.csv");
    csv.push_str(
        "4000,0,1,6,4,3,1000,1,500000,1,64,0,1000,1000,0,0,ack,1000,12,0,0,0,,,1000,0,,\n",
    );
    reject_receiver(csv);
}

#[test]
fn roce_stage_completion_requires_an_existing_sender_and_ack() {
    let csv = fixture("roce_trace_roce_tcp_mixed_executor_accept.collective.csv")
        .lines()
        .enumerate()
        .map(|(i, row)| {
            let mut fields: Vec<_> = row.split(',').collect();
            for col in [8, 44, 45] {
                if fields[col] == "12" {
                    fields[col] = "99";
                }
            }
            if i == 16 {
                fields[3] = "999";
            }
            fields.join(",")
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject(
        "days_roce_check",
        &[
            "trace",
            "roce_trace_roce_tcp_mixed_executor_accept.sender.csv",
            "roce_trace_roce_tcp_mixed_executor_accept.receiver.csv",
            "roce_trace_roce_tcp_mixed_executor_accept.dcqcn.csv",
            "--pfc",
            "roce_trace_roce_tcp_mixed_executor_accept.pfc.csv",
            "--collective",
            "/dev/stdin",
            "50000000",
        ],
        csv,
    );
}

#[test]
fn collective_join_must_credit_each_local_predecessor_once() {
    // Stage 8 requires flows 0 and 4. Two credits from flow 0 cannot release it.
    let csv = fixture("collective_operations_join_two_computes_executor_accept.csv")
        .replace("8,local_completion,4,", "8,local_completion,0,");
    reject(COLLECTIVE, &["/dev/stdin"], csv);
}

#[test]
fn one_event_cannot_credit_two_different_hosts() {
    let csv = fixture("collective_operations_join_two_computes_executor_accept.csv")
        .replace("3000,1,1,0,0,1,9,", "3000,1,0,0,1,1,9,");
    reject(COLLECTIVE, &["/dev/stdin"], csv);
}

#[test]
fn multichannel_ring_must_not_send_owner_zero_for_every_rank() {
    let csv = fixture("collective_operations_ring_channels_2_executor_accept.csv")
        .lines()
        .map(|row| {
            let mut fields: Vec<_> = row.split(',').collect();
            if fields[43] == "channels" {
                fields[17] = if fields[41] == "0" { "0" } else { "2000" };
            }
            fields.join(",")
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject(COLLECTIVE, &["/dev/stdin"], csv);
}

#[test]
fn seeded_collective_total_must_equal_tokens_times_topk_times_bytes_per_copy() {
    let csv = fixture("collective_operations_a2a_seeded_isolated_rank_roce_executor_accept.csv")
        .replace("all_to_all,4,1400,", "all_to_all,4,1399,");
    reject(COLLECTIVE, &["/dev/stdin"], csv);
}

#[test]
fn one_roce_predecessor_cannot_switch_to_tcp_to_fill_a_hole() {
    // Use the campaign's rejected Go-back-N trace. Only relabel the two arrivals
    // that would allow TCP to credit buffered bytes, leaving the first arrival RoCE.
    let csv = fixture("collective_roce_inbound_mtu_hole_fill_reject.csv")
        .lines()
        .enumerate()
        .map(|(i, row)| {
            if i == 4 || i == 7 {
                row.replace(",,roce,,", ",,tcp,,")
            } else {
                row.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject(COLLECTIVE, &["/dev/stdin"], csv);
}

#[test]
fn sp_cannot_move_a_higher_priority_enqueue_to_a_second_id_for_the_same_queue() {
    // This rejected prefix serves packet 0 instead of 25 on (node 11, queue 0).
    let csv = fixture("../sp/sp_compiled_priority_reject.csv")
        .lines()
        .take(31)
        .collect::<Vec<_>>()
        .join("\n")
        .replace("enqueue,47244640256,2,25,", "enqueue,47244640257,2,25,");
    reject("days_sp_check", &["/dev/stdin"], csv);
}

#[test]
fn duplicate_column_must_not_hide_an_invalid_ecn_mark() {
    let csv = fixture("aqm_mark_mutation_reject.csv")
        .lines()
        .enumerate()
        .map(|(i, row)| {
            let extra = match i {
                0 => "ecn_after",
                3 => "1",
                _ => row.split(',').nth(11).unwrap(),
            };
            format!("{row},{extra}")
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject("days_aqm_check", &["/dev/stdin"], csv);
}

#[test]
fn a_one_line_non_schema_is_not_a_tcp_certificate() {
    reject(
        "days_tcp_check",
        &["/dev/stdin"],
        "notacertificate\n".into(),
    );
}

#[test]
fn legacy_drr_must_stop_at_the_first_eligible_head() {
    // One 1500-byte quantum pays for 1000 bytes. A second wrap is illegal.
    let csv = fixture("../../legacy/drr/drr_single_class_accept.csv")
        .replace("1500,500,8000000,0,1,", "1500,2000,8000000,0,2,");
    reject("legacy_drr_check", &["/dev/stdin"], csv);
}

#[test]
fn legacy_wfq_must_not_serialize_1000_bytes_in_zero_ns() {
    let csv = fixture("../../legacy/wfq/wfq_single_class_accept.csv")
        .replace(",1000000,1000000", ",1000000,0")
        .replace("1000000,2,depart", "0,2,depart");
    reject("legacy_wfq_check", &["/dev/stdin"], csv);
}

#[test]
fn legacy_aqm_must_keep_the_capacity_of_one_queue_constant() {
    let mut csv = fixture("../../legacy/aqm/taildrop_accept.csv");
    csv.push_str(
        "1,1,decision,0,0,1,0,100,drop,1,packets,1,100,not_ect,not_ect,tail_drop,,,,,,,\n",
    );
    reject("legacy_aqm_check", &["/dev/stdin"], csv);
}

#[test]
fn legacy_pfc_cannot_refresh_below_xoff_before_the_first_timer() {
    let csv = "time_ns,event_id,kind,sender_id,receiver_id,priority,pfc_frame_id,class_enable,pause_quanta,queue_occupancy_bytes,xoff_threshold_bytes,xon_threshold_bytes,buffer_capacity_bytes,refresh_interval_ns,drain_interval_ns
0,0,pfc_sent,1,2,0,1,1,100,1000,1000,500,5000,100,300
1,1,pfc_recv,1,2,0,1,1,100,,,,,,
2,2,pfc_sent,1,2,0,2,1,100,750,1000,500,5000,100,300
3,3,pfc_recv,1,2,0,2,1,100,,,,,,
";
    reject("legacy_pfc_check", &["/dev/stdin"], csv.into());
}

#[test]
fn legacy_dcqcn_must_respect_the_declared_integer_maximum_rate() {
    let csv = "time_ns,event_id,kind,endpoint_id,flow_id,pkt_id,pkt_flow_id,trigger_ecn,cnp_priority,cnp_size_b,cnp_ecn,cnp_cwr,cnp_last_packet,cnp_interval_ns,g_ppb,mi_ppb,init_rate_bps,min_rate_bps,max_rate_bps,ai_rate_bps,hai_rate_bps,alpha_ppb,rate_bps,cnp_seen,last_cnp_ns
100,1,timer_tick,1,1,,,,,,,,,50,1000000,500000000,9007199254740995,9007199254740995,9007199254740995,1,2,0,9007199254740996,false,
";
    reject("legacy_dcqcn_check", &["/dev/stdin"], csv.into());
}
