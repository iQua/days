use std::collections::BTreeMap;

use super::*;

fn setup() -> Config {
    let mut cfg = config();
    cfg.prefill.max_num_batched_tokens = 64;
    cfg.stop_ns = 300;
    cfg
}

fn simulate(cfg: &Config, rows: &[(Request, &[u64])], delay: u64) -> Run {
    let trace: Vec<_> = rows.iter().map(|&(r, _)| r).collect();
    let ids = rows
        .iter()
        .filter(|(_, ids)| !ids.is_empty())
        .map(|(r, ids)| (r.id, ids.to_vec()))
        .collect();
    run_with_prefixes(cfg, &trace, &ids, &mut StubFabric::new(delay, 0)).unwrap()
}

fn work(log: &Run, kind: WorkKind) -> Vec<(u64, u64, u64)> {
    log.fragments
        .iter()
        .flat_map(|f| &f.batch)
        .filter(|w| w.kind == kind)
        .map(|w| (w.request_id, w.context, w.tokens))
        .collect()
}

fn transfers(log: &Run) -> Vec<(u64, u64)> {
    let mut sends = vec![];
    for f in &log.fragments {
        for &(id, marker) in &f.kv_markers {
            let OperationKind::Collective(kv) = &f.workload.operations[marker - 1].kind else {
                panic!("missing send for {id}");
            };
            assert_eq!(kv.algorithm, Algorithm::SendRecv);
            sends.push((id, kv.bytes));
        }
    }
    sends
}

#[test]
fn only_full_prompt_pages_are_shared_and_missing_ids_are_private() {
    let log = simulate(
        &setup(),
        &[
            (request(4, 0, 19, 1), &[0]),
            (request(1, 20, 34, 1), &[0]),
            (request(3, 40, 34, 1), &[]),
        ],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(4, 0, 19), (1, 16, 18), (3, 0, 34)]
    );
}

#[test]
fn equal_suffixes_after_a_fork_do_not_rejoin_the_prefix() {
    let mut cfg = setup();
    cfg.prefill.max_num_batched_tokens = 2048;
    cfg.prefill.kv_blocks = 256;
    cfg.decode.kv_blocks = 128;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 1057, 1), &[10, 11, 12]),
            (request(1, 20, 1057, 1), &[10, 22, 12]),
            (request(2, 40, 1057, 1), &[10, 11, 13]),
            (request(3, 60, 530, 1), &[10]),
        ],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 1057), (1, 512, 545), (2, 1024, 33), (3, 512, 18)]
    );
}

#[test]
fn chunk_boundaries_do_not_change_which_pages_are_shared() {
    let mut cfg = setup();
    cfg.prefill.max_num_batched_tokens = 10;
    let log = simulate(
        &cfg,
        &[(request(0, 0, 35, 1), &[9]), (request(1, 60, 35, 1), &[9])],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 10), (0, 10, 10), (0, 20, 10), (0, 30, 5), (1, 32, 3)]
    );
}

#[test]
fn same_batch_hits_use_four_pages_and_release_every_reference() {
    let mut cfg = setup();
    cfg.prefill.kv_blocks = 4;
    let log = simulate(
        &cfg,
        &[
            (request(5, 0, 33, 1), &[42]),
            (request(3, 0, 33, 1), &[42]),
            (request(7, 13, 64, 1), &[]),
        ],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(3, 0, 33), (5, 32, 1), (7, 0, 64)]
    );
    assert_eq!(log.fragments.len(), 2);
    assert_eq!(log.outcomes[1].token_times_ns, [13]);
    assert_eq!(log.outcomes[2].token_times_ns, [26]);
}

#[test]
fn free_cache_hits_reduce_room_for_new_prefill_tokens() {
    let mut cfg = setup();
    cfg.prefill.kv_blocks = 4;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 1), &[1]),
            (request(1, 20, 16, 2), &[]),
            (request(2, 33, 64, 1), &[1]),
        ],
        50,
    );
    // Request 1 pins one page. Reusing two free pages leaves one for new tokens.
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 32), (1, 0, 16), (2, 32, 16), (2, 48, 16)]
    );
}

#[test]
fn evict_private_pages_then_the_oldest_free_tail() {
    let mut cfg = setup();
    cfg.prefill.kv_blocks = 3;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 1), &[1]),
            (request(1, 20, 16, 1), &[2]),
            (request(2, 40, 16, 1), &[]),
            (request(3, 60, 16, 1), &[3]),
            (request(4, 80, 33, 1), &[1]),
        ],
        7,
    );
    assert_eq!(work(&log, WorkKind::Prefill).last(), Some(&(4, 16, 17)));
}

#[test]
fn sharing_a_page_does_not_release_the_senders_reference() {
    let mut cfg = setup();
    cfg.prefill.kv_blocks = 3;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 2), &[1]),
            (request(1, 0, 17, 1), &[1]),
            (request(2, 13, 32, 1), &[]),
        ],
        50,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 32), (1, 16, 1), (2, 0, 16), (2, 16, 16)]
    );
    assert_eq!(log.outcomes[2].token_times_ns, [77]);
}

#[test]
fn a_preempted_request_rebuilds_only_the_missing_context() {
    let mut cfg = setup();
    cfg.decode.kv_blocks = 3;
    cfg.decode.max_num_batched_tokens = 16;
    let log = simulate(
        &cfg,
        &[(request(0, 0, 31, 3), &[11]), (request(1, 0, 30, 3), &[11])],
        7,
    );
    assert_eq!(work(&log, WorkKind::Recompute), [(1, 16, 15)]);
    assert_eq!(log.outcomes[0].token_times_ns, [13, 36, 51]);
    assert_eq!(log.outcomes[1].token_times_ns, [13, 36, 81]);
}

#[test]
fn send_only_the_exact_missing_suffix_and_skip_empty_transfers() {
    let log = simulate(
        &setup(),
        &[
            (request(0, 0, 35, 3), &[1]),
            (request(1, 60, 35, 3), &[1]),
            (request(2, 120, 32, 3), &[1]),
        ],
        7,
    );
    assert_eq!(transfers(&log), [(0, 35840), (1, 3072)]);
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 35), (1, 32, 3), (2, 16, 16)]
    );
    assert_eq!(log.fragments[6].workload.operations.len(), 1);
    assert!(log.fragments[6].kv_markers.is_empty());
    assert_eq!(log.outcomes[0].token_times_ns, [13, 36, 51]);
    assert_eq!(log.outcomes[1].token_times_ns, [73, 96, 111]);
    assert_eq!(log.outcomes[2].token_times_ns, [133, 148, 163]);
}

#[test]
fn staged_hits_can_be_evicted_before_admission_without_another_send() {
    let mut cfg = setup();
    cfg.decode.kv_blocks = 3;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 16, 2), &[1]),
            (request(1, 40, 32, 3), &[2]),
            (request(2, 53, 16, 2), &[1]),
        ],
        7,
    );
    assert_eq!(transfers(&log), [(0, 16384), (1, 32768)]);
    assert_eq!(log.outcomes[1].token_times_ns, [53, 76, 91]);
    assert_eq!(log.outcomes[2].token_times_ns, [66, 106]);
}

#[test]
fn decode_lookup_refreshes_the_free_prefix() {
    let mut cfg = setup();
    cfg.decode.kv_blocks = 4;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 2), &[1]),
            (request(1, 50, 16, 2), &[2]),
            (request(2, 100, 16, 2), &[1]),
            (request(3, 150, 32, 2), &[3]),
            (request(4, 200, 32, 2), &[1]),
        ],
        7,
    );
    assert_eq!(
        transfers(&log),
        [(0, 32768), (1, 16384), (3, 32768), (4, 16384)]
    );
}

#[test]
fn inbound_placement_charges_only_bytes_in_flight() {
    let mut cfg = setup();
    cfg.decode.ranks.push(vec![2]);
    cfg.placement = Placement::LeastInboundBytes;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 2), &[1]),
            (request(1, 50, 35, 2), &[1]),
            (request(2, 50, 10, 2), &[]),
            (request(3, 64, 1, 1), &[]),
            (request(4, 120, 1, 1), &[]),
        ],
        7,
    );
    assert_eq!(
        log.outcomes.iter().map(|o| o.decode).collect::<Vec<_>>(),
        [1, 1, 2, 1, 1]
    );
    assert_eq!(transfers(&log), [(0, 32768), (1, 3072), (2, 10240)]);
}

#[test]
fn replicas_have_separate_caches() {
    let mut cfg = setup();
    cfg.prefill.ranks.push(vec![2]);
    cfg.decode.ranks.push(vec![3]);
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 32, 2), &[1]),
            (request(1, 50, 32, 2), &[1]),
            (request(2, 100, 32, 2), &[1]),
        ],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 32), (1, 0, 32), (2, 16, 16)]
    );
    assert_eq!(transfers(&log), [(0, 32768), (1, 32768)]);
}

#[test]
fn invalid_prefixes_fail_before_the_first_stop_and_empty_ones_are_private() {
    let cfg = setup();
    let trace = [request(1, 0, 16, 2), request(7, 0, 16, 2)];
    for invalid in [
        BTreeMap::from([(2, vec![0])]),
        BTreeMap::from([(1, vec![0, 1])]),
    ] {
        let mut fabric = Recording::default();
        assert!(run_with_prefixes(&cfg, &trace, &invalid, &mut fabric).is_err());
        assert!(fabric.stops.is_empty());
    }
    let plain = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
    for empty in [BTreeMap::new(), BTreeMap::from([(1, vec![]), (7, vec![])])] {
        assert_eq!(
            run_with_prefixes(&cfg, &trace, &empty, &mut StubFabric::default()).unwrap(),
            plain
        );
    }
}

#[test]
fn commit_touches_local_hits_before_decode_admission() {
    let mut cfg = setup();
    cfg.decode.kv_blocks = 3;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 16, 2), &[1]),
            (request(1, 50, 16, 2), &[2]),
            (request(2, 100, 16, 2), &[3]),
            (request(3, 101, 17, 2), &[1]),
            (request(4, 114, 16, 2), &[2]),
        ],
        7,
    );
    // B is present at arrival 114. C evicts it at 121 because A was
    // touched at 113. At the final prefill commitment at 126, B misses.
    assert_eq!(
        transfers(&log),
        [(0, 16384), (1, 16384), (2, 16384), (3, 1024), (4, 16384)]
    );
}

#[test]
fn least_tokens_retires_the_whole_hit_at_the_step_end() {
    let mut cfg = setup();
    cfg.prefill.ranks.push(vec![2]);
    cfg.routing = PrefillRouting::LeastTokens;
    let log = simulate(
        &cfg,
        &[
            (request(0, 0, 35, 1), &[3]),
            (request(1, 20, 35, 1), &[3]),
            (request(2, 33, 1, 1), &[]),
        ],
        7,
    );
    assert_eq!(
        work(&log, WorkKind::Prefill),
        [(0, 0, 35), (1, 32, 3), (2, 0, 1)]
    );
    assert!(log.outcomes.iter().all(|o| o.prefill == 0));
}
