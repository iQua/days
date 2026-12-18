//! Compare the archived Chakra traces with their AICB workloads.
//! Follow `tests/fixtures/chakra/README.md` to stage the archived inputs with the filenames
//! expected by the pinned days-gpu script.
//! Run the two archive tests with `DAYS_CHAKRA_FIXTURES` pointing to that staging directory
//! and `cargo test --release --test chakra_scenario -- --ignored --test-threads=1`.

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::workload::{Algorithm, OperationKind, Workload};
use days::scenario::{compile_config, compile_config_with_manifest};
use days::topos::route::RouteWorkers;
use days::workload::{aicb, chakra};

const GPT13B_SCENARIO: &str = include_str!("fixtures/aicb/gpt13b-simai.toml");

fn fixture_root() -> PathBuf {
    std::env::var_os("DAYS_CHAKRA_FIXTURES")
        .expect("DAYS_CHAKRA_FIXTURES names the staged Chakra and AICB inputs")
        .into()
}

fn prepare_pair(case: &str) -> (PathBuf, Workload, Workload) {
    let root = fixture_root();
    let expected = root.join(format!("{case}-aicb.toml"));
    let actual = root.join(format!("{case}-chakra.toml"));
    let read = |path: &Path| fs::read_to_string(path).unwrap_or_else(|e| panic!("{path:?}: {e}"));
    let aicb = aicb::prepare(&expected, &read(&expected)).expect("prepare pinned AICB trace");
    let chakra = chakra::prepare(&actual, &read(&actual)).expect("prepare pinned Chakra ET");
    assert_eq!(chakra.text, aicb.text, "derived topology and fabric differ");
    (actual, aicb.workload, chakra.workload)
}

fn assert_only_ring_and_duration_differ(
    mut aicb: Workload,
    chakra: &Workload,
    durations: &[(u64, u64)],
    channels_for: impl Fn(Algorithm, u64, &[u64]) -> Option<Vec<Vec<u64>>>,
) {
    assert_eq!(aicb.groups, chakra.groups);
    assert_eq!(aicb.transports, chakra.transports);
    assert_eq!(aicb.operations.len(), chakra.operations.len());
    let mut durations = durations.iter();
    for (aicb_op, chakra_op) in aicb.operations.iter_mut().zip(&chakra.operations) {
        match (&mut aicb_op.kind, &chakra_op.kind) {
            (
                OperationKind::Compute { duration_ns: aicb },
                OperationKind::Compute {
                    duration_ns: chakra,
                },
            ) => {
                assert_eq!(
                    (*aicb, *chakra),
                    *durations.next().expect("compute operation")
                );
                *aicb = *chakra;
            }
            (OperationKind::Collective(aicb_coll), OperationKind::Collective(chakra_coll)) => {
                assert_eq!(
                    aicb_coll.channels,
                    channels_for(
                        aicb_coll.algorithm,
                        aicb_coll.issue_ordinal.expect("collective issue ordinal"),
                        &aicb.groups[aicb_op.group],
                    ),
                );
                assert_eq!(chakra_coll.channels, None, "ET uses one implicit ring");
                aicb_coll.channels = None;
            }
            (aicb, chakra) => panic!("mismatched operation kinds: {aicb:?} and {chakra:?}"),
        }
    }
    assert!(durations.next().is_none());
    assert_eq!(
        &aicb, chakra,
        "a field outside the approved differences changed"
    );
}

#[test]
#[ignore = "requires staged archived GPT-13B ET inputs (DAYS_CHAKRA_FIXTURES)"]
fn gpt13b_chakra_and_aicb_differ_only_in_ring_and_duration() {
    let (scenario, aicb, chakra) = prepare_pair("b4");
    assert_eq!(chakra.operations.len(), 9);
    assert_eq!(chakra.groups[0], (0..128).collect::<Vec<_>>());
    for (offset, op) in (0..8).zip(&chakra.operations[1..]) {
        let OperationKind::Collective(collective) = &op.kind else {
            panic!("expected a DP ReduceScatter, got {op:?}");
        };
        assert_eq!(op.after, [0]);
        assert_eq!(op.stream, 1);
        assert_eq!(
            chakra.groups[op.group],
            (offset..128).step_by(8).collect::<Vec<_>>()
        );
        assert_eq!(collective.algorithm, Algorithm::ReduceScatter);
        assert_eq!(collective.issue_ordinal, Some(0));
        assert_eq!(collective.bytes, 3_885_793_280);
        assert!(collective.uniform_floor);
        assert_eq!(collective.bytes / 16, 242_862_080);
    }
    assert_only_ring_and_duration_differ(
        aicb,
        &chakra,
        &[(18_640_246, 18_630_801)],
        |algo, ordinal, hosts| {
            assert_eq!((algo, ordinal), (Algorithm::ReduceScatter, 0));
            Some(vec![hosts.to_vec()])
        },
    );
    let image = compile_config(&scenario).expect("compile archived GPT-13B Chakra scenario");
    let (with_manifest, manifest) = compile_config_with_manifest(&scenario, RouteWorkers::serial())
        .expect("compile archived GPT-13B Chakra scenario through the CLI entry point");
    assert!(manifest.is_none());
    assert_eq!(image.flows.len(), 2_048);
    assert!(
        image == with_manifest,
        "Chakra compile entry points produced different images"
    );
}

/// The 51 duration pairs in trace order, including all three data forks.
fn mini_moe_128_gbs64_durations() -> Vec<(u64, u64)> {
    let mut durations = vec![(3_876, 3_466)];
    for _ in 0..11 {
        durations.extend([(904, 601), (653, 249)]);
    }
    durations.extend([(904, 601), (4_167, 3_142)]);
    for _ in 0..11 {
        durations.extend([(910, 601), (116, 1)]);
    }
    durations.extend([(910, 601), (122, 1), (4, 1), (4, 1)]);
    durations
}

#[test]
#[ignore = "requires staged archived 128-rank MoE GBS64 ET inputs (DAYS_CHAKRA_FIXTURES)"]
fn mini_moe_128_gbs64_preserves_model_operations_and_data_queue_joins() {
    let (scenario, aicb, chakra) = prepare_pair("mini_m2s");
    assert_eq!(chakra.operations.len(), 373);
    let mut occurrences = [0; 51];
    for op in &chakra.operations {
        let OperationKind::Collective(collective) = &op.kind else {
            continue;
        };
        let ordinal = collective.issue_ordinal.expect("collective issue ordinal") as usize;
        occurrences[ordinal] += 1;
        let hosts = &chakra.groups[op.group];
        let (algorithm, bytes, ranks, stream) = match ordinal {
            0..=47 => (Algorithm::AllToAll, 65_536, 32, 0),
            48 => (Algorithm::ReduceScatter, 294_912, 2, 1),
            49 => (Algorithm::ReduceScatter, 3_762_368, 64, 1),
            50 => (Algorithm::AllGather, 147_456, 2, 1),
            _ => panic!("unexpected issue ordinal {ordinal}"),
        };
        assert_eq!(
            (
                collective.algorithm,
                collective.bytes,
                hosts.len(),
                op.stream
            ),
            (algorithm, bytes, ranks, stream)
        );
        assert!(collective.uniform_floor);
        if ordinal == 49 {
            let per_rank = collective.bytes / ranks as u64;
            assert_eq!((per_rank / 4, per_rank), (14_696, 58_787));
        }
    }
    assert_eq!(occurrences[..48], [4; 48]);
    assert_eq!(occurrences[48..], [64, 2, 64]);
    let durations = mini_moe_128_gbs64_durations();
    assert_eq!(durations.iter().map(|entry| entry.0).sum::<u64>(), 38_400);
    assert_eq!(durations.iter().map(|entry| entry.1).sum::<u64>(), 23_785);
    assert_only_ring_and_duration_differ(aicb, &chakra, &durations, |algo, ordinal, hosts| {
        match ordinal {
            0..=47 => {
                assert_eq!(algo, Algorithm::AllToAll);
                None
            }
            48 | 50 => Some(vec![hosts.to_vec()]),
            49 => {
                let half = hosts[0];
                assert_eq!(hosts, (half..128).step_by(2).collect::<Vec<_>>());
                Some(
                    (0..4)
                        .map(|rotation| {
                            (0..16)
                                .flat_map(|server| {
                                    (0..4).map(move |local| {
                                        half + 8 * server + 2 * ((local + rotation) % 4)
                                    })
                                })
                                .collect()
                        })
                        .collect(),
                )
            }
            _ => panic!("unexpected issue ordinal {ordinal}"),
        }
    });
    let image =
        compile_config(&scenario).expect("compile archived 128-rank MoE GBS64 Chakra scenario");
    assert_eq!(image.host_states.len(), 128);
}

#[test]
fn dp_3layer_is_refused_by_the_normal_scenario_entry_point() {
    let directory = tempfile::tempdir().expect("temporary scenario directory");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for rank in 0..8 {
        let name = format!("dp_3layer.{rank}.et");
        fs::copy(
            fixtures.join("chakra/dp_3layer").join(&name),
            directory.path().join(name),
        )
        .expect("stage pinned rank ET");
    }
    fs::copy(
        fixtures.join("aicb/SimAI.conf"),
        directory.path().join("SimAI.conf"),
    )
    .expect("stage pinned SimAI configuration");
    let (topology, _) = GPT13B_SCENARIO
        .split_once("[workload.aicb]")
        .expect("GPT-13B topology");
    let topology = topology.replace("gpus = 128", "gpus = 8");
    let path = directory.path().join("dp_3layer.toml");
    fs::write(
        &path,
        format!(
            "{topology}[workload.chakra]\n\
        et_prefix = \"dp_3layer\"\n\
        simai_conf = \"SimAI.conf\"\n\
        simai_conf_sha256 = \"1fe56bee9c2a0e0f27fdbe816c2c51c9254b5d5a6c5e05adaac347a758e77fcf\"\n"
        ),
    )
    .expect("write scenario");
    let error = compile_config(&path).expect_err("dp_3layer has an unsupported model DAG");
    assert!(
        error.to_string().contains("UnsupportedChakraDependencies"),
        "{error}"
    );
}

fn oversized_bdp_error(scenario: &str) -> String {
    let directory = tempfile::tempdir().expect("temporary scenario directory");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb");
    for name in ["SimAI.conf", "gpt13b-w128-tp8-pp2-gbs8.txt"] {
        fs::copy(fixtures.join(name), directory.path().join(name)).expect("stage pinned input");
    }
    let path = directory.path().join("unrepresentable-bdp.toml");
    let scenario = scenario.replace("link_delay_ns = 500", "link_delay_ns = 1000000000000000000");
    fs::write(&path, scenario).expect("write scenario");
    compile_config(&path)
        .expect_err("the rail fabric BDP cannot be represented")
        .to_string()
}

#[test]
fn chakra_refuses_an_unrepresentable_rail_bdp_before_reading_rank_files() {
    let (topology, _) = GPT13B_SCENARIO
        .split_once("[workload.aicb]")
        .expect("GPT-13B topology");
    let scenario = format!(
        "{topology}[workload.chakra]\n\
        et_prefix = \"mini_b4/mini_b4\"\n\
        comm_groups = \"mini_b4/comm_groups.json\"\n\
        simai_conf = \"SimAI.conf\"\n\
        simai_conf_sha256 = \"1fe56bee9c2a0e0f27fdbe816c2c51c9254b5d5a6c5e05adaac347a758e77fcf\"\n"
    );
    let error = oversized_bdp_error(&scenario);
    assert!(error.contains("InvalidChakraScenario"), "{error}");
    assert!(
        error.contains("maximum BDP does not fit in u64 bytes"),
        "{error}"
    );
}

#[test]
fn aicb_refuses_an_unrepresentable_rail_bdp() {
    // Remove the optional exact topology pin so the changed delay reaches the shared BDP check.
    let scenario =
        GPT13B_SCENARIO.replace("topology = \"Spectrum-X_128g_8gps_100Gbps_A100\"\n", "");
    let error = oversized_bdp_error(&scenario);
    assert!(
        error.contains("AICB scenario: the rail fabric: maximum BDP does not fit in u64 bytes"),
        "{error}"
    );
}
