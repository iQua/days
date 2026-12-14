use rand::prelude::*;
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

mod aqm;
mod days;
mod dcqcn;
mod trace;

pub use self::aqm::{AqmTraceSummary, analyze_aqm_trace};
use self::days::{
    apply_days_random_mutations, apply_days_targeted_mutations, days_max_frame_bytes,
    format_toml_document, read_days_ecn_ramp, scale_days_dcqcn_rate, scale_days_flow_sizes,
    scale_days_switch_port_rate, set_days_dcqcn_ai_hai_to_cover_max,
    set_days_dcqcn_clamp_target_rate, set_days_dcqcn_g, set_days_dcqcn_min_rate_ratio,
    set_days_dcqcn_u64, set_days_ecn_ramp,
};
pub use self::dcqcn::{DCQCN_ALPHA_ONE_Q63, DcqcnTraceSummary, analyze_dcqcn_trace};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TestGenEngine {
    Legacy,
    #[default]
    Days,
}

impl TestGenEngine {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Legacy => "legacy",
            Self::Days => "days",
        }
    }
}

#[derive(Debug, Clone)]
pub struct TestGenOptions {
    pub engine: TestGenEngine,
    pub corpus_root: PathBuf,
    pub checker_dir: PathBuf,
    pub leanguard_run: Option<PathBuf>,
    pub legacy_runner: Option<PathBuf>,
    pub allow_nondeterministic: bool,
}

#[derive(Debug, Serialize)]
pub struct SeedIndexSummary {
    pub seeds_source: String,
    pub corpus_root: String,
    pub seeds_added: usize,
    pub seeds_index_path: String,
}

#[derive(Debug, Serialize)]
pub struct FuzzSummary {
    pub engine: TestGenEngine,
    pub budget: usize,
    pub attempted: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub errors: usize,
    pub lowering_failures: usize,
    pub coverage_union: Vec<String>,
    pub corpus_root: String,
}

#[derive(Debug, Serialize)]
pub struct ReplaySummary {
    pub case_dir: String,
    pub accept: bool,
    pub run_summary_path: String,
}

#[derive(Debug, Serialize)]
pub struct MinimizeSummary {
    pub case_dir: String,
    pub iterations: usize,
    pub kept_changes: usize,
    pub accept: bool,
    pub minimized_config_path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub skip_reason: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct CampaignSummary {
    pub engine: TestGenEngine,
    pub protocol: String,
    pub budget: usize,
    pub attempted: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub errors: usize,
    pub lowering_failures: usize,
    pub coverage_union: Vec<String>,
    pub protocol_coverpoints_hit: Vec<String>,
    pub protocol_coverpoints_total: usize,
    pub corpus_root: String,
    pub dry_run: bool,
    pub planned: Vec<CampaignPlannedCase>,
}

#[derive(Debug, Serialize)]
pub struct CampaignPlannedCase {
    pub case_id: String,
    pub seed_id: String,
    pub seed_path: String,
    pub mutations: Vec<Mutation>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TargetProtocol {
    Dcqcn,
    Aqm,
    Pfc,
    Drr,
    Wfq,
    Wrr,
    Tcp,
    Cubic,
    Sp,
}

/// Days protocol registry entry: maps a test-generation protocol to its Days
/// checker binary, optional subcommand, `RunSummaryV1` checker IDs, primary
/// trace file, seed tags, and semantic coverpoint catalog.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DaysProtocolSpec {
    pub protocol: TargetProtocol,
    pub name: &'static str,
    pub checker_exe: &'static str,
    pub subcommand: Option<&'static str>,
    pub checker_ids: &'static [&'static str],
    pub trace_file: &'static str,
    pub seed_tags: &'static [&'static str],
    pub coverpoints: &'static [&'static str],
}

pub const DAYS_DCQCN_COVERPOINTS: &[&str] = &[
    "additive_increase",
    "advance_rate_update",
    "alpha_decay",
    "alpha_increase",
    "coincident_increase_decrease",
    "decrease_cut",
    "decrease_keeps_target",
    "decrease_updates_target",
    "fast_recovery",
    "feedback_decrease_gated",
    "feedback_decrease_opened",
    "first_feedback_arm",
    "freeze_armed",
    "freeze_unarmed",
    "hyper_increase",
    "increase_odd_average_floor",
    "rate_clamped_min",
    "target_clamped_max",
    "tick_idle",
    "tick_rate_update",
];

pub const DAYS_AQM_COVERPOINTS: &[&str] = &[
    "at_capacity_admit",
    "at_kmax_boundary",
    "at_kmin_ramp_boundary",
    "at_or_above_kmax",
    "below_kmin",
    "byte_cap_drop",
    "byte_overflow_drop",
    "ce_already_set",
    "inside_ramp_mark",
    "inside_ramp_pass",
    "multihop_payload",
    "non_data_at_or_above_kmin",
    "non_data_below_kmin",
];

pub const DAYS_PFC_COVERPOINTS: &[&str] = &[
    "admit_below_xoff",
    "admit_while_asserted",
    "control_pause",
    "control_resume",
    "control_resume_still_paused",
    "drain_above_xon",
    "drain_while_unasserted",
    "multi_controller_pause",
    "multi_priority_seen",
    "occ_eq_xoff",
    "occ_eq_xon",
    "occ_gt_xoff",
    "occ_lt_xon",
    "pause_assert",
    "resume_assert",
];

pub const DAYS_DRR_COVERPOINTS: &[&str] = &[
    "class_count_ge_2",
    "deficit_exact_zero_nonempty",
    "deficit_positive_remaining",
    "deficit_reset_on_drain",
    "multi_class_eligible",
    "multi_wrap_grant",
    "other_class_accumulates_deficit",
    "scan_advance_no_wrap",
    "scan_steps_zero",
    "single_wrap_grant",
];

pub const DAYS_WFQ_COVERPOINTS: &[&str] = &[
    "class_count_ge_2",
    "complete_drains_idle",
    "complete_nonempty",
    "enqueue_start_from_prev_finish",
    "enqueue_start_from_virtual_time",
    "enqueue_when_idle",
    "fluid_advance_exhausted",
    "fluid_advance_piecewise",
    "select_finish_tag_tie",
    "select_multi_eligible",
    "select_pfc_skips_lower_tag",
    "select_single_eligible",
    "select_with_pfc_pause",
];

pub const DAYS_WRR_COVERPOINTS: &[&str] = &[
    "advance_after_quota_exhausted",
    "class_count_ge_2",
    "full_cycle_wrap_reset",
    "multi_class_eligible",
    "quota_exhausted_on_serve",
    "skip_empty_class",
    "stay_on_cursor",
];

pub const DAYS_TCP_COVERPOINTS: &[&str] = &[
    "cubic_ca_exact",
    "cubic_duplicate_ack",
    "cubic_fast_recovery_enter",
    "cubic_k_checked",
    "cubic_new_ack_exact",
    "cubic_recovery_full_ack",
    "cubic_recovery_inflation",
    "cubic_recovery_partial_ack",
    "cubic_timeout",
    "reno_duplicate_ack",
    "reno_fast_recovery_enter",
    "reno_new_ack",
    "reno_recovery_full_ack",
    "reno_recovery_inflation",
    "reno_recovery_partial_ack",
    "reno_timeout",
];

pub const DAYS_CUBIC_COVERPOINTS: &[&str] = &[
    "cubic_ca_exact",
    "cubic_duplicate_ack",
    "cubic_fast_recovery_enter",
    "cubic_k_checked",
    "cubic_new_ack_exact",
    "cubic_recovery_full_ack",
    "cubic_recovery_inflation",
    "cubic_recovery_partial_ack",
    "cubic_timeout",
];

pub const DAYS_SP_COVERPOINTS: &[&str] = &[
    "class_count_ge_2",
    "depart",
    "enqueue",
    "equal_priority_fifo_tie",
    "higher_priority_preempts",
    "pfc_control",
    "queue_drained",
    "schedule_nonempty",
];

pub const DAYS_PROTOCOL_REGISTRY: &[DaysProtocolSpec] = &[
    DaysProtocolSpec {
        protocol: TargetProtocol::Dcqcn,
        name: "dcqcn",
        checker_exe: "days_dcqcn_check",
        subcommand: Some("trace"),
        checker_ids: &["days_dcqcn_check:trace", "days_dcqcn_check"],
        trace_file: "dcqcn_events.csv",
        seed_tags: &["has_dcqcn_flows", "has_roce_dcqcn_flows"],
        coverpoints: DAYS_DCQCN_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Aqm,
        name: "aqm",
        checker_exe: "days_aqm_check",
        subcommand: None,
        checker_ids: &["days_aqm_check"],
        trace_file: "aqm_events.csv",
        seed_tags: &["has_ecn_ramp"],
        coverpoints: DAYS_AQM_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Pfc,
        name: "pfc",
        checker_exe: "days_mechanisms_check",
        subcommand: Some("pfc"),
        checker_ids: &["days_mechanisms_check:pfc"],
        trace_file: "pfc_events.csv",
        seed_tags: &["link_mode_pfc_active"],
        coverpoints: DAYS_PFC_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Drr,
        name: "drr",
        checker_exe: "days_mechanisms_check",
        subcommand: Some("drr"),
        checker_ids: &["days_mechanisms_check:drr"],
        trace_file: "drr_events.csv",
        seed_tags: &["switch_discipline_drr"],
        coverpoints: DAYS_DRR_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Wfq,
        name: "wfq",
        checker_exe: "days_mechanisms_check",
        subcommand: Some("wfq"),
        checker_ids: &["days_mechanisms_check:wfq"],
        trace_file: "wfq_events.csv",
        seed_tags: &["switch_discipline_wfq"],
        coverpoints: DAYS_WFQ_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Wrr,
        name: "wrr",
        checker_exe: "days_mechanisms_check",
        subcommand: Some("wrr"),
        checker_ids: &["days_mechanisms_check:wrr"],
        trace_file: "wrr_events.csv",
        seed_tags: &["switch_discipline_wrr"],
        coverpoints: DAYS_WRR_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Tcp,
        name: "tcp",
        checker_exe: "days_tcp_check",
        subcommand: None,
        checker_ids: &["days_tcp_check"],
        trace_file: "tcp_events.csv",
        seed_tags: &["has_tcp_flows"],
        coverpoints: DAYS_TCP_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Cubic,
        name: "cubic",
        checker_exe: "days_tcp_check",
        subcommand: None,
        checker_ids: &["days_tcp_check"],
        trace_file: "tcp_events.csv",
        seed_tags: &["has_tcp_cubic_flows"],
        coverpoints: DAYS_CUBIC_COVERPOINTS,
    },
    DaysProtocolSpec {
        protocol: TargetProtocol::Sp,
        name: "sp",
        checker_exe: "days_sp_check",
        subcommand: None,
        checker_ids: &["days_sp_check"],
        trace_file: "sp_events.csv",
        seed_tags: &["switch_discipline_sp"],
        coverpoints: DAYS_SP_COVERPOINTS,
    },
];

pub fn days_protocol_spec(protocol: TargetProtocol) -> &'static DaysProtocolSpec {
    DAYS_PROTOCOL_REGISTRY
        .iter()
        .find(|spec| spec.protocol == protocol)
        .expect("every TargetProtocol is registered in DAYS_PROTOCOL_REGISTRY")
}

pub fn days_checker_supports_coverage(checker_id: &str) -> bool {
    DAYS_PROTOCOL_REGISTRY
        .iter()
        .any(|spec| spec.checker_ids.contains(&checker_id))
}

impl TargetProtocol {
    pub fn parse(value: &str) -> Option<Self> {
        match value.trim().to_ascii_lowercase().as_str() {
            "dcqcn" => Some(TargetProtocol::Dcqcn),
            "aqm" => Some(TargetProtocol::Aqm),
            "pfc" => Some(TargetProtocol::Pfc),
            "drr" => Some(TargetProtocol::Drr),
            "wfq" => Some(TargetProtocol::Wfq),
            "wrr" => Some(TargetProtocol::Wrr),
            "tcp" => Some(TargetProtocol::Tcp),
            "cubic" => Some(TargetProtocol::Cubic),
            "sp" => Some(TargetProtocol::Sp),
            _ => None,
        }
    }

    pub const fn as_str(&self) -> &'static str {
        match self {
            TargetProtocol::Dcqcn => "dcqcn",
            TargetProtocol::Aqm => "aqm",
            TargetProtocol::Pfc => "pfc",
            TargetProtocol::Drr => "drr",
            TargetProtocol::Wfq => "wfq",
            TargetProtocol::Wrr => "wrr",
            TargetProtocol::Tcp => "tcp",
            TargetProtocol::Cubic => "cubic",
            TargetProtocol::Sp => "sp",
        }
    }

    pub fn days_spec(self) -> &'static DaysProtocolSpec {
        days_protocol_spec(self)
    }

    fn seed_tags(self, engine: TestGenEngine) -> &'static [&'static str] {
        match engine {
            TestGenEngine::Days => self.days_spec().seed_tags,
            TestGenEngine::Legacy => match self {
                TargetProtocol::Dcqcn => &["has_dcqcn_flows"],
                TargetProtocol::Aqm => &[
                    "switch_drop_red",
                    "switch_drop_ecn_threshold",
                    "switch_drop_taildrop",
                ],
                TargetProtocol::Pfc => &["link_mode_pfc"],
                TargetProtocol::Wfq => &["switch_discipline_wfq"],
                TargetProtocol::Drr => &["switch_discipline_drr"],
                TargetProtocol::Tcp | TargetProtocol::Cubic => &["has_tcp_flows"],
                TargetProtocol::Wrr => &["switch_discipline_wrr"],
                TargetProtocol::Sp => &["switch_discipline_sp"],
            },
        }
    }

    fn expected_checkers(self, engine: TestGenEngine) -> Result<&'static [&'static str], String> {
        match engine {
            TestGenEngine::Days => Ok(self.days_spec().checker_ids),
            TestGenEngine::Legacy => match self {
                TargetProtocol::Dcqcn => Ok(&["legacy_dcqcn_check"]),
                TargetProtocol::Aqm => Ok(&["legacy_aqm_check"]),
                TargetProtocol::Pfc => Ok(&["legacy_pfc_check"]),
                TargetProtocol::Wfq => Ok(&["legacy_wfq_check"]),
                TargetProtocol::Drr => Ok(&["legacy_drr_check"]),
                TargetProtocol::Cubic => Ok(&["legacy_cubic_check"]),
                TargetProtocol::Tcp => Ok(&["days_tcp_check"]),
                TargetProtocol::Wrr | TargetProtocol::Sp => Err(format!(
                    "Protocol '{}' is supported only with --engine days",
                    self.as_str()
                )),
            },
        }
    }
}

#[derive(Debug, Clone)]
pub struct CampaignOptions {
    pub protocol: TargetProtocol,
    pub budget: usize,
    pub rng_seed: Option<u64>,
    pub goal_coverpoints: Vec<String>,
    pub max_calibration_iters: usize,
    pub seed_filter: Vec<String>,
    pub dry_run: bool,
    pub use_trace_signature: bool,
}

#[derive(Debug, Clone)]
pub struct CampaignArgs {
    pub protocol: String,
    pub budget: usize,
    pub rng_seed: Option<u64>,
    pub goal: Option<String>,
    pub max_calibration_iters: Option<usize>,
    pub seed_filter: Option<String>,
    pub dry_run: bool,
    pub use_trace_signature: bool,
}

#[derive(Debug, Serialize, Deserialize)]
struct SeedIndexV1 {
    version: u32,
    seeds: Vec<SeedIndexEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SeedIndexEntry {
    seed_id: String,
    source_path: String,
    seed_path: String,
    required_features: Vec<String>,
    protocol_tags: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Mutation {
    SetLogPath {
        value: String,
    },
    SetThreadingSingle,
    SetSeed {
        value: u64,
    },
    TweakDuration {
        from: f64,
        to: f64,
    },
    TweakInitialDelay {
        from: f64,
        to: f64,
    },
    TweakFlowCount {
        from: u32,
        to: u32,
    },
    TweakDistribution {
        field: String,
        dist_type: String,
        from: String,
        to: String,
    },
    TweakSwitchPortRate {
        from: f64,
        to: f64,
    },
    TweakSwitchCapacity {
        from: i64,
        to: i64,
    },
    TweakSwitchEcnThreshold {
        from: f64,
        to: f64,
    },
    TweakDcqcnRateGbps {
        from: f64,
        to: f64,
    },
    TweakDcqcnMinRateGbps {
        from: f64,
        to: f64,
    },
    TweakDcqcnMaxRateGbps {
        from: f64,
        to: f64,
    },
    TweakDcqcnG {
        from: f64,
        to: f64,
    },
    TweakDcqcnMiFactor {
        from: f64,
        to: f64,
    },
    TweakDcqcnAiRateGbps {
        from: f64,
        to: f64,
    },
    TweakDcqcnHaiRateGbps {
        from: f64,
        to: f64,
    },
    TweakDcqcnCnpIntervalNs {
        from: f64,
        to: f64,
    },
    TweakTrafficSize {
        from: u64,
        to: u64,
    },
    TweakPropagationNs {
        from: u64,
        to: u64,
    },
    TweakSwitchEcnRamp {
        from: String,
        to: String,
    },
    TweakSwitchWeights {
        from: Vec<u64>,
        to: Vec<u64>,
    },
    TweakSwitchPriorities {
        from: Vec<u64>,
        to: Vec<u64>,
    },
    TweakPfcThresholds {
        priority: usize,
        from: String,
        to: String,
    },
    TweakDcqcnAlphaIntervalNs {
        from: u64,
        to: u64,
    },
    TweakDcqcnDecreaseIntervalNs {
        from: u64,
        to: u64,
    },
    TweakDcqcnRpTimerNs {
        from: u64,
        to: u64,
    },
    TweakDcqcnFastRecoveryTimes {
        from: u32,
        to: u32,
    },
    TweakDcqcnClampTargetRate {
        from: bool,
        to: bool,
    },
    TweakDcqcnPacingIntervalNs {
        from: u64,
        to: u64,
    },
    TweakTcpCcAlgorithm {
        from: String,
        to: String,
    },
    ShuffleEdges,
    CalibrationStep {
        iter: usize,
        knob: String,
        from: String,
        to: String,
        reason: String,
    },
}

#[derive(Debug, Serialize, Deserialize)]
struct CaseMetadataV1 {
    version: u32,
    case_id: String,
    created_at_unix_s: u64,
    parent: CaseParent,
    paths: CasePaths,
    mutations: Vec<Mutation>,
    result: CaseResult,
    coverage: CoverageInfo,
    campaign: Option<CampaignMetadataV1>,
}

#[derive(Debug, Serialize, Deserialize)]
struct CaseParent {
    kind: String,
    id: String,
    path: String,
}

#[derive(Debug, Serialize, Deserialize)]
struct CasePaths {
    case_dir: String,
    config: String,
    log_dir: String,
    run_summary: String,
}

#[derive(Debug, Serialize, Deserialize)]
struct CaseResult {
    accept: bool,
    days_status: String,
    days_error: Option<String>,
    trace_discovery_mode: Option<String>,
    traces: Vec<String>,
}

#[derive(Debug, Serialize, Deserialize)]
struct CoverageInfo {
    mode: String,
    observed: Vec<String>,
    novelty: String,
}

#[derive(Debug, Serialize, Deserialize)]
struct CampaignMetadataV1 {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    engine: Option<TestGenEngine>,
    protocol: TargetProtocol,
    goal_coverpoints: Vec<String>,
    max_calibration_iters: usize,
    seed_filter: Vec<String>,
    rng_seed: u64,
    use_trace_signature: bool,
}

#[derive(Debug, Serialize, Deserialize)]
struct GlobalCoverageV1 {
    version: u32,
    observed: Vec<String>,
}

#[derive(Debug, Clone)]
struct CorpusPaths {
    root: PathBuf,
    seeds_dir: PathBuf,
    accepted_dir: PathBuf,
    rejected_dir: PathBuf,
    metadata_dir: PathBuf,
    work_dir: PathBuf,
}

impl CorpusPaths {
    fn new(root: &Path) -> Self {
        let root = root.to_path_buf();
        Self {
            seeds_dir: root.join("seeds"),
            accepted_dir: root.join("accepted"),
            rejected_dir: root.join("rejected"),
            metadata_dir: root.join("metadata"),
            work_dir: root.join("_work"),
            root,
        }
    }

    fn ensure(&self) -> Result<(), String> {
        fs::create_dir_all(&self.seeds_dir)
            .map_err(|e| format!("Failed to create seeds dir: {e}"))?;
        fs::create_dir_all(&self.accepted_dir)
            .map_err(|e| format!("Failed to create accepted dir: {e}"))?;
        fs::create_dir_all(&self.rejected_dir)
            .map_err(|e| format!("Failed to create rejected dir: {e}"))?;
        fs::create_dir_all(&self.metadata_dir)
            .map_err(|e| format!("Failed to create metadata dir: {e}"))?;
        fs::create_dir_all(&self.work_dir)
            .map_err(|e| format!("Failed to create work dir: {e}"))?;
        Ok(())
    }
}

pub fn seed_index(opts: &TestGenOptions, seeds_src: &Path) -> Result<SeedIndexSummary, String> {
    let corpus = CorpusPaths::new(&opts.corpus_root);
    corpus.ensure()?;

    let mut seeds = Vec::new();
    collect_toml_files(seeds_src, &mut seeds)?;
    seeds.sort();

    let mut used_ids: HashMap<String, usize> = HashMap::new();
    let mut entries = Vec::new();

    for seed_path in seeds {
        let rel = seed_path.strip_prefix(seeds_src).unwrap_or(&seed_path);
        let mut seed_id = sanitize_id(rel);
        if seed_id.is_empty() {
            seed_id = format!("seed_{}", entries.len());
        }
        if let Some(count) = used_ids.get_mut(&seed_id) {
            *count += 1;
            seed_id = format!("{seed_id}_{}", count);
        } else {
            used_ids.insert(seed_id.clone(), 0);
        }

        let dest_path = corpus.seeds_dir.join(format!("{seed_id}.toml"));
        fs::copy(&seed_path, &dest_path)
            .map_err(|e| format!("Failed to copy seed {}: {e}", seed_path.display()))?;

        let seed_value = read_toml(&seed_path)?;
        let required_features = detect_required_features_from_value(&seed_value, opts.engine);
        let protocol_tags = detect_protocol_tags_from_value(&seed_value);
        entries.push(SeedIndexEntry {
            seed_id,
            source_path: seed_path.display().to_string(),
            seed_path: dest_path.display().to_string(),
            required_features,
            protocol_tags,
        });
    }

    let index = SeedIndexV1 {
        version: 1,
        seeds: entries,
    };
    let index_path = corpus.metadata_dir.join("seeds_index.json");
    write_json(&index_path, &index)?;

    Ok(SeedIndexSummary {
        seeds_source: seeds_src.display().to_string(),
        corpus_root: corpus.root.display().to_string(),
        seeds_added: index.seeds.len(),
        seeds_index_path: index_path.display().to_string(),
    })
}

pub fn fuzz(
    opts: &TestGenOptions,
    budget: usize,
    rng_seed: Option<u64>,
) -> Result<FuzzSummary, String> {
    let corpus = CorpusPaths::new(&opts.corpus_root);
    corpus.ensure()?;

    let mut seeds = Vec::new();
    collect_toml_files(&corpus.seeds_dir, &mut seeds)?;
    seeds.sort();
    if seeds.is_empty() {
        return Err("No seeds found; run `leanguard-testgen seed-index` first.".to_string());
    }

    let seed = rng_seed.unwrap_or_else(default_rng_seed);
    let mut rng = StdRng::seed_from_u64(seed);

    let leanguard_run = resolve_leanguard_run(opts.leanguard_run.as_deref())?;
    let global_coverage_path = corpus.metadata_dir.join("global_coverage.json");
    let mut global_coverage = load_global_coverage_set(&global_coverage_path)?;

    let mut attempted = 0;
    let mut accepted = 0;
    let mut rejected = 0;
    let mut errors = 0;
    let mut lowering_failures = 0;
    let mut run_coverage_union = BTreeSet::new();

    for i in 0..budget {
        attempted += 1;
        let seed_path = seeds.choose(&mut rng).unwrap().clone();
        let seed_config = read_toml(&seed_path)?;

        let case_id = format!("{}_{}", unix_nanos(), i);
        let work_dir = corpus.work_dir.join(&case_id);
        fs::create_dir_all(&work_dir).map_err(|e| format!("Failed to create case dir: {e}"))?;

        let log_dir = work_dir.join("logs");
        let mut config = seed_config;
        let mut mutations = apply_base_overrides(
            &mut config,
            &log_dir,
            rng.next_u64(),
            opts.engine == TestGenEngine::Legacy,
        );
        mutations.extend(apply_random_mutations_for_engine(
            &mut config,
            &mut rng,
            opts.engine,
        ));

        let config_path = work_dir.join("config.toml");
        write_toml(&config_path, &config)?;

        let (accept, mut run_summary, parsed) = generated_case(
            run_leanguard(&leanguard_run, opts, &config_path, None),
            &mut errors,
        );
        if opts.engine == TestGenEngine::Days && is_lowering_failure(&run_summary, parsed.as_ref())
        {
            lowering_failures += 1;
        }
        if accept {
            if let Some(parsed) = parsed.as_ref() {
                run_coverage_union.extend(parsed.coverage_union.iter().cloned());
            }
        }

        let final_dir = if accept {
            accepted += 1;
            corpus.accepted_dir.join(&case_id)
        } else {
            rejected += 1;
            corpus.rejected_dir.join(&case_id)
        };
        fs::create_dir_all(&final_dir)
            .map_err(|e| format!("Failed to create final case dir: {e}"))?;

        let final_config_path = final_dir.join("config.toml");
        let final_log_dir = final_dir.join("logs");
        let final_run_summary_path = final_dir.join("run_summary.json");

        if log_dir.exists() {
            fs::rename(&log_dir, &final_log_dir)
                .map_err(|e| format!("Failed to move logs: {e}"))?;
        } else {
            fs::create_dir_all(&final_log_dir)
                .map_err(|e| format!("Failed to create log dir: {e}"))?;
        }

        let mut final_config = read_toml(&config_path)?;
        apply_log_path(&mut final_config, &final_log_dir);
        write_toml(&final_config_path, &final_config)?;

        relocate_summary(
            &mut run_summary,
            &final_config_path,
            &log_dir,
            &final_log_dir,
        );
        write_json(&final_run_summary_path, &run_summary)?;

        let mutations_path = final_dir.join("mutations.json");
        write_json(&mutations_path, &mutations)?;

        let coverage_info = build_coverage_info(
            parsed.as_ref(),
            &final_log_dir,
            accept,
            Some(&mut global_coverage),
            false,
        );
        if accept && coverage_info.novelty == "new" {
            save_global_coverage_set(&global_coverage_path, &global_coverage)?;
        }

        let metadata_path = corpus.metadata_dir.join(format!("{case_id}.json"));
        let parent = CaseParent {
            kind: "seed".to_string(),
            id: seed_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("unknown")
                .to_string(),
            path: seed_path.display().to_string(),
        };
        let metadata = build_case_metadata(BuildCaseMetadataArgs {
            case_id: &case_id,
            parent,
            case_dir: &canonical_case_dir(&final_dir)?,
            config_path: &final_config_path,
            log_dir: &final_log_dir,
            run_summary_path: &final_run_summary_path,
            mutations,
            parsed,
            coverage: Some(coverage_info),
            campaign: None,
        });
        write_json(&metadata_path, &metadata)?;

        fs::remove_dir_all(&work_dir).ok();
    }

    Ok(FuzzSummary {
        engine: opts.engine,
        budget,
        attempted,
        accepted,
        rejected,
        errors,
        lowering_failures,
        coverage_union: run_coverage_union.into_iter().collect(),
        corpus_root: corpus.root.display().to_string(),
    })
}

pub fn campaign(opts: &TestGenOptions, args: CampaignArgs) -> Result<CampaignSummary, String> {
    let protocol = TargetProtocol::parse(&args.protocol)
        .ok_or_else(|| format!("Unknown protocol '{}'", args.protocol))?;
    let goal_coverpoints = parse_list(args.goal);
    let seed_filter = parse_list(args.seed_filter);
    let campaign_opts = CampaignOptions {
        protocol,
        budget: args.budget,
        rng_seed: args.rng_seed,
        goal_coverpoints,
        max_calibration_iters: args.max_calibration_iters.unwrap_or(0),
        seed_filter,
        dry_run: args.dry_run,
        use_trace_signature: args.use_trace_signature,
    };
    campaign_with_options(opts, campaign_opts)
}

fn campaign_with_options(
    opts: &TestGenOptions,
    campaign_opts: CampaignOptions,
) -> Result<CampaignSummary, String> {
    let expected_checkers = campaign_opts.protocol.expected_checkers(opts.engine)?;
    let protocol_coverpoints_total = match opts.engine {
        TestGenEngine::Days => campaign_opts.protocol.days_spec().coverpoints.len(),
        TestGenEngine::Legacy => 0,
    };

    let corpus = CorpusPaths::new(&opts.corpus_root);
    corpus.ensure()?;

    let mut seeds = load_seed_entries(&corpus, opts.engine)?;
    if seeds.is_empty() {
        return Err("No seeds found; run `leanguard-testgen seed-index` first.".to_string());
    }

    seeds.retain(|entry| seed_matches_filters(entry, &campaign_opts.seed_filter));
    if seeds.is_empty() {
        return Err("No seeds matched seed-filter criteria.".to_string());
    }

    let protocol_candidates: Vec<SeedIndexEntry> = seeds
        .into_iter()
        .filter(|entry| seed_matches_protocol(entry, campaign_opts.protocol, opts.engine))
        .collect();
    if protocol_candidates.is_empty() {
        return Err(format!(
            "No seeds matched protocol {} (tags: {}).",
            campaign_opts.protocol.as_str(),
            campaign_opts.protocol.seed_tags(opts.engine).join(", ")
        ));
    }

    let seed = campaign_opts.rng_seed.unwrap_or_else(default_rng_seed);
    let mut rng = StdRng::seed_from_u64(seed);
    let mut planned = Vec::new();

    if campaign_opts.dry_run {
        for i in 0..campaign_opts.budget {
            let entry = protocol_candidates.choose(&mut rng).unwrap().clone();
            let seed_path = PathBuf::from(&entry.seed_path);
            let mut config = read_toml(&seed_path)?;
            let case_id = format!("{}_{}", unix_nanos(), i);
            let log_dir = corpus.work_dir.join(&case_id).join("logs");
            let mut mutations = apply_base_overrides(
                &mut config,
                &log_dir,
                rng.next_u64(),
                opts.engine == TestGenEngine::Legacy,
            );
            mutations.extend(apply_campaign_mutations(
                &mut config,
                &mut rng,
                opts.engine,
                campaign_opts.protocol,
                &campaign_opts.goal_coverpoints,
            ));
            planned.push(CampaignPlannedCase {
                case_id,
                seed_id: entry.seed_id,
                seed_path: entry.seed_path,
                mutations,
            });
        }

        return Ok(CampaignSummary {
            engine: opts.engine,
            protocol: campaign_opts.protocol.as_str().to_string(),
            budget: campaign_opts.budget,
            attempted: campaign_opts.budget,
            accepted: 0,
            rejected: 0,
            errors: 0,
            lowering_failures: 0,
            coverage_union: Vec::new(),
            protocol_coverpoints_hit: Vec::new(),
            protocol_coverpoints_total,
            corpus_root: corpus.root.display().to_string(),
            dry_run: true,
            planned,
        });
    }

    let leanguard_run = resolve_leanguard_run(opts.leanguard_run.as_deref())?;
    let global_coverage_path = corpus.metadata_dir.join("global_coverage.json");
    let mut global_coverage = load_global_coverage_set(&global_coverage_path)?;

    let mut attempted = 0;
    let mut accepted = 0;
    let mut rejected = 0;
    let mut errors = 0;
    let mut lowering_failures = 0;
    let mut campaign_coverage_union = BTreeSet::new();
    let mut protocol_coverpoints_hit = BTreeSet::new();

    for i in 0..campaign_opts.budget {
        attempted += 1;
        let entry = protocol_candidates.choose(&mut rng).unwrap().clone();
        let seed_path = PathBuf::from(&entry.seed_path);
        let seed_config = read_toml(&seed_path)?;

        let case_id = format!("{}_{}", unix_nanos(), i);
        let work_dir = corpus.work_dir.join(&case_id);
        fs::create_dir_all(&work_dir).map_err(|e| format!("Failed to create case dir: {e}"))?;

        let log_dir = work_dir.join("logs");
        let mut config = seed_config;
        let mut mutations = apply_base_overrides(
            &mut config,
            &log_dir,
            rng.next_u64(),
            opts.engine == TestGenEngine::Legacy,
        );
        mutations.extend(apply_campaign_mutations(
            &mut config,
            &mut rng,
            opts.engine,
            campaign_opts.protocol,
            &campaign_opts.goal_coverpoints,
        ));

        let config_path = work_dir.join("config.toml");
        let mut accept;
        let mut run_summary;
        let mut parsed: Option<ParsedRunSummary>;

        let campaign_metadata = CampaignMetadataV1 {
            engine: Some(opts.engine),
            protocol: campaign_opts.protocol,
            goal_coverpoints: campaign_opts.goal_coverpoints.clone(),
            max_calibration_iters: campaign_opts.max_calibration_iters,
            seed_filter: campaign_opts.seed_filter.clone(),
            rng_seed: seed,
            use_trace_signature: campaign_opts.use_trace_signature,
        };
        let max_iters = campaign_opts.max_calibration_iters;
        let mut iter = 0;
        loop {
            if log_dir.exists() {
                fs::remove_dir_all(&log_dir).ok();
            }
            fs::create_dir_all(&log_dir).map_err(|e| format!("Failed to create log dir: {e}"))?;
            apply_log_path(&mut config, &log_dir);
            write_toml(&config_path, &config)?;

            (accept, run_summary, parsed) = generated_case(
                run_leanguard(&leanguard_run, opts, &config_path, Some(&campaign_metadata)),
                &mut errors,
            );
            let mut dcqcn_summary: Option<DcqcnTraceSummary> = None;
            let mut aqm_summary: Option<AqmTraceSummary> = None;

            if accept && opts.engine == TestGenEngine::Days {
                let trace_path = log_dir.join(campaign_opts.protocol.days_spec().trace_file);
                if trace_path.exists() {
                    match campaign_opts.protocol {
                        TargetProtocol::Dcqcn => {
                            if let Ok(summary) = analyze_dcqcn_trace(&trace_path) {
                                dcqcn_summary = Some(summary);
                            }
                        }
                        TargetProtocol::Aqm => {
                            if let Ok(summary) = analyze_aqm_trace(&trace_path) {
                                aqm_summary = Some(summary);
                            }
                        }
                        _ => {}
                    }
                }
            }

            let observed = observed_protocol_coverpoints(
                opts.engine,
                campaign_opts.protocol,
                parsed.as_ref(),
                dcqcn_summary.as_ref(),
                aqm_summary.as_ref(),
            );
            let goal_met = goals_satisfied(&campaign_opts.goal_coverpoints, &observed);

            if !accept || goal_met || iter >= max_iters || opts.engine != TestGenEngine::Days {
                break;
            }

            let change = match campaign_opts.protocol {
                TargetProtocol::Dcqcn => calibrate_dcqcn(
                    &mut config,
                    dcqcn_summary.as_ref(),
                    &observed,
                    &campaign_opts.goal_coverpoints,
                    iter,
                ),
                TargetProtocol::Aqm => calibrate_aqm(
                    &mut config,
                    aqm_summary.as_ref(),
                    &observed,
                    &campaign_opts.goal_coverpoints,
                    iter,
                ),
                _ => None,
            };

            if let Some(change) = change {
                let calibration_step = Mutation::CalibrationStep {
                    iter,
                    knob: change.reason.knob.to_string(),
                    from: change.reason.from,
                    to: change.reason.to,
                    reason: change.reason.reason,
                };
                for mutation in change.mutations {
                    mutations.push(mutation);
                }
                mutations.push(calibration_step);
                iter += 1;
                continue;
            }

            break;
        }

        if opts.engine == TestGenEngine::Days && is_lowering_failure(&run_summary, parsed.as_ref())
        {
            lowering_failures += 1;
        }
        if accept {
            if let Some(parsed) = parsed.as_ref() {
                campaign_coverage_union.extend(parsed.coverage_union.iter().cloned());
                for &checker_id in expected_checkers {
                    if let Some(points) = parsed.per_checker_coverage.get(checker_id) {
                        match opts.engine {
                            TestGenEngine::Days => {
                                let catalog = campaign_opts.protocol.days_spec().coverpoints;
                                for point in points {
                                    if catalog.contains(&point.as_str()) {
                                        protocol_coverpoints_hit.insert(point.clone());
                                    }
                                }
                            }
                            TestGenEngine::Legacy => {
                                protocol_coverpoints_hit.extend(points.iter().cloned());
                            }
                        }
                    }
                }
            }
        }

        let final_dir = if accept {
            accepted += 1;
            corpus.accepted_dir.join(&case_id)
        } else {
            rejected += 1;
            corpus.rejected_dir.join(&case_id)
        };
        fs::create_dir_all(&final_dir)
            .map_err(|e| format!("Failed to create final case dir: {e}"))?;

        let final_config_path = final_dir.join("config.toml");
        let final_log_dir = final_dir.join("logs");
        let final_run_summary_path = final_dir.join("run_summary.json");

        if log_dir.exists() {
            fs::rename(&log_dir, &final_log_dir)
                .map_err(|e| format!("Failed to move logs: {e}"))?;
        } else {
            fs::create_dir_all(&final_log_dir)
                .map_err(|e| format!("Failed to create log dir: {e}"))?;
        }

        let mut final_config = read_toml(&config_path)?;
        apply_log_path(&mut final_config, &final_log_dir);
        write_toml(&final_config_path, &final_config)?;

        relocate_summary(
            &mut run_summary,
            &final_config_path,
            &log_dir,
            &final_log_dir,
        );
        write_json(&final_run_summary_path, &run_summary)?;

        let mutations_path = final_dir.join("mutations.json");
        write_json(&mutations_path, &mutations)?;

        let coverage_info = build_coverage_info(
            parsed.as_ref(),
            &final_log_dir,
            accept,
            Some(&mut global_coverage),
            campaign_opts.use_trace_signature,
        );
        if accept && coverage_info.novelty == "new" {
            save_global_coverage_set(&global_coverage_path, &global_coverage)?;
        }

        let metadata_path = corpus.metadata_dir.join(format!("{case_id}.json"));
        let parent = CaseParent {
            kind: "seed".to_string(),
            id: entry.seed_id.clone(),
            path: entry.seed_path.clone(),
        };
        let metadata = build_case_metadata(BuildCaseMetadataArgs {
            case_id: &case_id,
            parent,
            case_dir: &canonical_case_dir(&final_dir)?,
            config_path: &final_config_path,
            log_dir: &final_log_dir,
            run_summary_path: &final_run_summary_path,
            mutations,
            parsed,
            coverage: Some(coverage_info),
            campaign: Some(campaign_metadata),
        });
        write_json(&metadata_path, &metadata)?;

        fs::remove_dir_all(&work_dir).ok();
    }

    Ok(CampaignSummary {
        engine: opts.engine,
        protocol: campaign_opts.protocol.as_str().to_string(),
        budget: campaign_opts.budget,
        attempted,
        accepted,
        rejected,
        errors,
        lowering_failures,
        coverage_union: campaign_coverage_union.into_iter().collect(),
        protocol_coverpoints_hit: protocol_coverpoints_hit.into_iter().collect(),
        protocol_coverpoints_total,
        corpus_root: corpus.root.display().to_string(),
        dry_run: false,
        planned,
    })
}

fn canonical_case_dir(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("Cannot resolve case directory {}: {e}", path.display()))
}

fn read_case_metadata(
    path: &Path,
    case_id: &str,
    case_dir: &Path,
    corpus: &CorpusPaths,
) -> Result<Option<CaseMetadataV1>, String> {
    // A generated case must use its own corpus, even if replay is invoked
    // from inside the case with the default --corpus-root.
    let owner = case_dir
        .parent()
        .filter(|dir| dir.ends_with("accepted") || dir.ends_with("rejected"))
        .and_then(Path::parent)
        .filter(|root| {
            case_dir.join("mutations.json").is_file()
                || root
                    .join("metadata")
                    .join(format!("{case_id}.json"))
                    .is_file()
        });
    if let Some(root) = owner {
        if corpus.root.canonicalize().as_deref().ok() != Some(root) {
            return Err(format!(
                "Use --corpus-root {} for this case",
                root.display()
            ));
        }
    }
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && owner.is_none() => return Ok(None),
        Err(e) => return Err(format!("Cannot inspect {}: {e}", path.display())),
        Ok(meta) if !meta.is_file() => {
            return Err(format!("Expected a file at {}", path.display()));
        }
        Ok(_) => {}
    }
    let bytes = fs::read(path).map_err(|e| format!("Cannot read {}: {e}", path.display()))?;
    let saved: CaseMetadataV1 = serde_json::from_slice(&bytes)
        .map_err(|e| format!("Invalid case metadata {}: {e}", path.display()))?;
    // Older V1 generators recorded paths relative to their working directory.
    let recorded = Path::new(&saved.paths.case_dir);
    let relative_match = owner.is_some()
        && recorded.is_relative()
        && recorded.components().count() >= 2
        && case_dir.ends_with(recorded);
    if saved.version != 1
        || saved.case_id != case_id
        || (!relative_match && canonical_case_dir(recorded)? != case_dir)
    {
        return Err(format!("{} does not identify this case", path.display()));
    }
    Ok(Some(saved))
}

pub fn replay(opts: &TestGenOptions, case_dir: &Path) -> Result<ReplaySummary, String> {
    let corpus = CorpusPaths::new(&opts.corpus_root);

    // Resolve "." and aliases before choosing a record. Never write through
    // a basename collision, even on the error path for an invalid config.
    let case_dir = canonical_case_dir(case_dir)?;
    let case_id = case_dir
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("Invalid case name")?;
    if case_id.eq_ignore_ascii_case("global_coverage")
        || case_id.eq_ignore_ascii_case("seeds_index")
    {
        return Err(format!("Reserved corpus name: {case_id}"));
    }
    let metadata_path = corpus.metadata_dir.join(format!("{case_id}.json"));
    let saved = read_case_metadata(&metadata_path, case_id, &case_dir, &corpus)?;
    corpus.ensure()?;
    let campaign = saved.as_ref().and_then(|m| m.campaign.as_ref());
    let use_trace_signature = campaign.is_some_and(|c| c.use_trace_signature);
    let config_path = case_dir.join("config.toml");
    let leanguard_run = resolve_leanguard_run(opts.leanguard_run.as_deref())?;
    let log_dir = case_dir.join("logs");
    let run = read_toml(&config_path).and_then(|mut config| {
        if log_dir.exists() {
            fs::remove_dir_all(&log_dir)
                .map_err(|e| format!("Failed to clean log dir {}: {e}", log_dir.display()))?;
        }
        fs::create_dir_all(&log_dir)
            .map_err(|e| format!("Failed to create log dir {}: {e}", log_dir.display()))?;
        apply_log_path(&mut config, &log_dir);
        write_toml(&config_path, &config)?;
        run_leanguard(&leanguard_run, opts, &config_path, campaign)
    });
    // Invalidate a previous success even if discovery or invocation fails.
    // Persist both records before returning the error to the CLI.
    let (summary, parsed, error) = match run {
        Ok((summary, parsed)) => (summary, parsed, None),
        Err(error) => {
            let summary = failed_summary(&error);
            let parsed = parse_run_summary(&summary, opts.engine, use_trace_signature)?;
            (summary, parsed, Some(error))
        }
    };
    let accept = parsed.accept;
    let run_summary_path = case_dir.join("run_summary.json");
    write_json(&run_summary_path, &summary)?;

    let coverage = build_coverage_info(Some(&parsed), &log_dir, accept, None, use_trace_signature);
    let metadata = if let Some(mut saved) = saved {
        // Retain the original campaign, parent and mutations across replays.
        saved.result = case_result(Some(parsed));
        saved.coverage = coverage;
        saved
    } else {
        build_case_metadata(BuildCaseMetadataArgs {
            case_id,
            parent: CaseParent {
                kind: "case".to_string(),
                id: case_id.to_string(),
                path: case_dir.display().to_string(),
            },
            case_dir: &case_dir,
            config_path: &config_path,
            log_dir: &log_dir,
            run_summary_path: &run_summary_path,
            mutations: Vec::new(),
            parsed: Some(parsed),
            coverage: Some(coverage),
            campaign: None,
        })
    };
    write_json(&metadata_path, &metadata)?;

    if let Some(error) = error {
        return Err(error);
    }
    Ok(ReplaySummary {
        case_dir: case_dir.display().to_string(),
        accept,
        run_summary_path: run_summary_path.display().to_string(),
    })
}

// Match the first failed stage, including the exact checker diagnostic.
// Missing executables, invalid inputs and simulator failures are not
// reproductions of a checker rejection.
fn first_rejection(summary: &Value) -> Option<(&str, &str, &str)> {
    let checked_existing = summary["mode"] == "check-only" && summary["days"] == "skipped";
    if summary["accept"] != false || (summary["days"] != "ok" && !checked_existing) {
        return None;
    }
    let first = summary["checker_results"]
        .as_array()?
        .iter()
        .find(|result| result["status"] != "accept")?;
    if first["status"] != "reject" {
        return None;
    }
    let checker = first["checker"].as_str()?.trim();
    // A wrapper may print a fixed banner on one stream and the actual
    // rejection on the other. Preserve both without depending on whitespace.
    let stdout = first["stdout"].as_str().unwrap_or_default().trim();
    let stderr = first["stderr"].as_str().unwrap_or_default().trim();
    if checker.is_empty() || (stdout.is_empty() && stderr.is_empty()) {
        return None;
    }
    Some((checker, stdout, stderr))
}

pub fn minimize(
    opts: &TestGenOptions,
    case_dir: &Path,
    max_iters: usize,
) -> Result<MinimizeSummary, String> {
    let config_path = case_dir.join("config.toml");
    let mut current = read_toml(&config_path)?;
    let leanguard_run = resolve_leanguard_run(opts.leanguard_run.as_deref())?;
    let mut result = MinimizeSummary {
        case_dir: case_dir.display().to_string(),
        iterations: 0,
        kept_changes: 0,
        accept: false,
        minimized_config_path: config_path.display().to_string(),
        skip_reason: None,
    };

    // Write the scratch path only to the copy passed to the subprocess.
    // Neither a previous minimize invocation nor another candidate can seed it.
    let attempt = |config: &toml::Value| -> Result<Value, String> {
        let dir = case_dir.join(format!("minimize-{:016x}", rand::random::<u64>()));
        fs::create_dir(&dir).map_err(|e| format!("Cannot create {}: {e}", dir.display()))?;
        let mut scratch = config.clone();
        apply_log_path(&mut scratch, &dir.join("logs"));
        let path = dir.join("config.toml");
        let run = write_toml(&path, &scratch)
            .and_then(|()| invoke_leanguard(&leanguard_run, opts, &path, false));
        fs::remove_dir_all(&dir).map_err(|e| format!("Cannot remove {}: {e}", dir.display()))?;
        // A shorter duration may emit no trace. A discovery refusal cannot
        // match a rejection, but should not undo earlier successful shrinks.
        let (_, summary) = run?;
        Ok(summary)
    };

    let baseline = attempt(&current)?;
    if baseline["accept"] == true {
        return Err("Case is already accepted; minimize expects a failing case.".to_string());
    }
    let Some(target) = first_rejection(&baseline) else {
        result.skip_reason = Some("Baseline did not reproduce a checker rejection".into());
        return Ok(result);
    };
    // A saved failure can constrain the target, never replace the fresh run.
    let saved_path = case_dir.join("run_summary.json");
    match fs::read(&saved_path) {
        Ok(bytes) => {
            let saved: Value = serde_json::from_slice(&bytes)
                .map_err(|e| format!("Invalid {}: {e}", saved_path.display()))?;
            if first_rejection(&saved) != Some(target) {
                result.skip_reason =
                    Some("Baseline does not match a saved checker rejection".into());
                return Ok(result);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("Cannot read {}: {e}", saved_path.display())),
    }

    let shrinkers = [
        shrink_duration,
        shrink_flow_count,
        shrink_traffic_size_or_duration,
        shrink_uniform_ranges,
    ];
    for shrinker in shrinkers {
        if result.iterations >= max_iters {
            break;
        }
        if let Some((candidate, _)) = shrinker(&current) {
            result.iterations += 1;
            if first_rejection(&attempt(&candidate)?) == Some(target) {
                current = candidate;
                result.kept_changes += 1;
            }
        }
    }

    if result.kept_changes > 0 {
        let backup_path = case_dir.join("config.orig.toml");
        if !backup_path.exists() {
            fs::copy(&config_path, &backup_path)
                .map_err(|e| format!("Failed to back up config: {e}"))?;
        }
        write_toml(&config_path, &current)?;
    }
    Ok(result)
}

#[derive(Debug)]
struct ParsedRunSummary {
    accept: bool,
    days_status: String,
    days_error: Option<String>,
    trace_mode: Option<String>,
    traces: Vec<String>,
    coverage_union: Vec<String>,
    per_checker_coverage: BTreeMap<String, Vec<String>>,
}

fn qualified_coverpoint(checker: &str, point: &str) -> String {
    if checker.is_empty() || point.contains("::") {
        point.to_string()
    } else {
        format!("{checker}::{point}")
    }
}

fn parse_run_summary(
    value: &Value,
    engine: TestGenEngine,
    use_trace_signature: bool,
) -> Result<ParsedRunSummary, String> {
    let accept = value["accept"].as_bool().ok_or("Missing run verdict")?;
    let days_status = value
        .get("days")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown")
        .to_string();
    let days_error = value
        .get("days_error")
        .and_then(|v| v.as_str())
        .map(|s| s.to_string());
    let trace_discovery = value.get("trace_discovery");
    let trace_mode = trace_discovery
        .and_then(|v| v.get("mode"))
        .and_then(|v| v.as_str())
        .map(|s| s.to_string());
    let traces = trace_discovery
        .and_then(|v| v.get("traces"))
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(|s| s.to_string()))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();

    let results = value["checker_results"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    if accept && (days_status != "ok" || traces.is_empty() || results.is_empty()) {
        return Err("Accepted run lacks a successful simulation, traces or checker results".into());
    }
    let mut points = BTreeSet::new();
    let mut per_checker_coverage = BTreeMap::new();
    for result in results {
        let checker = result["checker"].as_str().unwrap_or_default();
        if accept && (checker.is_empty() || result["status"] != "accept") {
            return Err("Accepted run contains an unsuccessful checker".into());
        }
        let mut checker_points: Vec<String> = result["coverage"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .filter(|p| !p.trim().is_empty())
            .map(str::to_owned)
            .collect();
        checker_points.sort();
        checker_points.dedup();

        let coverage_required = match engine {
            TestGenEngine::Legacy => true,
            TestGenEngine::Days => {
                days_checker_supports_coverage(checker)
                    || result.get("coverage_path").is_some()
                    || result.get("coverage").is_some()
            }
        };
        if accept && !use_trace_signature && coverage_required && checker_points.is_empty() {
            return Err(format!("Missing checker coverpoints for {checker}"));
        }
        if !checker_points.is_empty() {
            points.extend(
                checker_points
                    .iter()
                    .map(|p| qualified_coverpoint(checker, p)),
            );
            per_checker_coverage.insert(checker.to_string(), checker_points);
        }
    }
    if accept && !use_trace_signature && points.is_empty() {
        return Err("Accepted run reported no checker coverpoints".into());
    }
    let coverage_union = points.into_iter().collect();

    Ok(ParsedRunSummary {
        accept,
        days_status,
        days_error,
        trace_mode,
        traces,
        coverage_union,
        per_checker_coverage,
    })
}

fn is_lowering_failure(summary: &Value, parsed: Option<&ParsedRunSummary>) -> bool {
    let days_status = parsed
        .map(|p| p.days_status.as_str())
        .or_else(|| summary["days"].as_str())
        .unwrap_or("");
    let days_error = parsed
        .and_then(|p| p.days_error.as_deref())
        .or_else(|| summary["days_error"].as_str())
        .unwrap_or("");
    days_status == "error"
        && (days_error.starts_with("Failed to compile config:")
            || days_error.starts_with("Failed to parse config TOML:"))
}

fn build_coverage_info(
    parsed: Option<&ParsedRunSummary>,
    log_dir: &Path,
    accept: bool,
    global: Option<&mut HashSet<String>>,
    prefer_trace_signature: bool,
) -> CoverageInfo {
    let Some(parsed) = parsed else {
        return CoverageInfo {
            mode: "stub".to_string(),
            observed: Vec::new(),
            novelty: "unknown".to_string(),
        };
    };

    let (mode, observed) = if prefer_trace_signature {
        (
            "trace_signature",
            trace_signature_entries(log_dir, &parsed.traces),
        )
    } else {
        ("checker_coverpoints", parsed.coverage_union.clone())
    };

    let novelty = if observed.is_empty() || !accept {
        "unknown".to_string()
    } else if let Some(global) = global {
        let mut is_new = false;
        for item in &observed {
            if global.insert(item.clone()) {
                is_new = true;
            }
        }
        if is_new {
            "new".to_string()
        } else {
            "redundant".to_string()
        }
    } else {
        "unknown".to_string()
    };

    CoverageInfo {
        mode: mode.to_string(),
        observed,
        novelty,
    }
}

fn observed_protocol_coverpoints(
    engine: TestGenEngine,
    protocol: TargetProtocol,
    parsed: Option<&ParsedRunSummary>,
    dcqcn_summary: Option<&DcqcnTraceSummary>,
    aqm_summary: Option<&AqmTraceSummary>,
) -> HashSet<String> {
    let mut observed = HashSet::new();
    if let Some(parsed) = parsed {
        match engine {
            TestGenEngine::Days => {
                for &checker_id in protocol.days_spec().checker_ids {
                    if let Some(points) = parsed.per_checker_coverage.get(checker_id) {
                        for item in points {
                            observed.insert(item.to_ascii_lowercase());
                        }
                    }
                }
            }
            TestGenEngine::Legacy => {
                for item in parsed.per_checker_coverage.values().flatten() {
                    observed.insert(item.to_ascii_lowercase());
                }
            }
        }
    }
    if observed.is_empty() {
        if let Some(summary) = dcqcn_summary {
            for item in summary.coverpoints() {
                observed.insert(item.to_ascii_lowercase());
            }
        }
        if let Some(summary) = aqm_summary {
            for item in summary.coverpoints() {
                observed.insert(item.to_ascii_lowercase());
            }
        }
    }
    observed
}

fn goals_satisfied(goal: &[String], observed: &HashSet<String>) -> bool {
    if goal.is_empty() {
        return true;
    }
    if observed.is_empty() {
        return false;
    }
    goal.iter()
        .all(|g| observed.contains(&g.to_ascii_lowercase()))
}

fn trace_signature_entries(log_dir: &Path, traces: &[String]) -> Vec<String> {
    let mut entries = Vec::new();
    for trace in traces {
        let path = log_dir.join(trace);
        match hash_trace_kind_sequence(&path) {
            Ok(hash) => entries.push(format!("trace_kind_hash:{trace}:{hash}")),
            Err(_) => entries.push(format!("trace_file:{trace}")),
        }
    }
    entries.sort();
    entries.dedup();
    entries
}

fn hash_trace_kind_sequence(path: &Path) -> Result<String, String> {
    let file = fs::File::open(path)
        .map_err(|e| format!("Failed to open trace {}: {e}", path.display()))?;
    let mut lines = BufReader::new(file).lines();
    let header = lines
        .next()
        .ok_or_else(|| format!("Missing CSV header in {}", path.display()))?
        .map_err(|e| format!("Failed to read header {}: {e}", path.display()))?;
    let headers: Vec<&str> = header.split(',').collect();
    let kind_idx = headers
        .iter()
        .position(|h| h.trim() == "kind")
        .ok_or_else(|| format!("Missing kind column in {}", path.display()))?;

    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    for line in lines {
        let line = line.map_err(|e| format!("Failed to read {}: {e}", path.display()))?;
        if line.trim().is_empty() {
            continue;
        }
        let kind = line
            .split(',')
            .nth(kind_idx)
            .unwrap_or("")
            .trim()
            .to_string();
        kind.hash(&mut hasher);
    }
    Ok(format!("{:016x}", hasher.finish()))
}

struct BuildCaseMetadataArgs<'a> {
    case_id: &'a str,
    parent: CaseParent,
    case_dir: &'a Path,
    config_path: &'a Path,
    log_dir: &'a Path,
    run_summary_path: &'a Path,
    mutations: Vec<Mutation>,
    parsed: Option<ParsedRunSummary>,
    coverage: Option<CoverageInfo>,
    campaign: Option<CampaignMetadataV1>,
}

fn case_result(parsed: Option<ParsedRunSummary>) -> CaseResult {
    parsed.map_or_else(
        || CaseResult {
            accept: false,
            days_status: "unknown".to_string(),
            days_error: Some("missing run summary".to_string()),
            trace_discovery_mode: None,
            traces: Vec::new(),
        },
        |parsed| CaseResult {
            accept: parsed.accept,
            days_status: parsed.days_status,
            days_error: parsed.days_error,
            trace_discovery_mode: parsed.trace_mode,
            traces: parsed.traces,
        },
    )
}

fn build_case_metadata(args: BuildCaseMetadataArgs<'_>) -> CaseMetadataV1 {
    let now = unix_seconds();
    let result = case_result(args.parsed);
    let coverage = args.coverage.unwrap_or(CoverageInfo {
        mode: "stub".to_string(),
        observed: Vec::new(),
        novelty: "unknown".to_string(),
    });

    CaseMetadataV1 {
        version: 1,
        case_id: args.case_id.to_string(),
        created_at_unix_s: now,
        parent: args.parent,
        paths: CasePaths {
            case_dir: args.case_dir.display().to_string(),
            config: args.config_path.display().to_string(),
            log_dir: args.log_dir.display().to_string(),
            run_summary: args.run_summary_path.display().to_string(),
        },
        mutations: args.mutations,
        result,
        coverage,
        campaign: args.campaign,
    }
}

fn apply_base_overrides(
    config: &mut toml::Value,
    log_dir: &Path,
    seed: u64,
    force_threading_single: bool,
) -> Vec<Mutation> {
    let mut mutations = Vec::new();
    apply_log_path(config, log_dir);
    mutations.push(Mutation::SetLogPath {
        value: log_dir.display().to_string(),
    });

    let seed_value = (seed & i64::MAX as u64) as i64;
    set_top_level(config, "seed", toml::Value::Integer(seed_value));
    mutations.push(Mutation::SetSeed {
        value: seed_value as u64,
    });

    if force_threading_single {
        set_top_level(
            config,
            "threading",
            toml::Value::String("single".to_string()),
        );
        mutations.push(Mutation::SetThreadingSingle);
    }

    mutations
}

fn apply_log_path(config: &mut toml::Value, log_dir: &Path) {
    set_top_level(
        config,
        "log_path",
        toml::Value::String(log_dir.display().to_string()),
    );
}

fn apply_random_mutations(config: &mut toml::Value, rng: &mut StdRng) -> Vec<Mutation> {
    let mut mutations = Vec::new();
    let mutators: Vec<fn(&mut toml::Value, &mut StdRng) -> Option<Mutation>> = vec![
        mutate_duration,
        mutate_flow_count,
        mutate_initial_delay,
        mutate_arr_dist,
        mutate_pkt_size_dist,
        mutate_switch_port_rate,
        mutate_switch_capacity,
        mutate_shuffle_edges,
    ];

    let target = rng.random_range(1..=3);
    let mut attempts = 0;
    while mutations.len() < target && attempts < mutators.len() * 3 {
        let idx = rng.random_range(0..mutators.len());
        if let Some(mutation) = mutators[idx](config, rng) {
            mutations.push(mutation);
        }
        attempts += 1;
    }
    mutations
}

fn apply_random_mutations_for_engine(
    config: &mut toml::Value,
    rng: &mut StdRng,
    engine: TestGenEngine,
) -> Vec<Mutation> {
    match engine {
        TestGenEngine::Days => apply_days_random_mutations(config, rng),
        TestGenEngine::Legacy => apply_random_mutations(config, rng),
    }
}

fn apply_campaign_mutations(
    config: &mut toml::Value,
    rng: &mut StdRng,
    engine: TestGenEngine,
    protocol: TargetProtocol,
    goal: &[String],
) -> Vec<Mutation> {
    match engine {
        TestGenEngine::Days => {
            let mut mutations = apply_days_random_mutations(config, rng);
            mutations.extend(apply_days_targeted_mutations(config, rng, protocol));
            mutations
        }
        TestGenEngine::Legacy => {
            let mut mutations = apply_random_mutations(config, rng);
            mutations.extend(apply_targeted_mutations(config, rng, protocol, goal));
            mutations
        }
    }
}

fn apply_targeted_mutations(
    config: &mut toml::Value,
    rng: &mut StdRng,
    protocol: TargetProtocol,
    goal: &[String],
) -> Vec<Mutation> {
    match protocol {
        TargetProtocol::Dcqcn => mutate_dcqcn_targeted(config, rng, goal),
        _ => Vec::new(),
    }
}

fn mutate_duration(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let duration = get_top_level_float(config, "duration")?;
    let factors = [0.25, 0.5, 0.75, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let new_value = (duration * factor).max(0.001);
    set_top_level(config, "duration", toml::Value::Float(new_value));
    Some(Mutation::TweakDuration {
        from: duration,
        to: new_value,
    })
}

fn mutate_flow_count(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let indices = collect_indices(config, "flow_set", "flow_count");
    let idx = *indices.choose(rng)?;
    let flow_count = get_nested_u32(config, "flow_set", idx, "flow_count")?;
    let factors = [0.5, 0.75, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let mut new_value = ((flow_count as f64) * factor).round() as u32;
    if new_value == flow_count {
        new_value = flow_count.saturating_add(1).max(1);
    }
    set_nested(
        config,
        "flow_set",
        idx,
        "flow_count",
        toml::Value::Integer(new_value as i64),
    );
    Some(Mutation::TweakFlowCount {
        from: flow_count,
        to: new_value,
    })
}

fn mutate_initial_delay(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let paths = collect_traffic_paths(config);
    let path = paths.choose(rng)?.clone();
    let traffic = get_traffic_table_mut(config, &path)?;
    let current = traffic.get("initial_delay").and_then(value_to_f64)?;
    let delta = if current.abs() < f64::EPSILON {
        0.001
    } else {
        current.abs() * 0.2
    };
    let new_value = (current + if rng.random_bool(0.5) { delta } else { -delta }).max(0.0);
    traffic.insert("initial_delay".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakInitialDelay {
        from: current,
        to: new_value,
    })
}

fn mutate_arr_dist(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    mutate_distribution(config, rng, "arr_dist", 0.0)
}

fn mutate_pkt_size_dist(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    mutate_distribution(config, rng, "pkt_size_dist", 1.0)
}

fn mutate_distribution(
    config: &mut toml::Value,
    rng: &mut StdRng,
    field: &str,
    min_value: f64,
) -> Option<Mutation> {
    let paths = collect_traffic_paths(config);
    let path = paths.choose(rng)?.clone();
    let traffic = get_traffic_table_mut(config, &path)?;
    let dist = traffic.get_mut(field)?.as_table_mut()?;
    let dist_type = dist.get("type")?.as_str()?.to_string();
    let factors = [0.5, 0.75, 1.5, 2.0];
    let factor = *factors.choose(rng)?;

    match dist_type.as_str() {
        "Exp" => {
            let lambda = dist.get("lambda").and_then(value_to_f64)?;
            let new_lambda = (lambda * factor).max(0.000_001);
            dist.insert("lambda".to_string(), toml::Value::Float(new_lambda));
            Some(Mutation::TweakDistribution {
                field: field.to_string(),
                dist_type,
                from: format!("lambda={lambda}"),
                to: format!("lambda={new_lambda}"),
            })
        }
        "Uniform" => {
            let low = dist.get("low").and_then(value_to_f64)?;
            let high = dist.get("high").and_then(value_to_f64)?;
            let mut new_low = (low * factor).max(min_value);
            let mut new_high = (high * factor).max(min_value);
            if new_high < new_low {
                std::mem::swap(&mut new_low, &mut new_high);
            }
            dist.insert("low".to_string(), toml::Value::Float(new_low));
            dist.insert("high".to_string(), toml::Value::Float(new_high));
            Some(Mutation::TweakDistribution {
                field: field.to_string(),
                dist_type,
                from: format!("low={low},high={high}"),
                to: format!("low={new_low},high={new_high}"),
            })
        }
        "DiscreteUniform" => {
            let low = dist.get("low").and_then(value_to_i64)?;
            let high = dist.get("high").and_then(value_to_i64)?;
            let mut new_low = ((low as f64) * factor).round() as i64;
            let mut new_high = ((high as f64) * factor).round() as i64;
            let min_i64 = min_value.max(1.0) as i64;
            if new_low < min_i64 {
                new_low = min_i64;
            }
            if new_high < min_i64 {
                new_high = min_i64;
            }
            if new_high < new_low {
                std::mem::swap(&mut new_low, &mut new_high);
            }
            dist.insert("low".to_string(), toml::Value::Integer(new_low));
            dist.insert("high".to_string(), toml::Value::Integer(new_high));
            Some(Mutation::TweakDistribution {
                field: field.to_string(),
                dist_type,
                from: format!("low={low},high={high}"),
                to: format!("low={new_low},high={new_high}"),
            })
        }
        _ => None,
    }
}

fn mutate_switch_port_rate(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let table = config.as_table_mut()?;
    let switch = table.get_mut("switch")?.as_table_mut()?;
    let current = switch.get("port_rate").and_then(value_to_f64)?;
    let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let new_value = (current * factor).max(1.0);
    switch.insert("port_rate".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakSwitchPortRate {
        from: current,
        to: new_value,
    })
}

fn mutate_switch_capacity(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let table = config.as_table_mut()?;
    let switch = table.get_mut("switch")?.as_table_mut()?;
    let current = switch.get("capacity").and_then(value_to_i64)?;
    let factors = [0.5, 0.75, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let mut new_value = ((current as f64) * factor).round() as i64;
    if new_value < 1 {
        new_value = 1;
    }
    switch.insert("capacity".to_string(), toml::Value::Integer(new_value));
    Some(Mutation::TweakSwitchCapacity {
        from: current,
        to: new_value,
    })
}

fn mutate_shuffle_edges(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let table = config.as_table_mut()?;
    let edges = table.get_mut("edges")?.as_array_mut()?;
    if edges.len() < 2 {
        return None;
    }
    edges.shuffle(rng);
    Some(Mutation::ShuffleEdges)
}

#[derive(Debug)]
struct CalibrationReason {
    knob: &'static str,
    from: String,
    to: String,
    reason: String,
}

struct CalibrationChange {
    mutations: Vec<Mutation>,
    reason: CalibrationReason,
}

fn mutate_dcqcn_targeted(
    config: &mut toml::Value,
    rng: &mut StdRng,
    goal: &[String],
) -> Vec<Mutation> {
    // DCQCN config surface (from configs/*dcqcn*.toml):
    // - flow.traffic.dcqcn: rate_gbps, min_rate_gbps, max_rate_gbps, g, ai_rate_gbps,
    //   hai_rate_gbps, mi_factor, rtt_ns, cnp_interval_ns, pacing_interval_ns, cnp_priority
    // - switch: drop="ECN_THRESHOLD", ecn_threshold
    let mut mutations = Vec::new();
    let mutators: Vec<fn(&mut toml::Value, &mut StdRng) -> Option<Mutation>> = vec![
        mutate_dcqcn_cnp_interval,
        mutate_dcqcn_g,
        mutate_dcqcn_mi_factor,
        mutate_dcqcn_rate,
        mutate_dcqcn_rate_bounds,
        mutate_dcqcn_ai_hai,
        mutate_switch_ecn_threshold,
    ];

    let mut targeted: Vec<fn(&mut toml::Value, &mut StdRng) -> Option<Mutation>> = Vec::new();
    if goal.iter().any(|g| g.contains("cnp_ignored")) {
        targeted.push(mutate_dcqcn_cnp_interval);
    }
    if goal.iter().any(|g| g.contains("alpha")) {
        targeted.push(mutate_dcqcn_g);
        targeted.push(mutate_dcqcn_mi_factor);
    }
    if goal.iter().any(|g| g.contains("rate_clamped_min")) {
        targeted.push(mutate_dcqcn_rate_bounds);
    }
    if goal.iter().any(|g| g.contains("rate_clamped_max")) {
        targeted.push(mutate_dcqcn_rate_bounds);
        targeted.push(mutate_dcqcn_ai_hai);
    }

    let picks = if targeted.is_empty() {
        1
    } else {
        (1 + rng.random_range(0..=1)).min(targeted.len())
    };

    if targeted.is_empty() {
        for _ in 0..picks {
            let mutator = *mutators.choose(rng).unwrap();
            if let Some(mutation) = mutator(config, rng) {
                mutations.push(mutation);
            }
        }
        return mutations;
    }

    targeted.shuffle(rng);
    for mutator in targeted.into_iter().take(picks) {
        if let Some(mutation) = mutator(config, rng) {
            mutations.push(mutation);
        }
    }

    mutations
}

#[derive(Clone, Copy)]
enum TrafficContainer {
    Flow,
    FlowSet,
    Collective,
    CollectiveSet,
}

#[derive(Clone)]
pub(super) struct TrafficPath {
    container: TrafficContainer,
    index: usize,
}

impl TrafficPath {
    pub(super) fn key_and_index(&self) -> (&'static str, usize) {
        match self.container {
            TrafficContainer::Flow => ("flow", self.index),
            TrafficContainer::FlowSet => ("flow_set", self.index),
            TrafficContainer::Collective => ("collective", self.index),
            TrafficContainer::CollectiveSet => ("collective_set", self.index),
        }
    }
}

pub(super) fn collect_flow_paths(config: &toml::Value) -> Vec<TrafficPath> {
    let mut paths = Vec::new();
    collect_traffic_paths_for(config, "flow", TrafficContainer::Flow, &mut paths);
    collect_traffic_paths_for(config, "flow_set", TrafficContainer::FlowSet, &mut paths);
    paths
}

fn collect_traffic_paths(config: &toml::Value) -> Vec<TrafficPath> {
    let mut paths = Vec::new();
    collect_traffic_paths_for(config, "flow", TrafficContainer::Flow, &mut paths);
    collect_traffic_paths_for(config, "flow_set", TrafficContainer::FlowSet, &mut paths);
    collect_traffic_paths_for(
        config,
        "collective",
        TrafficContainer::Collective,
        &mut paths,
    );
    collect_traffic_paths_for(
        config,
        "collective_set",
        TrafficContainer::CollectiveSet,
        &mut paths,
    );
    paths
}

fn collect_traffic_paths_for(
    config: &toml::Value,
    key: &str,
    container: TrafficContainer,
    out: &mut Vec<TrafficPath>,
) {
    if let Some(arr) = config.get(key).and_then(|v| v.as_array()) {
        for (idx, entry) in arr.iter().enumerate() {
            if entry.get("traffic").is_some() {
                out.push(TrafficPath {
                    container,
                    index: idx,
                });
            }
        }
    }
}

fn get_traffic_table_mut<'a>(
    config: &'a mut toml::Value,
    path: &TrafficPath,
) -> Option<&'a mut toml::value::Table> {
    let table = config.as_table_mut()?;
    let (key, index) = match path.container {
        TrafficContainer::Flow => ("flow", path.index),
        TrafficContainer::FlowSet => ("flow_set", path.index),
        TrafficContainer::Collective => ("collective", path.index),
        TrafficContainer::CollectiveSet => ("collective_set", path.index),
    };
    table
        .get_mut(key)?
        .as_array_mut()?
        .get_mut(index)?
        .as_table_mut()?
        .get_mut("traffic")?
        .as_table_mut()
}

fn collect_dcqcn_paths(config: &toml::Value) -> Vec<TrafficPath> {
    let mut paths = Vec::new();
    collect_dcqcn_paths_for(config, "flow", TrafficContainer::Flow, &mut paths);
    collect_dcqcn_paths_for(config, "flow_set", TrafficContainer::FlowSet, &mut paths);
    paths
}

fn collect_dcqcn_paths_for(
    config: &toml::Value,
    key: &str,
    container: TrafficContainer,
    out: &mut Vec<TrafficPath>,
) {
    if let Some(arr) = config.get(key).and_then(|v| v.as_array()) {
        for (idx, entry) in arr.iter().enumerate() {
            let flow_type = entry
                .get("flow_type")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            if !flow_type.eq_ignore_ascii_case("dcqcn") {
                continue;
            }
            let has_dcqcn = entry
                .get("traffic")
                .and_then(|v| v.get("dcqcn"))
                .and_then(|v| v.as_table())
                .is_some();
            if has_dcqcn {
                out.push(TrafficPath {
                    container,
                    index: idx,
                });
            }
        }
    }
}

fn get_dcqcn_table_mut<'a>(
    config: &'a mut toml::Value,
    path: &TrafficPath,
) -> Option<&'a mut toml::value::Table> {
    let traffic = get_traffic_table_mut(config, path)?;
    traffic.get_mut("dcqcn")?.as_table_mut()
}

fn pick_dcqcn_path(config: &toml::Value, rng: &mut StdRng) -> Option<TrafficPath> {
    let paths = collect_dcqcn_paths(config);
    paths.choose(rng).cloned()
}

fn update_dcqcn_value(
    config: &mut toml::Value,
    rng: &mut StdRng,
    key: &str,
    new_value: f64,
) -> Option<f64> {
    let path = pick_dcqcn_path(config, rng)?;
    let table = get_dcqcn_table_mut(config, &path)?;
    let current = table.get(key).and_then(value_to_f64)?;
    table.insert(key.to_string(), toml::Value::Float(new_value));
    Some(current)
}

fn update_switch_value(config: &mut toml::Value, key: &str, new_value: f64) -> Option<f64> {
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let current = switch.get(key).and_then(value_to_f64)?;
    switch.insert(key.to_string(), toml::Value::Float(new_value));
    Some(current)
}

fn mutate_dcqcn_cnp_interval(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let candidates = [0.0, 1_000.0, 10_000.0, 100_000.0, 1_000_000.0, 10_000_000.0];
    let path = pick_dcqcn_path(config, rng)?;
    let table = get_dcqcn_table_mut(config, &path)?;
    let current = table.get("cnp_interval_ns").and_then(value_to_f64)?;
    let choices: Vec<f64> = candidates
        .iter()
        .copied()
        .filter(|v| (*v - current).abs() > f64::EPSILON)
        .collect();
    if choices.is_empty() {
        return None;
    }
    let new_value = *choices.choose(rng)?;
    table.insert("cnp_interval_ns".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakDcqcnCnpIntervalNs {
        from: current,
        to: new_value,
    })
}

fn mutate_dcqcn_g(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let candidates = [0.05, 0.1, 0.2, 0.5, 0.9];
    let new_value = *candidates.choose(rng)?;
    let current = update_dcqcn_value(config, rng, "g", new_value)?;
    if (new_value - current).abs() < f64::EPSILON {
        return None;
    }
    Some(Mutation::TweakDcqcnG {
        from: current,
        to: new_value,
    })
}

fn mutate_dcqcn_mi_factor(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let candidates = [0.1, 0.2, 0.5, 0.8];
    let new_value = *candidates.choose(rng)?;
    let current = update_dcqcn_value(config, rng, "mi_factor", new_value)?;
    if (new_value - current).abs() < f64::EPSILON {
        return None;
    }
    Some(Mutation::TweakDcqcnMiFactor {
        from: current,
        to: new_value,
    })
}

fn mutate_dcqcn_rate(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let factor = if rng.random_bool(0.5) { 0.5 } else { 2.0 };
    let path = pick_dcqcn_path(config, rng)?;
    let table = get_dcqcn_table_mut(config, &path)?;
    let current = table.get("rate_gbps").and_then(value_to_f64)?;
    let new_value = (current * factor).max(0.01);
    table.insert("rate_gbps".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakDcqcnRateGbps {
        from: current,
        to: new_value,
    })
}

fn mutate_dcqcn_rate_bounds(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let path = pick_dcqcn_path(config, rng)?;
    let table = get_dcqcn_table_mut(config, &path)?;
    let rate = table.get("rate_gbps").and_then(value_to_f64)?;
    if rng.random_bool(0.5) {
        let current = table.get("min_rate_gbps").and_then(value_to_f64)?;
        let mut new_value = (rate * 0.8).max(0.01);
        if new_value > rate {
            new_value = rate;
        }
        table.insert("min_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnMinRateGbps {
            from: current,
            to: new_value,
        })
    } else {
        let current = table.get("max_rate_gbps").and_then(value_to_f64)?;
        let mut new_value = (rate * 1.1).max(rate);
        if new_value <= rate {
            new_value = rate * 1.2;
        }
        table.insert("max_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnMaxRateGbps {
            from: current,
            to: new_value,
        })
    }
}

fn mutate_dcqcn_ai_hai(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let path = pick_dcqcn_path(config, rng)?;
    let table = get_dcqcn_table_mut(config, &path)?;
    if rng.random_bool(0.5) {
        let current = table.get("ai_rate_gbps").and_then(value_to_f64)?;
        let factor = if rng.random_bool(0.5) { 0.5 } else { 2.0 };
        let new_value = (current * factor).max(0.01);
        table.insert("ai_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnAiRateGbps {
            from: current,
            to: new_value,
        })
    } else {
        let current = table.get("hai_rate_gbps").and_then(value_to_f64)?;
        let factor = if rng.random_bool(0.5) { 0.5 } else { 2.0 };
        let new_value = (current * factor).max(0.01);
        table.insert("hai_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnHaiRateGbps {
            from: current,
            to: new_value,
        })
    }
}

fn mutate_switch_ecn_threshold(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let current = config
        .get("switch")
        .and_then(|v| v.get("ecn_threshold"))
        .and_then(value_to_f64)?;
    let factor = if rng.random_bool(0.5) { 0.5 } else { 1.5 };
    let mut new_value = (current * factor).clamp(0.01, 0.99);
    if (new_value - current).abs() < f64::EPSILON {
        new_value = (current + 0.05).clamp(0.01, 0.99);
    }
    let from = update_switch_value(config, "ecn_threshold", new_value)?;
    Some(Mutation::TweakSwitchEcnThreshold {
        from,
        to: new_value,
    })
}

fn cal_step(
    res: Option<(Vec<Mutation>, String, String)>,
    knob: &'static str,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    let (mutations, from, to) = res?;
    Some(CalibrationChange {
        mutations,
        reason: CalibrationReason {
            knob,
            from,
            to,
            reason: reason.into(),
        },
    })
}

fn cal_ecn(
    config: &mut toml::Value,
    cap: u64,
    kmin: u64,
    kmax: u64,
    pmax: f64,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_ecn_ramp(config, cap, kmin, kmax, pmax),
        "switch.ecn",
        reason,
    )
}

fn cal_dcqcn_fast_recovery(
    config: &mut toml::Value,
    steps: u32,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_dcqcn_u64(
            config,
            "fast_recovery_times",
            1,
            u64::from(steps),
            false,
            |f, t| Mutation::TweakDcqcnFastRecoveryTimes {
                from: f as u32,
                to: t as u32,
            },
        ),
        "fast_recovery_times",
        reason,
    )
}

fn cal_dcqcn_rp_timer(
    config: &mut toml::Value,
    ns: u64,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_dcqcn_u64(config, "rp_timer_ns", 900_000, ns.max(1), false, |f, t| {
            Mutation::TweakDcqcnRpTimerNs { from: f, to: t }
        }),
        "rp_timer_ns",
        reason,
    )
}

fn cal_dcqcn_decrease_interval(
    config: &mut toml::Value,
    ns: u64,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_dcqcn_u64(
            config,
            "rate_decrease_interval_ns",
            4_000,
            ns.max(1),
            false,
            |f, t| Mutation::TweakDcqcnDecreaseIntervalNs { from: f, to: t },
        ),
        "rate_decrease_interval_ns",
        reason,
    )
}

fn cal_dcqcn_cnp_interval(
    config: &mut toml::Value,
    ns: u64,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_dcqcn_u64(config, "cnp_interval_ns", 0, ns, true, |f, t| {
            Mutation::TweakDcqcnCnpIntervalNs {
                from: f as f64,
                to: t as f64,
            }
        }),
        "cnp_interval_ns",
        reason,
    )
}

fn cal_dcqcn_alpha_interval(
    config: &mut toml::Value,
    ns: u64,
    reason: impl Into<String>,
) -> Option<CalibrationChange> {
    cal_step(
        set_days_dcqcn_u64(
            config,
            "alpha_resume_interval_ns",
            1_000,
            ns.max(1),
            false,
            |f, t| Mutation::TweakDcqcnAlphaIntervalNs { from: f, to: t },
        ),
        "alpha_resume_interval_ns",
        reason,
    )
}

fn cal_extend_flow(
    config: &mut toml::Value,
    min_bytes: u64,
    reason: &str,
) -> Option<CalibrationChange> {
    cal_step(
        scale_days_flow_sizes(config, 2.0, min_bytes, 0.002),
        "traffic.size",
        reason,
    )
}

fn calibrate_dcqcn_trigger_feedback(
    config: &mut toml::Value,
    reason: &str,
) -> Option<CalibrationChange> {
    let pkt = days_max_frame_bytes(config).max(64);
    if let Some((cap, kmin, kmax, _)) = read_days_ecn_ramp(config) {
        if cap < pkt || kmin > pkt || kmax > pkt {
            if let Some(c) = cal_ecn(config, cap.max(pkt), pkt, pkt, 1.0, reason) {
                return Some(c);
            }
        }
    }
    cal_step(scale_days_dcqcn_rate(config, 2.0), "rate_gbps", reason)
        .or_else(|| {
            cal_step(
                scale_days_switch_port_rate(config, 0.5),
                "switch.port_rate",
                reason,
            )
        })
        .or_else(|| cal_extend_flow(config, 40_000, reason))
}

fn calibrate_dcqcn(
    config: &mut toml::Value,
    summary: Option<&DcqcnTraceSummary>,
    observed: &HashSet<String>,
    goal: &[String],
    iter: usize,
) -> Option<CalibrationChange> {
    let summary = summary?;
    let missing = |name: &str| {
        goal.iter().any(|g| g.eq_ignore_ascii_case(name))
            && !observed.contains(&name.to_ascii_lowercase())
    };

    if missing("freeze_unarmed") {
        if let Some((cap, kmin, _, _)) = read_days_ecn_ramp(config) {
            let hi = cap
                .saturating_mul(2)
                .max(kmin.saturating_mul(4))
                .max(200_000);
            if let Some(c) = cal_ecn(
                config,
                hi,
                hi,
                hi,
                1.0,
                "raise ECN threshold for unarmed freeze",
            ) {
                return Some(c);
            }
        }
        return cal_step(
            scale_days_dcqcn_rate(config, 0.5),
            "rate_gbps",
            "reduce rate to freeze controller unarmed",
        );
    }

    if summary.feedback_rows == 0 {
        return calibrate_dcqcn_trigger_feedback(
            config,
            "adjust ECN/load to trigger DCQCN feedback",
        );
    }

    let dec_ns = summary.decrease_interval_ns.unwrap_or(4_000);
    let inc_ns = summary.increase_interval_ns.unwrap_or(900_000);
    let fast_steps = summary.fast_recovery_steps.unwrap_or(1);

    if missing("feedback_decrease_gated") {
        if summary.feedback_rows < 2 {
            return cal_dcqcn_cnp_interval(
                config,
                (dec_ns / 2).clamp(500, 2_000),
                "shorten CNP interval to produce back-to-back feedbacks",
            )
            .or_else(|| {
                calibrate_dcqcn_trigger_feedback(
                    config,
                    "increase feedback count for feedback_decrease_gated",
                )
            });
        }
        let gap = summary.min_feedback_gap_ns.unwrap_or(dec_ns);
        if dec_ns <= gap {
            if let Some(c) = cal_dcqcn_decrease_interval(
                config,
                gap.saturating_add(2_000).clamp(4_000, 100_000),
                format!("extend decrease interval past feedback gap ({gap} ns)"),
            ) {
                return Some(c);
            }
        }
        return cal_dcqcn_cnp_interval(
            config,
            (dec_ns / 4).max(500),
            "deliver second feedback while decrease is pending",
        )
        .or_else(|| cal_extend_flow(config, 60_000, "extend flow for back-to-back feedbacks"));
    }

    if summary.total_decrease_cuts == 0 {
        let remaining = summary
            .max_time_ns
            .saturating_sub(summary.first_feedback_ns.unwrap_or(0));
        if remaining >= 2_000 {
            if let Some(c) = cal_dcqcn_decrease_interval(
                config,
                (remaining / 3).clamp(500, 4_000),
                format!("fit first decrease cut within {remaining} ns remaining horizon"),
            ) {
                return Some(c);
            }
        }
        return cal_extend_flow(config, 40_000, "extend flow past first decrease instant");
    }

    if missing("hyper_increase") {
        if fast_steps > 0 {
            if let Some(c) = cal_dcqcn_fast_recovery(
                config,
                0,
                format!(
                    "set fast_recovery_times=0 ({} stages short of hyper_increase)",
                    summary.stages_short_of_hyper
                ),
            ) {
                return Some(c);
            }
        }
        if dec_ns < 3_000 {
            if let Some(c) = cal_dcqcn_decrease_interval(
                config,
                4_000,
                "widen decrease interval for 2+ increase fires",
            ) {
                return Some(c);
            }
        }
        let target_rp = (dec_ns / 4).clamp(500, 2_000);
        if inc_ns > target_rp {
            if let Some(c) = cal_dcqcn_rp_timer(
                config,
                target_rp,
                format!(
                    "fit 2+ increase fires inside {dec_ns} ns decrease interval ({} stages short)",
                    summary.stages_short_of_hyper
                ),
            ) {
                return Some(c);
            }
        }
        if iter.is_multiple_of(2) {
            if let Some(c) =
                cal_extend_flow(config, 60_000, "extend flow lifetime for hyper_increase")
            {
                return Some(c);
            }
        }
        return cal_dcqcn_decrease_interval(
            config,
            dec_ns.saturating_mul(2).min(50_000),
            "widen quiet recovery window for hyper_increase",
        );
    }

    if missing("target_clamped_max") {
        let gap = summary.min_target_to_max_gap_bps.unwrap_or(u64::MAX);
        let max_delta = summary
            .additive_rate_bps
            .unwrap_or(0)
            .max(summary.hyper_rate_bps.unwrap_or(0));
        if gap > max_delta || max_delta == 0 {
            if let Some(c) = cal_step(
                set_days_dcqcn_ai_hai_to_cover_max(config),
                "ai_rate_gbps",
                format!("raise AI/HAI increment above {gap} bps target-to-max gap"),
            ) {
                return Some(c);
            }
        }
        if fast_steps > 0 {
            if let Some(c) =
                cal_dcqcn_fast_recovery(config, 0, "enter additive increase on first increase fire")
            {
                return Some(c);
            }
        }
        if dec_ns < 2_000 {
            if let Some(c) = cal_dcqcn_decrease_interval(
                config,
                4_000,
                "widen decrease interval so additive increase fires",
            ) {
                return Some(c);
            }
        }
        let target_rp = (dec_ns / 2).clamp(500, 4_000);
        if inc_ns > target_rp {
            if let Some(c) = cal_dcqcn_rp_timer(
                config,
                target_rp,
                format!("shorten rp_timer_ns below {dec_ns} ns decrease interval"),
            ) {
                return Some(c);
            }
        }
        return cal_extend_flow(config, 60_000, "extend flow for target_clamped_max");
    }

    if missing("coincident_increase_decrease") {
        let remaining = summary
            .max_time_ns
            .saturating_sub(summary.first_feedback_ns.unwrap_or(0));
        if dec_ns.saturating_mul(2) >= remaining && remaining >= 4_000 {
            if let Some(c) = cal_dcqcn_decrease_interval(
                config,
                (remaining / 4).clamp(1_000, 4_000),
                format!("fit 2+ decrease grid steps inside {remaining} ns horizon"),
            ) {
                return Some(c);
            }
        }
        if inc_ns != dec_ns {
            let gap = summary
                .min_inc_dec_gap_ns
                .unwrap_or(inc_ns.abs_diff(dec_ns));
            if let Some(c) = cal_dcqcn_rp_timer(
                config,
                dec_ns,
                format!("align rp_timer_ns with decrease grid to close {gap} ns timer gap"),
            ) {
                return Some(c);
            }
        }
        if summary.feedback_rows < 2 || iter.is_multiple_of(2) {
            if let Some(c) = cal_dcqcn_cnp_interval(
                config,
                (dec_ns / 2).clamp(500, 2_000),
                "reopen decreasePending on aligned grid via feedback after first cut",
            )
            .or_else(|| {
                calibrate_dcqcn_trigger_feedback(
                    config,
                    "increase feedback frequency for coincident_increase_decrease",
                )
            }) {
                return Some(c);
            }
        }
        return cal_extend_flow(
            config,
            60_000,
            "extend flow past aligned timer grid instant",
        );
    }

    if missing("rate_clamped_min") {
        let init_bps = summary.initial_rate_bps.unwrap_or(10_000_000_000);
        let min_obs = summary.min_after_rate_bps.unwrap_or(init_bps);
        if min_obs < init_bps {
            let mid_bps = min_obs.saturating_add(init_bps.saturating_sub(min_obs) / 2);
            if let Some(c) = cal_step(
                set_days_dcqcn_min_rate_ratio(config, Some((mid_bps as f64) / 1e9), 0.9),
                "min_rate_gbps",
                format!("raise min_rate_gbps above observed post-cut rate ({min_obs} bps)"),
            ) {
                return Some(c);
            }
        }
        if summary.g_q63.unwrap_or(0) < DCQCN_ALPHA_ONE_Q63 / 2 {
            if let Some(c) = cal_step(
                set_days_dcqcn_g(config, 0.5),
                "g",
                "raise EWMA gain g for deeper cuts toward min_rate_gbps",
            ) {
                return Some(c);
            }
        }
        return cal_step(
            set_days_dcqcn_min_rate_ratio(config, None, 0.95),
            "min_rate_gbps",
            "tighten min_rate_gbps toward initial rate",
        );
    }

    if missing("increase_odd_average_floor") {
        if !summary.clamp_target_rate.unwrap_or(false) && !summary.ever_had_odd_target_rate {
            if let Some(c) = cal_step(
                set_days_dcqcn_clamp_target_rate(config, true),
                "clamp_target_rate",
                "enable clamp_target_rate so odd post-cut rate copies into target",
            ) {
                return Some(c);
            }
        }
        let target_rp = (dec_ns / 2).clamp(500, 4_000);
        if inc_ns > target_rp {
            if let Some(c) = cal_dcqcn_rp_timer(
                config,
                target_rp,
                "shorten rp_timer_ns to average odd rates",
            ) {
                return Some(c);
            }
        }
        return cal_dcqcn_cnp_interval(
            config,
            1_000,
            "increase cuts to produce odd current/target pair",
        )
        .or_else(|| cal_extend_flow(config, 80_000, "extend flow for odd-rate increase average"));
    }

    if missing("additive_increase") {
        if fast_steps > 0 {
            if let Some(c) = cal_dcqcn_fast_recovery(
                config,
                0,
                "set fast_recovery_times=0 for additive_increase",
            ) {
                return Some(c);
            }
        }
        let target_rp = (dec_ns / 2).clamp(500, 4_000);
        if inc_ns > target_rp {
            if let Some(c) = cal_dcqcn_rp_timer(
                config,
                target_rp,
                "shorten rp_timer_ns for additive_increase",
            ) {
                return Some(c);
            }
        }
        return cal_extend_flow(config, 60_000, "extend flow for additive_increase");
    }

    if missing("fast_recovery") {
        if fast_steps == 0 {
            if let Some(c) = cal_dcqcn_fast_recovery(config, 2, "enable fast_recovery_times >= 1") {
                return Some(c);
            }
        }
        let target_rp = (dec_ns / 2).clamp(500, 4_000);
        if inc_ns > target_rp {
            if let Some(c) =
                cal_dcqcn_rp_timer(config, target_rp, "shorten rp_timer_ns for fast_recovery")
            {
                return Some(c);
            }
        }
        return cal_extend_flow(config, 60_000, "extend flow for fast_recovery");
    }

    if missing("decrease_updates_target") {
        return cal_step(
            set_days_dcqcn_clamp_target_rate(config, true),
            "clamp_target_rate",
            "enable clamp_target_rate so decrease updates target",
        );
    }

    if missing("decrease_keeps_target") {
        return cal_step(
            set_days_dcqcn_clamp_target_rate(config, false),
            "clamp_target_rate",
            "disable clamp_target_rate so consecutive decrease keeps target",
        );
    }

    if missing("alpha_decay") || missing("alpha_increase") {
        return cal_dcqcn_alpha_interval(
            config,
            (dec_ns / 4).clamp(500, 1_000),
            "shorten alpha interval to exercise alpha updates",
        );
    }

    None
}

fn calibrate_aqm(
    config: &mut toml::Value,
    summary: Option<&AqmTraceSummary>,
    observed: &HashSet<String>,
    goal: &[String],
    iter: usize,
) -> Option<CalibrationChange> {
    let summary = summary?;
    let missing = |name: &str| {
        goal.iter().any(|g| g.eq_ignore_ascii_case(name))
            && !observed.contains(&name.to_ascii_lowercase())
    };
    let (cap, kmin, kmax, pmax) = read_days_ecn_ramp(config)?;
    let pkt = summary
        .max_packet_size_bytes
        .max(days_max_frame_bytes(config))
        .max(64);

    if missing("at_capacity_admit") {
        let candidates: Vec<u64> = summary.observed_depths.iter().copied().rev().collect();
        if let Some(&target_cap) = candidates.get(iter).or_else(|| candidates.first()) {
            let dist = summary
                .min_distance_to_capacity_bytes
                .unwrap_or(cap.abs_diff(target_cap));
            let new_kmax = kmax.min(target_cap).max(1);
            if let Some(c) = cal_ecn(
                config,
                target_cap,
                kmin.min(new_kmax).max(1),
                new_kmax,
                pmax,
                format!(
                    "snap ecn_capacity_bytes to observed admitted depth {target_cap} B (distance was {dist} B)"
                ),
            ) {
                return Some(c);
            }
        }
        return cal_step(
            scale_days_switch_port_rate(config, 0.5),
            "switch.port_rate",
            "increase queue occupancy to reach capacity boundary",
        );
    }

    if missing("inside_ramp_mark") {
        if let Some(max_d) = summary.max_data_depth_bytes.filter(|&d| d >= 2) {
            let new_kmin = if iter == 0 { (max_d / 2).max(1) } else { 1 };
            let new_kmax = max_d.saturating_add(1);
            if let Some(c) = cal_ecn(
                config,
                cap.max(new_kmax),
                new_kmin,
                new_kmax,
                1.0,
                format!(
                    "straddle observed max data depth {max_d} B with ramp [{new_kmin}, {new_kmax}) and pmax=1"
                ),
            ) {
                return Some(c);
            }
        }
        return cal_step(
            scale_days_switch_port_rate(config, 0.5),
            "switch.port_rate",
            "build queue depth inside ECN ramp",
        )
        .or_else(|| cal_extend_flow(config, 40_000, "add data arrivals inside ECN ramp"));
    }

    if missing("at_kmin_ramp_boundary") {
        let candidates: Vec<u64> = summary.observed_data_depths.iter().copied().collect();
        if let Some(&target_kmin) = candidates.get(iter).or_else(|| candidates.first()) {
            let new_kmax = target_kmin.saturating_add(pkt).max(target_kmin + 1);
            let dist = summary
                .min_data_distance_to_kmin_bytes
                .unwrap_or(kmin.abs_diff(target_kmin));
            return cal_ecn(
                config,
                cap.max(new_kmax),
                target_kmin,
                new_kmax,
                0.5,
                format!(
                    "snap kmin_bytes to observed data depth {target_kmin} B with kmin < kmax (distance was {dist} B)"
                ),
            );
        }
    }

    if missing("inside_ramp_pass") {
        let min_d = summary.min_data_depth_bytes.unwrap_or(pkt).max(1);
        let max_d = summary.max_data_depth_bytes.unwrap_or(min_d).max(min_d);
        let new_kmax = max_d.saturating_add(pkt).max(min_d + 1);
        return cal_ecn(
            config,
            cap.max(new_kmax),
            min_d,
            new_kmax,
            0.1,
            format!("cover observed data depths [{min_d}, {max_d}] with low-pmax ramp"),
        );
    }

    if missing("byte_cap_drop") {
        let max_d = summary.max_depth_bytes.unwrap_or(pkt);
        let short = summary.bytes_short_of_cap_drop.unwrap_or(0);
        let mut new_cap = if max_d > pkt {
            max_d.saturating_sub(pkt / 2).max(pkt)
        } else {
            max_d.saturating_sub(1).max(1)
        };
        if new_cap >= cap {
            new_cap = (cap / 2).max(1);
        }
        return cal_ecn(
            config,
            new_cap,
            kmin.min(new_cap).max(1),
            kmax.min(new_cap).max(1),
            pmax,
            format!(
                "shrink ecn_capacity_bytes below observed peak {max_d} B ({short} B short of drop)"
            ),
        )
        .or_else(|| {
            cal_step(
                scale_days_switch_port_rate(config, 0.5),
                "switch.port_rate",
                "lower port rate to trigger byte_cap_drop",
            )
        });
    }

    if missing("at_kmax_boundary") {
        let candidates: Vec<u64> = summary.observed_data_depths.iter().copied().rev().collect();
        if let Some(&target_kmax) = candidates.get(iter).or_else(|| candidates.first()) {
            return cal_ecn(
                config,
                cap.max(target_kmax),
                kmin.min(target_kmax).max(1),
                target_kmax,
                pmax,
                format!("snap kmax_bytes to observed data depth {target_kmax} B"),
            );
        }
    }

    if missing("at_or_above_kmax") {
        let target = summary.min_data_depth_bytes.unwrap_or(pkt).max(1);
        return cal_ecn(
            config,
            cap.max(target),
            target,
            target,
            1.0,
            format!("lower kmax_bytes to {target} B for deterministic ECN mark"),
        );
    }

    if missing("below_kmin") {
        let min_d = summary.min_data_depth_bytes.unwrap_or(pkt);
        let new_kmin = min_d.saturating_add(pkt);
        let new_kmax = kmax.max(new_kmin);
        return cal_ecn(
            config,
            cap.max(new_kmax),
            new_kmin,
            new_kmax,
            pmax,
            format!("raise kmin_bytes above minimum data depth {min_d} B"),
        );
    }

    if missing("non_data_at_or_above_kmin") {
        let target = summary.max_non_data_depth_bytes.unwrap_or(64).max(1);
        return cal_ecn(
            config,
            cap.max(target),
            target,
            kmax.max(target),
            pmax,
            format!("lower kmin_bytes to observed non-data depth {target} B"),
        );
    }

    None
}

fn collect_indices(config: &toml::Value, array_key: &str, field: &str) -> Vec<usize> {
    let mut indices = Vec::new();
    if let Some(arr) = config.get(array_key).and_then(|v| v.as_array()) {
        for (idx, entry) in arr.iter().enumerate() {
            if entry.get(field).is_some() {
                indices.push(idx);
            }
        }
    }
    indices
}

fn set_top_level(config: &mut toml::Value, key: &str, value: toml::Value) {
    if let Some(table) = config.as_table_mut() {
        table.insert(key.to_string(), value);
    }
}

fn get_top_level_float(config: &toml::Value, key: &str) -> Option<f64> {
    config.get(key).and_then(value_to_f64)
}

fn get_nested_u32(config: &toml::Value, array_key: &str, index: usize, field: &str) -> Option<u32> {
    config
        .get(array_key)?
        .as_array()?
        .get(index)?
        .get(field)
        .and_then(value_to_i64)
        .and_then(|v| u32::try_from(v).ok())
}

fn set_nested(
    config: &mut toml::Value,
    array_key: &str,
    index: usize,
    field: &str,
    value: toml::Value,
) {
    if let Some(arr) = config
        .as_table_mut()
        .and_then(|t| t.get_mut(array_key))
        .and_then(|v| v.as_array_mut())
    {
        if let Some(entry) = arr.get_mut(index).and_then(|v| v.as_table_mut()) {
            entry.insert(field.to_string(), value);
        }
    }
}

fn value_to_f64(value: &toml::Value) -> Option<f64> {
    match value {
        toml::Value::Float(v) => Some(*v),
        toml::Value::Integer(v) => Some(*v as f64),
        _ => None,
    }
}

fn value_to_i64(value: &toml::Value) -> Option<i64> {
    match value {
        toml::Value::Integer(v) => Some(*v),
        toml::Value::Float(v) => Some(*v as i64),
        _ => None,
    }
}

fn read_toml(path: &Path) -> Result<toml::Value, String> {
    let content = fs::read_to_string(path).map_err(|e| format!("Failed to read TOML: {e}"))?;
    toml::from_str(&content).map_err(|e| format!("Failed to parse TOML: {e}"))
}

fn write_toml(path: &Path, value: &toml::Value) -> Result<(), String> {
    let content = format_toml_document(value)?;
    fs::write(path, content).map_err(|e| format!("Failed to write TOML: {e}"))
}

fn collect_toml_files(root: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if root.is_file() {
        if root.extension().and_then(|s| s.to_str()) == Some("toml") {
            out.push(root.to_path_buf());
        }
        return Ok(());
    }

    let entries = fs::read_dir(root)
        .map_err(|e| format!("Failed to read directory {}: {e}", root.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("Failed to read directory entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_toml_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("toml") {
            out.push(path);
        }
    }
    Ok(())
}

fn parse_list(value: Option<String>) -> Vec<String> {
    let Some(value) = value else {
        return Vec::new();
    };
    value
        .split(',')
        .flat_map(|part| part.split_whitespace())
        .map(|part| part.trim())
        .filter(|part| !part.is_empty())
        .map(|part| part.to_string())
        .collect()
}

fn load_seed_entries(
    corpus: &CorpusPaths,
    engine: TestGenEngine,
) -> Result<Vec<SeedIndexEntry>, String> {
    let index_path = corpus.metadata_dir.join("seeds_index.json");
    if index_path.exists() {
        let content = fs::read_to_string(&index_path)
            .map_err(|e| format!("Failed to read {}: {e}", index_path.display()))?;
        let index: SeedIndexV1 = serde_json::from_str(&content)
            .map_err(|e| format!("Failed to parse {}: {e}", index_path.display()))?;
        if index.version != 1 {
            return Err(format!(
                "Unsupported seed index version {} in {}",
                index.version,
                index_path.display()
            ));
        }
        return Ok(index.seeds);
    }

    let mut seeds = Vec::new();
    collect_toml_files(&corpus.seeds_dir, &mut seeds)?;
    seeds.sort();
    if seeds.is_empty() {
        return Ok(Vec::new());
    }

    let mut entries = Vec::new();
    for seed_path in seeds {
        let seed_value = read_toml(&seed_path)?;
        let required_features = detect_required_features_from_value(&seed_value, engine);
        let protocol_tags = detect_protocol_tags_from_value(&seed_value);
        let seed_id = seed_path
            .file_stem()
            .and_then(|s| s.to_str())
            .map(|s| s.to_string())
            .unwrap_or_else(|| sanitize_id(&seed_path));
        entries.push(SeedIndexEntry {
            seed_id,
            source_path: seed_path.display().to_string(),
            seed_path: seed_path.display().to_string(),
            required_features,
            protocol_tags,
        });
    }
    Ok(entries)
}

fn seed_matches_filters(entry: &SeedIndexEntry, filters: &[String]) -> bool {
    if filters.is_empty() {
        return true;
    }

    let mut fields = Vec::new();
    fields.push(entry.seed_id.to_ascii_lowercase());
    fields.push(entry.source_path.to_ascii_lowercase());
    fields.push(entry.seed_path.to_ascii_lowercase());
    fields.extend(
        entry
            .required_features
            .iter()
            .map(|v| v.to_ascii_lowercase()),
    );
    fields.extend(entry.protocol_tags.iter().map(|v| v.to_ascii_lowercase()));

    for filter in filters {
        let needle = filter.to_ascii_lowercase();
        let mut matched = false;
        for field in &fields {
            if field.contains(&needle) {
                matched = true;
                break;
            }
        }
        if !matched {
            return false;
        }
    }
    true
}

fn seed_matches_protocol(
    entry: &SeedIndexEntry,
    protocol: TargetProtocol,
    engine: TestGenEngine,
) -> bool {
    let matches_tag = protocol
        .seed_tags(engine)
        .iter()
        .any(|tag| entry.protocol_tags.iter().any(|t| t == tag));
    let matches_feature = match (engine, protocol) {
        (TestGenEngine::Legacy, TargetProtocol::Dcqcn) => {
            entry.required_features.iter().any(|f| f == "dcqcn")
        }
        (TestGenEngine::Legacy, TargetProtocol::Pfc) => {
            entry.required_features.iter().any(|f| f == "l2_pfc")
        }
        _ => false,
    };

    matches_tag || matches_feature
}

fn sanitize_id(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let mut out = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out.trim_matches('_').to_string()
}

fn detect_required_features_from_value(value: &toml::Value, engine: TestGenEngine) -> Vec<String> {
    if engine == TestGenEngine::Days {
        return Vec::new();
    }
    let mut features = Vec::new();

    if has_flow_type(value, "dcqcn") {
        features.push("dcqcn".to_string());
    }
    if value
        .get("link")
        .and_then(|v| v.get("mode"))
        .and_then(|v| v.as_str())
        .is_some_and(|m| m.eq_ignore_ascii_case("pfc"))
    {
        features.push("l2_pfc".to_string());
    }

    features.sort();
    features.dedup();
    features
}

fn has_active_pfc(value: &toml::Value) -> bool {
    let Some(link) = value.get("link").and_then(toml::Value::as_table) else {
        return false;
    };
    if !link
        .get("mode")
        .and_then(toml::Value::as_str)
        .is_some_and(|m| m.eq_ignore_ascii_case("pfc"))
    {
        return false;
    }
    let Some(pfc) = link.get("pfc").and_then(toml::Value::as_table) else {
        return false;
    };
    let quanta = pfc.get("pause_quanta").and_then(toml::Value::as_array);
    if let Some(xoff) = pfc.get("xoff").and_then(toml::Value::as_array) {
        return xoff.iter().enumerate().any(|(idx, v)| {
            let xoff_pos = value_to_i64(v).is_some_and(|n| n > 0);
            let quanta_ok = quanta
                .and_then(|q| q.get(idx))
                .and_then(value_to_i64)
                .is_none_or(|n| n > 0);
            xoff_pos && quanta_ok
        });
    }
    if let Some(tiers) = pfc.get("by_tier").and_then(toml::Value::as_array) {
        return tiers.iter().any(|tier| {
            tier.get("xoff")
                .and_then(toml::Value::as_array)
                .is_some_and(|xoff| {
                    xoff.iter().enumerate().any(|(idx, v)| {
                        let xoff_pos = value_to_i64(v).is_some_and(|n| n > 0);
                        let quanta_ok = quanta
                            .and_then(|q| q.get(idx))
                            .and_then(value_to_i64)
                            .is_none_or(|n| n > 0);
                        xoff_pos && quanta_ok
                    })
                })
        });
    }
    false
}

fn has_roce_dcqcn_flows(value: &toml::Value) -> bool {
    for key in ["flow", "flow_set", "collective", "collective_set"] {
        if let Some(arr) = value.get(key).and_then(toml::Value::as_array) {
            if arr.iter().any(|entry| {
                let is_roce = entry
                    .get("flow_type")
                    .and_then(toml::Value::as_str)
                    .is_some_and(|t| t.eq_ignore_ascii_case("roce"));
                let has_dcqcn = entry
                    .get("traffic")
                    .and_then(|t| t.get("dcqcn"))
                    .and_then(toml::Value::as_table)
                    .is_some();
                let nocc = entry
                    .get("traffic")
                    .and_then(|t| t.get("roce"))
                    .and_then(|r| r.get("congestion_control"))
                    .and_then(toml::Value::as_str)
                    .is_some_and(|cc| cc.eq_ignore_ascii_case("none"));
                is_roce && has_dcqcn && !nocc
            }) {
                return true;
            }
        }
    }
    false
}

fn has_tcp_algorithm(value: &toml::Value, needle: &str) -> bool {
    for key in ["flow", "flow_set", "collective", "collective_set"] {
        if let Some(arr) = value.get(key).and_then(toml::Value::as_array) {
            if arr.iter().any(|entry| {
                entry
                    .get("flow_type")
                    .and_then(toml::Value::as_str)
                    .is_some_and(|t| t.eq_ignore_ascii_case("tcp"))
                    && entry
                        .get("traffic")
                        .and_then(|t| t.get("tcp"))
                        .and_then(|tcp| tcp.get("cc_algorithm"))
                        .and_then(toml::Value::as_str)
                        .is_some_and(|cc| cc.to_ascii_lowercase().contains(needle))
            }) {
                return true;
            }
        }
    }
    false
}

fn detect_protocol_tags_from_value(value: &toml::Value) -> Vec<String> {
    let mut tags = Vec::new();

    if has_flow_type(value, "dcqcn") {
        tags.push("has_dcqcn_flows".to_string());
    }
    if has_flow_type(value, "roce") {
        tags.push("has_roce_flows".to_string());
    }
    if has_roce_dcqcn_flows(value) {
        tags.push("has_roce_dcqcn_flows".to_string());
    }
    if has_flow_type(value, "tcp") {
        tags.push("has_tcp_flows".to_string());
    }
    if has_tcp_algorithm(value, "reno") {
        tags.push("has_tcp_reno_flows".to_string());
    }
    if has_tcp_algorithm(value, "cubic") {
        tags.push("has_tcp_cubic_flows".to_string());
    }
    if value
        .get("link")
        .and_then(|v| v.get("mode"))
        .and_then(|v| v.as_str())
        .is_some_and(|m| m.eq_ignore_ascii_case("pfc"))
    {
        tags.push("link_mode_pfc".to_string());
    }
    if has_active_pfc(value) {
        tags.push("link_mode_pfc_active".to_string());
    }
    if let Some(switch) = value.get("switch").and_then(toml::Value::as_table) {
        if switch.get("ecn").is_some_and(toml::Value::is_table)
            || switch.get("ecn_by_rate").is_some_and(toml::Value::is_array)
        {
            tags.push("has_ecn_ramp".to_string());
        }
        if let Some(discipline) = switch.get("discipline").and_then(toml::Value::as_str) {
            match discipline.to_ascii_lowercase().as_str() {
                "wfq" => tags.push("switch_discipline_wfq".to_string()),
                "drr" => tags.push("switch_discipline_drr".to_string()),
                "wrr" => tags.push("switch_discipline_wrr".to_string()),
                "sp" => tags.push("switch_discipline_sp".to_string()),
                "fifo" => tags.push("switch_discipline_fifo".to_string()),
                _ => {}
            }
        }
        if let Some(drop) = switch.get("drop").and_then(toml::Value::as_str) {
            let drop = drop.to_ascii_lowercase();
            if drop.contains("red") {
                tags.push("switch_drop_red".to_string());
            }
            if drop == "ecn_threshold" {
                tags.push("switch_drop_ecn_threshold".to_string());
            }
            if drop == "taildrop" || drop == "tail_drop" {
                tags.push("switch_drop_taildrop".to_string());
            }
        }
    }

    tags.sort();
    tags.dedup();
    tags
}

fn has_flow_type(value: &toml::Value, flow_type: &str) -> bool {
    let check = |arr: &Vec<toml::Value>| {
        arr.iter().any(|flow| {
            flow.get("flow_type")
                .and_then(|v| v.as_str())
                .is_some_and(|t| t.eq_ignore_ascii_case(flow_type))
        })
    };

    if let Some(arr) = value.get("flow").and_then(|v| v.as_array()) {
        if check(arr) {
            return true;
        }
    }
    if let Some(arr) = value.get("flow_set").and_then(|v| v.as_array()) {
        if check(arr) {
            return true;
        }
    }
    false
}

fn resolve_leanguard_run(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(path) = explicit {
        return Ok(path.to_path_buf());
    }

    let exe =
        std::env::current_exe().map_err(|e| format!("Failed to get current executable: {e}"))?;
    let sibling = exe.with_file_name(if cfg!(windows) {
        "leanguard-run.exe"
    } else {
        "leanguard-run"
    });
    if sibling.exists() {
        return Ok(sibling);
    }

    Ok(PathBuf::from(if cfg!(windows) {
        "leanguard-run.exe"
    } else {
        "leanguard-run"
    }))
}

fn invoke_leanguard(
    leanguard_run: &Path,
    opts: &TestGenOptions,
    config_path: &Path,
    use_trace_signature: bool,
) -> Result<(i32, Value), String> {
    let mut cmd = Command::new(leanguard_run);
    cmd.arg("--engine")
        .arg(opts.engine.as_str())
        .arg("--config")
        .arg(config_path)
        .arg("--checker-dir")
        .arg(&opts.checker_dir);
    if !use_trace_signature {
        cmd.arg("--coverage");
    }
    if let Some(path) = &opts.legacy_runner {
        cmd.arg("--legacy-runner").arg(path);
    }
    if opts.allow_nondeterministic {
        cmd.arg("--allow-nondeterministic");
    }
    let output = cmd
        .output()
        .map_err(|e| format!("Failed to run leanguard-run: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let Some(code @ 0..=2) = output.status.code() else {
        return Err(format!(
            "leanguard-run failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    };
    let summary: Value = serde_json::from_str(extract_json(&stdout)?)
        .map_err(|e| format!("Invalid run summary: {e}"))?;
    // A saved check-only rejection can identify the target, but a live
    // attempt must always produce its own simulation.
    if summary["mode"] == "check-only" || summary["days"] == "skipped" {
        return Err("leanguard-run skipped trace generation".into());
    }
    if summary["accept"].as_bool() != Some(output.status.success()) {
        return Err("leanguard-run verdict disagrees with its exit status".into());
    }
    if code == 2
        && (summary["days"] != "ok"
            || !summary["checker_results"]
                .as_array()
                .is_some_and(Vec::is_empty))
    {
        return Err(summary["days_error"]
            .as_str()
            .unwrap_or("leanguard-run refused input")
            .into());
    }
    Ok((code, summary))
}

fn run_leanguard(
    leanguard_run: &Path,
    opts: &TestGenOptions,
    config_path: &Path,
    campaign: Option<&CampaignMetadataV1>,
) -> Result<(Value, ParsedRunSummary), String> {
    let use_trace_signature = campaign.is_some_and(|c| c.use_trace_signature);
    let (code, summary) = invoke_leanguard(leanguard_run, opts, config_path, use_trace_signature)?;
    if code == 2 {
        return Err(summary["days_error"]
            .as_str()
            .unwrap_or("Trace discovery failed")
            .into());
    }
    let parsed = parse_run_summary(&summary, opts.engine, use_trace_signature)?;
    if let Some(campaign) = campaign.filter(|_| parsed.accept) {
        let expected = campaign.protocol.expected_checkers(opts.engine)?;
        let matched = summary["checker_results"]
            .as_array()
            .is_some_and(|results| {
                results.iter().any(|result| {
                    result["checker"]
                        .as_str()
                        .is_some_and(|c| expected.contains(&c))
                })
            });
        if !matched {
            return Err(format!(
                "Missing campaign checker: {}",
                expected.join(" or ")
            ));
        }
    }
    Ok((summary, parsed))
}

fn failed_summary(error: &str) -> Value {
    serde_json::json!({"version":1, "accept":false, "days":"error", "days_error":error, "checker_results":[]})
}

// Keep failures in the corpus, but never count a runner error as an acceptance.
fn generated_case(
    run: Result<(Value, ParsedRunSummary), String>,
    errors: &mut usize,
) -> (bool, Value, Option<ParsedRunSummary>) {
    match run {
        Ok((summary, parsed)) => (parsed.accept, summary, Some(parsed)),
        Err(error) => {
            *errors += 1;
            (false, failed_summary(&error), None)
        }
    }
}

// Fuzz and campaign move the entire logs directory out of the work area.
fn relocate_summary(summary: &mut Value, config: &Path, old_logs: &Path, logs: &Path) {
    summary["config_path"] = Value::String(config.display().to_string());
    summary["log_path"] = Value::String(logs.display().to_string());
    let relocate = |value: &mut Value| {
        if let Some(suffix) = value
            .as_str()
            .and_then(|s| Path::new(s).strip_prefix(old_logs).ok())
        {
            *value = Value::String(logs.join(suffix).display().to_string());
        }
    };
    if let Some(results) = summary
        .get_mut("checker_results")
        .and_then(Value::as_array_mut)
    {
        for result in results {
            if let Some(path) = result.get_mut("coverage_path") {
                relocate(path);
            }
            if let Some(argv) = result.get_mut("argv").and_then(Value::as_array_mut) {
                argv.iter_mut().skip(1).for_each(relocate);
            }
        }
    }
}

fn extract_json(stdout: &str) -> Result<&str, String> {
    let start = stdout
        .find('{')
        .ok_or_else(|| "Missing JSON start".to_string())?;
    let end = stdout
        .rfind('}')
        .ok_or_else(|| "Missing JSON end".to_string())?;
    if end <= start {
        return Err("Invalid JSON boundaries".to_string());
    }
    Ok(&stdout[start..=end])
}

fn write_json<T: Serialize>(path: &Path, value: &T) -> Result<(), String> {
    let content = serde_json::to_string_pretty(value)
        .map_err(|e| format!("Failed to serialize JSON: {e}"))?;
    fs::write(path, content).map_err(|e| format!("Failed to write JSON: {e}"))
}

fn load_global_coverage_set(path: &Path) -> Result<HashSet<String>, String> {
    if !path.exists() {
        return Ok(HashSet::new());
    }
    let content =
        fs::read_to_string(path).map_err(|e| format!("Failed to read {}: {e}", path.display()))?;
    let parsed: GlobalCoverageV1 = serde_json::from_str(&content)
        .map_err(|e| format!("Failed to parse {}: {e}", path.display()))?;
    if parsed.version != 1 {
        return Err(format!(
            "Unsupported global coverage version {} in {}",
            parsed.version,
            path.display()
        ));
    }
    Ok(parsed.observed.into_iter().collect())
}

fn save_global_coverage_set(path: &Path, observed: &HashSet<String>) -> Result<(), String> {
    let mut observed = observed.iter().cloned().collect::<Vec<_>>();
    observed.sort();
    let value = GlobalCoverageV1 {
        version: 1,
        observed,
    };
    write_json(path, &value)
}

fn unix_seconds() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

fn unix_nanos() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos()
}

fn default_rng_seed() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos() as u64
}

fn shrink_duration(config: &toml::Value) -> Option<(toml::Value, Mutation)> {
    let duration = config.get("duration").and_then(value_to_f64)?;
    if duration <= 0.001 {
        return None;
    }
    let mut candidate = config.clone();
    let new_value = (duration * 0.5).max(0.001);
    if let Some(table) = candidate.as_table_mut() {
        table.insert("duration".to_string(), toml::Value::Float(new_value));
    }
    Some((
        candidate,
        Mutation::TweakDuration {
            from: duration,
            to: new_value,
        },
    ))
}

fn shrink_flow_count(config: &toml::Value) -> Option<(toml::Value, Mutation)> {
    let indices = collect_indices(config, "flow_set", "flow_count");
    let idx = indices.first().copied()?;
    let flow_count = get_nested_u32(config, "flow_set", idx, "flow_count")?;
    if flow_count <= 1 {
        return None;
    }
    let new_value = (flow_count / 2).max(1);
    let mut candidate = config.clone();
    set_nested(
        &mut candidate,
        "flow_set",
        idx,
        "flow_count",
        toml::Value::Integer(new_value as i64),
    );
    Some((
        candidate,
        Mutation::TweakFlowCount {
            from: flow_count,
            to: new_value,
        },
    ))
}

fn shrink_traffic_size_or_duration(config: &toml::Value) -> Option<(toml::Value, Mutation)> {
    let mut candidate = config.clone();
    let paths = collect_traffic_paths(config);
    let path = paths.first()?.clone();
    let traffic = get_traffic_table_mut(&mut candidate, &path)?;
    if let Some(size) = traffic.get("size").and_then(value_to_i64) {
        let new_size = (size / 2).max(1);
        traffic.insert("size".to_string(), toml::Value::Integer(new_size));
        return Some((
            candidate,
            Mutation::TweakDistribution {
                field: "size".to_string(),
                dist_type: "size".to_string(),
                from: size.to_string(),
                to: new_size.to_string(),
            },
        ));
    }
    if let Some(duration) = traffic.get("duration").and_then(value_to_f64) {
        let new_value = (duration * 0.5).max(0.001);
        traffic.insert("duration".to_string(), toml::Value::Float(new_value));
        return Some((
            candidate,
            Mutation::TweakDistribution {
                field: "duration".to_string(),
                dist_type: "duration".to_string(),
                from: duration.to_string(),
                to: new_value.to_string(),
            },
        ));
    }
    None
}

fn shrink_uniform_ranges(config: &toml::Value) -> Option<(toml::Value, Mutation)> {
    let mut candidate = config.clone();
    let paths = collect_traffic_paths(config);
    let path = paths.first()?.clone();
    let traffic = get_traffic_table_mut(&mut candidate, &path)?;
    for field in ["arr_dist", "pkt_size_dist"] {
        if let Some(dist) = traffic.get_mut(field).and_then(|v| v.as_table_mut()) {
            let dist_type = dist.get("type").and_then(|v| v.as_str())?;
            if dist_type == "Uniform" {
                let low = dist.get("low").and_then(value_to_f64)?;
                let high = dist.get("high").and_then(value_to_f64)?;
                if (high - low).abs() < f64::EPSILON {
                    continue;
                }
                let mid = (low + high) / 2.0;
                dist.insert("low".to_string(), toml::Value::Float(mid));
                dist.insert("high".to_string(), toml::Value::Float(mid));
                return Some((
                    candidate,
                    Mutation::TweakDistribution {
                        field: field.to_string(),
                        dist_type: "Uniform".to_string(),
                        from: format!("low={low},high={high}"),
                        to: format!("low={mid},high={mid}"),
                    },
                ));
            }
        }
    }
    None
}
