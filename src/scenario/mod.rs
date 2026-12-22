//! Backend-neutral lowering from supported Days configuration into one semantic image.

pub mod collective_shapes;
mod compile;
#[cfg(feature = "serving")]
pub(crate) use compile::serving as fragment;
mod display;
pub mod ecmp_manifest;
mod ids;
pub mod workload;

use serde::Deserialize;

pub use compile::{
    CompileError, FatTreeEcmpTermination, FatTreeEcmpTrafficKey, FatTreeEcmpTransport,
    LEGACY_ENGINE_ROOT_KEYS, LoweringWitnesses, compile_config, compile_config_validated,
    compile_config_with_display, compile_config_with_ecmp_manifest, compile_config_with_manifest,
    compile_config_with_route_workers, compile_config_with_source, compile_config_with_witnesses,
    compile_config_with_workload, fat_tree_ecmp_explicit_flow_hash,
    fat_tree_ecmp_flow_set_member_hash, scenario_root_keys,
};
pub(crate) use compile::{decimal_probability, workload_transport_mtu};
pub use display::{CompiledScenario, Coordinates, NodeDisplay};
pub use ecmp_manifest::{
    EcmpDcqcnInputs, EcmpFlowInputs, EcmpFlowKeyInputs, EcmpHostAttachment, EcmpInputManifest,
    EcmpManifestPolicy, EcmpPhysicalEndpoint, EcmpPhysicalLink, EcmpSwiftInputs,
    EcmpTerminationInputs, EcmpTopologyParams, EcmpTrafficInputs, EcmpTrafficKindInputs,
};
pub use ids::PhysicalNodeKey;

/// Distribution configuration shared by legacy traffic models and exact lowering.
#[derive(Deserialize, Debug, Clone, PartialEq)]
#[serde(tag = "type", deny_unknown_fields)]
pub enum DistributionInfo {
    DiscreteUniform { low: i64, high: i64 },
    Exp { lambda: f64 },
    Uniform { low: f64, high: f64 },
}
