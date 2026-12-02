//! Days-native workload templates (`moe_training` and `moe_inference`). Each scenario
//! describes model dimensions, layer visits and parallel groups; all ranks consume the
//! ordinary workload IR.
mod config;
mod inference;
mod lower;
mod records;
mod schedule;

use crate::scenario::workload::Workload;

pub(crate) fn prepare(text: &str) -> Result<Workload, String> {
    match config::parse(text)? {
        config::Parsed::Training(cfg) => Ok(lower::lower::<false>(&cfg)?.workload),
        config::Parsed::Inference(cfg) => Ok(inference::lower::<false>(&cfg)?.workload),
    }
}

#[cfg(feature = "test")]
pub use lower::Inspection;

/// Observe pre-fusion rows from the same lowering that produces the executable workload.
#[cfg(feature = "test")]
pub fn inspect(text: &str) -> Result<Inspection, String> {
    match config::parse(text)? {
        config::Parsed::Training(cfg) => lower::lower::<true>(&cfg),
        config::Parsed::Inference(cfg) => inference::lower::<true>(&cfg),
    }
}
