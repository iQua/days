//! Days-native, serial Megatron training workloads. The scenario describes distinct
//! parameters and layer visits; all ranks consume the ordinary workload IR.
mod config;
mod lower;
mod records;
mod schedule;

use crate::scenario::workload::Workload;

pub(crate) fn prepare(text: &str) -> Result<Workload, String> {
    let cfg = config::parse(text)?;
    Ok(lower::lower::<false>(&cfg)?.workload)
}

#[cfg(feature = "test")]
pub use lower::Inspection;

/// Observe pre-fusion rows from the same lowering that produces the executable workload.
#[cfg(feature = "test")]
pub fn inspect(text: &str) -> Result<Inspection, String> {
    lower::lower::<true>(&config::parse(text)?)
}
