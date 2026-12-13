//! Freeze the ordinary generic run entry with its executor. Otherwise the final
//! application monomorphizes it again alongside the observed graph.
use days_executor::{MetalConfig, MetalError, MetalRun, SimulationImage};

pub fn run_metal(
    image: &SimulationImage,
    cut: Option<u64>,
    config: MetalConfig,
) -> Result<MetalRun, MetalError> {
    days_executor::run_metal(image, cut, config)
}
