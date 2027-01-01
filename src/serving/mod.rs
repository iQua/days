//! The fixed-grid serving scheduler.

mod batch;
mod config;
mod driver;
mod fabric;
mod fragment;
pub mod graft;
mod metrics;
mod packet;
mod trace;

pub use config::*;
pub use driver::{Run, run};
pub use fabric::*;
pub use metrics::*;
pub use packet::PacketFabric;
pub use trace::*;

/// All observed output tokens, including a partial response at the exclusive stop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Outcome {
    pub request: Request,
    pub prefill: usize,
    pub decode: usize,
    /// Absolute return times. The final prefill step returns the first token
    /// immediately and each decode step returns one more. Serving does not
    /// model holding the first token until KV delivery.
    pub token_times_ns: Vec<u64>,
}
