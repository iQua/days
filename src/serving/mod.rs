//! The fixed-grid serving scheduler.
//!
//! [`run_with_prefixes`] shares complete prompt pages on each instance as
//! soon as work is scheduled. Prefill always computes at least one token.
//! Output tokens stay private because the trace cannot name them.
//!
//! Decode looks up local pages when the final prefill step is committed.
//! The first output is known, so the whole prompt may hit. Unlike vLLM,
//! we stage hits alongside received KV without holding references while
//! waiting. Admission probes again and installs any missing pages.

mod batch;
mod config;
mod driver;
mod fabric;
mod fragment;
pub mod graft;
mod metrics;
mod packet;
mod pages;
mod trace;

pub use config::*;
pub use driver::{Run, run, run_with_prefixes};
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
