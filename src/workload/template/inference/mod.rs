//! Fixed-schedule MoE inference (`kind = "moe_inference"`): colocated prefill and decode
//! over one EP group (TP = 1) with exact whole-copy payloads and rank-local phase ordering.

mod config;
mod lower;

pub(super) use config::{Config, parse};
pub(super) use lower::lower;
