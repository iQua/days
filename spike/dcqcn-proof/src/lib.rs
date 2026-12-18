//! Standalone extraction target. Only the transition record needs the event types.

pub mod dcqcn;
mod event;

pub use event::{EventKey, FlowId, NodeId};
