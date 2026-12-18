/// Stable identifier for one logical process.
///
/// Hosts own one logical process. Each switch egress port owns a distinct logical process derived
/// from the semantic `(physical switch, directed egress link)` key. The value must not depend on
/// allocation order, global counters, pointer values, or map iteration order.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeId(pub u64);

/// Stable identifier for one semantic traffic flow.
///
/// Scenario lowering assigns this after sorting canonical flow keys.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FlowId(pub u64);

/// Total canonical ordering key for persistent events.
///
/// Ordering is lexicographic in declaration order. Producers make keys unique by allocating
/// `origin_seq` per node in deterministic child-emission order.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EventKey {
    pub time_ns: u64,
    pub phase: u16,
    pub origin_node: NodeId,
    pub origin_seq: u64,
}
