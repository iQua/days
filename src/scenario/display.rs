//! Physical-node display metadata belongs to the scenario, outside the simulation image.

use std::collections::{BTreeMap, BTreeSet};

use days_executor::ValidatedImage;
use serde::Deserialize;

use super::ids::{LpKey, StableIds};
use super::{CompileError, PhysicalNodeKey};
use crate::topos::build::TopologyProfile;
use crate::workload::aicb::AicbManifest;

/// One lowering, including the host-side metadata used by recorders.
pub struct CompiledScenario {
    pub image: ValidatedImage,
    pub manifest: Option<AicbManifest>,
    /// Empty without placement. Otherwise every physical node, keyed by role and original
    /// topology ID. Retain partial coordinates here even when the wire format omits them.
    pub nodes: BTreeMap<PhysicalNodeKey, NodeDisplay>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct NodeDisplay {
    pub name: String,
    pub coordinates: Option<Coordinates>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Coordinates {
    /// Latitude and longitude in degrees.
    Geo {
        lat: f64,
        lon: f64,
    },
    Xyz {
        x: f64,
        y: f64,
        z: f64,
    },
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceNode {
    id: u64,
    kind: Option<Kind>,
    name: Option<String>,
    lat: Option<f64>,
    lon: Option<f64>,
    x: Option<f64>,
    y: Option<f64>,
    z: Option<f64>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Host,
    Switch,
}

pub(super) fn resolve(
    rows: Vec<SourceNode>,
    profile: TopologyProfile,
    ids: &StableIds,
) -> Result<BTreeMap<PhysicalNodeKey, NodeDisplay>, CompileError> {
    use PhysicalNodeKey::{Host, Switch};

    let mut nodes = BTreeMap::<_, NodeDisplay>::new();
    if rows.is_empty() {
        return Ok(nodes);
    }
    // Only hardware represented by a real LP participates. A sparse custom graph may
    // have holes in its switch numbering. Parallel torus ports share one switch.
    for (lp, _) in ids.nodes() {
        let key = match lp {
            LpKey::Host(id) => Host(id),
            LpKey::SwitchPort { switch, .. } | LpKey::Switch(switch) => {
                Switch(switch & u64::from(u32::MAX))
            }
        };
        nodes.entry(key).or_default();
    }
    let mut geographic = None;
    for (i, row) in rows.into_iter().enumerate() {
        let invalid = |reason: &str| CompileError::Invalid(format!("nodes[{i}]: {reason}"));
        let id = row.id;
        let key = match (profile, row.kind) {
            (TopologyProfile::Custom, None) => Switch(id),
            (TopologyProfile::Custom, Some(_)) => {
                return Err(invalid("custom sites use just `id`, without `kind`"));
            }
            (_, Some(Kind::Host)) => Host(id),
            (_, Some(Kind::Switch)) => Switch(id),
            (_, None) => return Err(invalid("expected `kind` of host or switch")),
        };
        let attached = profile == TopologyProfile::Custom && nodes.contains_key(&Host(id));
        let node = nodes
            .get_mut(&key)
            .ok_or_else(|| invalid("unknown topology ID"))?;
        if !node.name.is_empty() || node.coordinates.is_some() {
            return Err(invalid("duplicate physical node"));
        }
        if let Some(name) = row.name {
            if !(1..=255).contains(&name.len()) || name.contains('\0') {
                return Err(invalid("expected 1 to 255 UTF-8 bytes without NUL in name"));
            }
            node.name = name;
        }
        node.coordinates = match (row.lat, row.lon, row.x, row.y, row.z) {
            (None, None, None, None, None) if !node.name.is_empty() => None,
            (Some(lat), Some(lon), None, None, None) => {
                if !(-90.0..=90.0).contains(&lat) || !(-180.0..=180.0).contains(&lon) {
                    return Err(invalid("expected lat in [-90, 90] and lon in [-180, 180]"));
                }
                Some(Coordinates::Geo { lat, lon })
            }
            (None, None, Some(x), Some(y), Some(z)) if [x, y, z].iter().all(|v| v.is_finite()) => {
                Some(Coordinates::Xyz { x, y, z })
            }
            _ => {
                return Err(invalid(
                    "expected a name or a complete finite lat/lon or x/y/z tuple",
                ));
            }
        };
        if let Some(coords) = node.coordinates {
            let geo = matches!(coords, Coordinates::Geo { .. });
            if *geographic.get_or_insert(geo) != geo {
                return Err(invalid("cannot mix lat/lon with x/y/z"));
            }
        }
        if attached {
            let site = node.clone();
            nodes.insert(Host(id), site);
        }
    }
    // Generated labels must also be unique within each hardware kind.
    let mut names = BTreeSet::new();
    for (key, node) in &mut nodes {
        let (kind, id) = match key {
            Host(id) => ("host", id),
            Switch(id) => ("switch", id),
        };
        if node.name.is_empty() {
            node.name = format!("{kind}-{id}");
        }
        if !names.insert((kind, &node.name)) {
            return Err(CompileError::Invalid(format!(
                "duplicate {kind} name {:?}",
                node.name
            )));
        }
    }
    Ok(nodes)
}
