//! Optional DICT suffix. Names and positions are display metadata only.
use std::collections::HashSet;

use super::{Error, Hardware, Input, Result, check};

#[derive(Clone, Debug, PartialEq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct Placement {
    pub version: u8,
    pub system: u8,
    pub nodes: Vec<PlacementNode>,
}

#[derive(Clone, Debug, Default, PartialEq)]
#[cfg_attr(test, derive(serde::Deserialize))]
pub struct PlacementNode {
    pub name: String,
    pub lat: Option<f64>,
    pub lon: Option<f64>,
    pub x: Option<f64>,
    pub y: Option<f64>,
    pub z: Option<f64>,
}

impl PlacementNode {
    pub fn system(&self) -> Result<u8> {
        match (self.lat, self.lon, self.x, self.y, self.z) {
            (None, None, None, None, None) => Ok(0),
            (Some(lat), Some(lon), None, None, None)
                if (-90.0..=90.0).contains(&lat) && (-180.0..=180.0).contains(&lon) =>
            {
                Ok(1)
            }
            (None, None, Some(x), Some(y), Some(z))
                if [x, y, z].into_iter().all(f64::is_finite) =>
            {
                Ok(2)
            }
            _ => Err(Error::Invalid("invalid placement coordinates")),
        }
    }
}

fn dimensions(version: u8, system: u8) -> Result<usize> {
    check(version == 1, "unknown placement version")?;
    [0, 2, 3]
        .get(system as usize)
        .copied()
        .ok_or(Error::Invalid("unknown coordinate system"))
}

impl Placement {
    pub(super) fn read(input: &mut Input<'_>, count: usize) -> Result<Option<Self>> {
        if input.0.is_empty() {
            return Ok(None);
        }
        let [version, system] = input.take()?;
        let axes = dimensions(version, system)?;
        // Reserve the length byte, at least one UTF-8 byte and all coordinates.
        check(count <= input.0.len() / (2 + axes * 8), "short placement")?;
        let nodes = input.table(count, |r| {
            let [len] = r.take()?;
            let (raw, rest) =
                r.0.split_at_checked(len as usize)
                    .ok_or(Error::Invalid("short name"))?;
            let name = std::str::from_utf8(raw)
                .map_err(|_| Error::Invalid("invalid name UTF-8"))?
                .to_owned();
            r.0 = rest;
            let mut node = PlacementNode {
                name,
                ..Default::default()
            };
            let mut next = || r.take().map(f64::from_le_bytes).map(Some);
            match system {
                1 => {
                    node.lat = next()?;
                    node.lon = next()?;
                }
                2 => {
                    node.x = next()?;
                    node.y = next()?;
                    node.z = next()?;
                }
                _ => (),
            }
            Ok(node)
        })?;
        check(input.0.is_empty(), "extra placement bytes")?;
        Ok(Some(Self {
            version,
            system,
            nodes,
        }))
    }

    pub(crate) fn checked_size(&self, hardware: &[Hardware]) -> Result<u64> {
        let axes = dimensions(self.version, self.system)?;
        check(
            hardware.len() == self.nodes.len(),
            "placement count mismatch",
        )?;
        let mut names = HashSet::new();
        names
            .try_reserve(self.nodes.len())
            .map_err(|_| Error::Resource("placement names"))?;
        let mut size = 2;
        for (hw, node) in hardware.iter().zip(&self.nodes) {
            let n = node.name.len();
            check(
                (1..=255).contains(&n) && !node.name.contains('\0'),
                "invalid placement name",
            )?;
            check(
                names.insert((hw.kind, &node.name)),
                "duplicate placement name",
            )?;
            check(
                node.system()? == self.system,
                "inconsistent coordinate system",
            )?;
            size += (1 + n + 8 * axes) as u64;
        }
        Ok(size)
    }

    pub(super) fn write(&self, out: &mut Vec<u8>) {
        out.extend([self.version, self.system]);
        for n in &self.nodes {
            // checked_size verifies all byte lengths and tuples before encoding.
            out.push(n.name.len() as u8);
            out.extend_from_slice(n.name.as_bytes());
            for v in [n.lat, n.lon, n.x, n.y, n.z].into_iter().flatten() {
                out.extend(v.to_le_bytes());
            }
        }
    }
}
