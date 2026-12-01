use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde::Deserialize;

use crate::scenario::workload::Workload;
use crate::topos::config::{TopoCategory, TopoConfig};
use crate::topos::rail::{RailTopology, ServerLocality};
use crate::utils::sha256::sha256_hex;
use crate::workload::aicb::{
    RailShape, derive_fabric, fabric_tables, parse_simai_conf, simai_transport,
};

use super::{ChakraError, decode_et, lower};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkloadTable {
    chakra: ChakraTable,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ChakraTable {
    et_prefix: String,
    comm_groups: Option<String>,
    simai_conf: String,
    simai_conf_sha256: String,
}

/// The input to the ordinary scenario compiler.
#[derive(Debug)]
pub struct PreparedScenario {
    pub text: String,
    pub workload: Workload,
}

fn invalid(message: impl Into<String>) -> ChakraError {
    ChakraError::new("InvalidChakraScenario", message)
}

fn read(path: &Path, kind: &'static str) -> Result<Vec<u8>, ChakraError> {
    fs::read(path).map_err(|error| ChakraError::new(kind, error.to_string()).at_path(path))
}

/// Decode the per-rank ET files and resolve the scenario's rail fabric and transport.
pub fn prepare(path: &Path, text: &str) -> Result<PreparedScenario, ChakraError> {
    let mut table: toml::Table =
        toml::from_str(text).map_err(|error| invalid(error.to_string()))?;
    for name in [
        "switch",
        "link",
        "routing",
        "flow",
        "flow_set",
        "collective",
        "collective_set",
        "compute",
    ] {
        if table.contains_key(name) {
            return Err(invalid(format!(
                "[workload.chakra] derives [{name}] from SimAI.conf and the ET; remove that table"
            )));
        }
    }
    let workload = table
        .remove("workload")
        .ok_or_else(|| invalid("missing [workload.chakra]"))?;
    let config = workload
        .try_into::<WorkloadTable>()
        .map_err(|error| invalid(format!("[workload]: {error}")))?
        .chakra;

    let topology = table
        .get("topology")
        .cloned()
        .ok_or_else(|| invalid("missing [topology] category = \"SpectrumX\""))?;
    let topology = topology
        .try_into::<TopoConfig>()
        .map_err(|error| invalid(format!("[topology]: {error}")))?;
    let (TopoCategory::SpectrumX, Some(spectrum_x)) = (topology.category, topology.spectrum_x)
    else {
        return Err(invalid(
            "[workload.chakra] requires [topology] category = \"SpectrumX\" and [topology.spectrum_x]",
        ));
    };
    let profile = RailTopology::new(&spectrum_x)
        .map_err(|error| invalid(format!("rail fabric: {error}")))?
        .profile();
    let locality = ServerLocality::new(profile);

    let directory = path.parent().unwrap_or_else(|| Path::new("."));
    let conf_path = directory.join(config.simai_conf);
    let conf_bytes = read(&conf_path, "InvalidChakraScenario")?;
    let digest = sha256_hex(&conf_bytes);
    if digest != config.simai_conf_sha256 {
        return Err(invalid(format!(
            "{} has sha256 {digest}, expected {}",
            conf_path.display(),
            config.simai_conf_sha256
        )));
    }
    let conf = std::str::from_utf8(&conf_bytes)
        .map_err(|error| invalid(error.to_string()).at_path(&conf_path))?;
    let conf =
        parse_simai_conf(conf).map_err(|error| invalid(error.to_string()).at_path(&conf_path))?;
    let mtu = conf
        .mtu_bytes()
        .map_err(|error| invalid(error.to_string()).at_path(&conf_path))?;
    let max_bdp_bytes = locality
        .max_bdp_bytes(mtu)
        .ok_or_else(|| invalid("rail fabric: maximum BDP does not fit in u64 bytes"))?;
    let fabric = derive_fabric(&conf, &RailShape::from(&spectrum_x), max_bdp_bytes)
        .map_err(|error| invalid(error.to_string()).at_path(&conf_path))?;

    let mut groups = BTreeMap::new();
    if let Some(filename) = config.comm_groups {
        let group_path = directory.join(filename);
        groups = serde_json::from_slice(&read(&group_path, "InvalidChakraCommunicators")?)
            .map_err(|error| {
                ChakraError::new("InvalidChakraCommunicators", error.to_string())
                    .at_path(&group_path)
            })?;
    }
    let prefix = directory.join(config.et_prefix);
    let mut traces = Vec::with_capacity(profile.gpus as usize);
    for rank in 0..profile.gpus {
        let mut rank_path = prefix.as_os_str().to_owned();
        rank_path.push(format!(".{rank}.et"));
        let rank_path = Path::new(&rank_path);
        let bytes = read(rank_path, "InvalidChakraEt")?;
        traces.push(decode_et(&bytes).map_err(|error| error.at_path(rank_path))?);
    }
    let workload = lower(
        &traces,
        &groups,
        &locality,
        fabric.mtu_bytes,
        simai_transport(&fabric),
    )?;
    let mut text = toml::to_string(&table).map_err(|error| invalid(error.to_string()))?;
    text.push_str(&fabric_tables(&fabric));
    Ok(PreparedScenario { text, workload })
}
