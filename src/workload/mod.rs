//! Workload adapters that lower external workload descriptions into Days scenarios.

pub mod aicb;
pub mod chakra;
mod fusion;

pub(crate) enum Adapter {
    Aicb,
    Chakra,
    Conflicting,
}

/// Identify the adapter after the ordinary scenario parser refuses the file.
pub(crate) fn adapter(text: &str) -> Option<Adapter> {
    #[derive(serde::Deserialize)]
    struct Probe {
        workload: Option<toml::Table>,
    }
    let workload = toml::from_str::<Probe>(text).ok()?.workload?;
    match (
        workload.contains_key("aicb"),
        workload.contains_key("chakra"),
    ) {
        (true, false) => Some(Adapter::Aicb),
        (false, true) => Some(Adapter::Chakra),
        (true, true) => Some(Adapter::Conflicting),
        (false, false) => None,
    }
}
