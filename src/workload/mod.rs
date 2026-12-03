//! Workload adapters that lower external workload descriptions into Days scenarios.

pub mod aicb;
pub mod chakra;
mod expert_tp;
mod fusion;
pub mod template;

pub(crate) enum Adapter {
    Aicb,
    Chakra,
    Template,
    Conflicting,
}

fn workload_table(text: &str) -> Option<toml::Table> {
    #[derive(serde::Deserialize)]
    struct Probe {
        workload: Option<toml::Table>,
    }
    toml::from_str::<Probe>(text).ok()?.workload
}

pub(crate) fn adapter(text: &str) -> Option<Adapter> {
    let workload = workload_table(text)?;
    match (
        workload.contains_key("aicb"),
        workload.contains_key("chakra"),
        workload.contains_key("template"),
    ) {
        (true, false, false) => Some(Adapter::Aicb),
        (false, true, false) => Some(Adapter::Chakra),
        (false, false, true) => Some(Adapter::Template),
        (false, false, false) => None,
        _ => Some(Adapter::Conflicting),
    }
}
