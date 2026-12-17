//! The one-rack Vera Rubin NVL72 packet fixture with hop-by-hop credit flow control in place of
//! PFC: it lowers to the PFC fixture's flows and routes, carries credit state on every host and
//! switch queue, and is admitted on every backend.

use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{Backend, SimulationImage, validate};

const PFC: &str = "rubin-nvl72-1rack-inkling-packet.toml";
const CREDIT: &str = "rubin-nvl72-1rack-inkling-packet-credit.toml";

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/workloads")
        .join(name)
}

fn lower(name: &str) -> SimulationImage {
    compile_config(&fixture(name)).unwrap_or_else(|error| panic!("{name}: {error}"))
}

#[test]
fn credit_rack_replaces_pfc_with_credits_on_the_same_flows() {
    let credit = lower(CREDIT);
    let pfc = lower(PFC);

    // Same lowered traffic: flow count, endpoints and explicit routes.
    assert_eq!(credit.flows.len(), pfc.flows.len());
    for (c, p) in credit.flows.iter().zip(&pfc.flows) {
        assert_eq!(c.route, p.route);
    }
    assert_eq!(credit.nodes.len(), 148);

    // Every switch queue carries credit state and none carries PFC state.
    for switch in &credit.switch_states {
        for queue in &switch.queues {
            assert!(queue.pfc_state().is_none());
            let state = queue.credit_state().expect("credited switch queue");
            for ingress in &state.ingresses {
                assert_eq!(ingress.unit_bytes, 9_000);
                assert_eq!(ingress.coalesce_units, 4);
            }
        }
    }
    // Every host feeding the leaf owns the credits of its uplink.
    for host in &credit.host_states {
        let egress = host.credit_state().expect("credited host uplink");
        assert_eq!(egress.initial_credits, 100);
        assert_eq!(egress.unit_bytes, 9_000);
    }
    // The 26 ns lookahead of the PFC rack is unchanged.
    let lookahead = |image: &SimulationImage| image.channels.iter().map(|c| c.min_delay_ns).min();
    assert_eq!(lookahead(&credit), Some(26));
    assert_eq!(lookahead(&credit), lookahead(&pfc));

    for backend in [Backend::Scalar, Backend::Metal, Backend::Cuda] {
        validate(&credit, backend).unwrap_or_else(|error| panic!("{backend:?}: {error}"));
    }
}
