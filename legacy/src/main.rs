//! The main program for running a simulation using a specific configuration.

use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        panic!(
            "Please provide the path to the toml configuration file: cargo run --release -p days-legacy -- <path>"
        );
    }

    let path = args[1].clone();

    if let Err(error) = days_legacy::validate_config(&path) {
        eprintln!("Simulation failed: {error}");
        std::process::exit(1);
    }

    let env = env_logger::Env::default().filter_or("RUST_LOG", "info");
    env_logger::init_from_env(env);

    if let Err(error) = days_legacy::run_simulation_from_config(&path) {
        eprintln!("Simulation failed: {error}");
        std::process::exit(1);
    }
}
