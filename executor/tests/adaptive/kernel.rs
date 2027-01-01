//! Compile the shared text twice as C++, once with each backend's actual hash.
use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::{self, Command};

use super::*;

fn program(kernels: &str, qualifier: &str) -> String {
    let start = kernels
        .find(&format!("{qualifier} ulong spray_mix("))
        .unwrap();
    let end = kernels
        .find(&format!("{qualifier} ulong spray_hash4("))
        .unwrap();
    let hashes = &kernels[start..end];
    let body = include_str!("../../src/kernels/adaptive.inc");
    format!(
        r#"
#include <cstdint>
#include <cstdio>
using uint = uint32_t;
using ulong = uint64_t;
#define __device__
#define __forceinline__ inline
#define DAYS_ADAPTIVE 1
#define ADAPTIVE_FN {qualifier}
{hashes}
{body}
int main() {{
    unsigned long long v[13];
    while (std::scanf("%llu", &v[0]) == 1) {{
        for (int i = 1; i < 13; ++i)
            if (std::scanf("%llu", &v[i]) != 1) return 1;
        AdaptiveHops h = adaptive_next_hops(v[0], v[1], v[2], v[3], v[4]);
        AdaptiveRoute r = adaptive_route(v[0], v[1], v[2], v[5], v[3], v[6], v[7], v[4]);
        std::printf("%u %u %u %llu %u", h.first, h.count, r.kind,
            (unsigned long long)r.first, r.second);
        if (r.kind == ADAPTIVE_COMPARE) {{
            AdaptiveChoice c = adaptive_choose(v[6], v[8], v[9], (uint)r.first, r.second,
                v[10], v[11], v[12]);
            if (!c.valid) return 2;
            std::printf(" %u %llu", c.port, (unsigned long long)c.decisions);
        }}
        if (v[6] == ~0ull && adaptive_choose(v[6], false, 0, 1, 2, 0, 0, 0).valid) return 3;
        std::puts("");
    }}
}}
"#
    )
}

// Mixed fanouts, both upward stages, all downward cases, invalid endpoints,
// and the last legal draw. Some loads coincide or occupy the whole word.
fn cases() -> (String, String) {
    let mut rng = Draws(2701);
    let (mut input, mut expected) = (String::new(), String::new());
    let mut f = tree();
    for i in 0..100_000 {
        let width = (rng.next() >> 59) as u32 + 1;
        let (kind, a, b) = match i % 12 {
            0 => (SprayFabricKind::FatTree, 2, 1),
            1 => (SprayFabricKind::Rail, 3, 1),
            2 => (SprayFabricKind::Rail, 2, 4),
            3 => (SprayFabricKind::Rail, 2, u32::MAX - 1),
            4 => (SprayFabricKind::Rail, 3, width),
            5 => (SprayFabricKind::FatTree, 8, 2),
            _ => (SprayFabricKind::FatTree, 2 * width * width, width),
        };
        f.kind = kind;
        f.param_a = a;
        f.param_b = b;
        let leaf = (rng.next() >> 32) as u32 % a;
        let switch = match i % 12 {
            0 | 1 => 1 - leaf.min(1),
            2 | 3 | 5 => (leaf + 1) % a,
            4 => a + (rng.next() >> 32) as u32 % b,
            6 => leaf,
            7 => a + leaf,
            8 => 2 * a + (rng.next() >> 32) as u32 % (b * b),
            9 => u32::MAX,
            10 => a + (leaf + b) % a,
            _ => (rng.next() >> 32) as u32 % (2 * a),
        };
        let seed = rng.next();
        let n = match i % 19 {
            0 => 0,
            1 => u64::MAX,
            2 => u64::MAX - 1,
            _ => rng.next(),
        };
        let host = rng.next();
        let h = next_hops(&f, switch, leaf);
        let memory = if n > 0 && h.count > 1 {
            Some(h.first + (rng.next() >> 32) as u32 % h.count)
        } else {
            None
        };
        let state = AdaptiveState {
            memory,
            decisions: n,
        };
        let probe = route(&f, seed, switch, n, host, leaf);
        let (x, y, z) = match i % 7 {
            0 => (0, 0, 0),
            1 => (u64::MAX, u64::MAX - 1, u64::MAX - 2),
            2 => (1000, 64, 64),
            3 => (1000, 1001, 1000),
            _ => (rng.next(), rng.next(), rng.next()),
        };
        let z = match probe {
            Some(Route::Compare(left, _)) if memory == Some(left) => x,
            Some(Route::Compare(_, right)) if memory == Some(right) => y,
            _ => z,
        };
        writeln!(
            input,
            "{} {a} {b} {switch} {leaf} {seed} {n} {host} {} {} {x} {y} {z}",
            kind as u8,
            u8::from(memory.is_some()),
            memory.unwrap_or(0)
        )
        .unwrap();
        write!(expected, "{} {} ", h.first, h.count).unwrap();
        match probe {
            None => writeln!(expected, "0 0 0"),
            Some(Route::Host(p)) => writeln!(expected, "1 {p} 0"),
            Some(Route::Switch(p)) => writeln!(expected, "2 {p} 0"),
            Some(Route::Compare(left, right)) => {
                let (port, next) = choose(state, left, right, x, y, z).unwrap();
                writeln!(expected, "3 {left} {right} {port} {}", next.decisions)
            }
        }
        .unwrap();
    }
    (input, expected)
}

fn compare(name: &str, kernels: &str, qualifier: &str) {
    let base =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("adaptive_{name}_{}", process::id()));
    let source = base.with_extension("cpp");
    let data = base.with_extension("in");
    fs::write(&source, program(kernels, qualifier)).unwrap();
    let compiler = std::env::var_os("CXX").unwrap_or_else(|| "c++".into());
    let built = Command::new(compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap();
    assert!(built.success(), "{}", source.display());
    let (input, expected) = cases();
    fs::write(&data, &input).unwrap();
    let run = Command::new(&base)
        .stdin(fs::File::open(&data).unwrap())
        .output()
        .unwrap();
    assert!(run.status.success());
    let actual = String::from_utf8(run.stdout).unwrap();
    assert_eq!(actual.lines().count(), expected.lines().count());
    for ((line, want), given) in actual.lines().zip(expected.lines()).zip(input.lines()) {
        assert_eq!(line, want, "{name} input {given}");
    }
    for file in [base, source, data] {
        fs::remove_file(file).unwrap();
    }
}

#[test]
fn metal_text_matches_rust() {
    compare(
        "metal",
        include_str!("../../src/metal_kernels.metal"),
        "inline",
    );
}

#[test]
fn cuda_text_matches_rust() {
    compare(
        "cuda",
        include_str!("../../src/cuda_kernels.cu"),
        "__device__ __forceinline__",
    );
}
