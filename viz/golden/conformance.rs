//! DVIZ v1 section 7. The shared corpus is also consumed by the browser.
use super::wire::*;
use std::path::PathBuf;

fn fixture(name: &str) -> Vec<u8> {
    // F3 installs the shared corpus in viz/golden. A standalone recorder
    // worktree can run against the same read-only vectors from the spec.
    let dir = std::env::var_os("DVIZ_GOLDEN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let local = PathBuf::from("viz/golden");
            if local.join("single.bin").exists() {
                local
            } else {
                PathBuf::from("../../days-gpu/plans/briefs/viz/golden")
            }
        });
    std::fs::read(dir.join(name)).unwrap_or_else(|e| {
        panic!(
            "missing {name} in {} ({e}), set DVIZ_GOLDEN_DIR to the v1 corpus",
            dir.display()
        )
    })
}

fn json(name: &str) -> Vec<Record> {
    use serde_json::Value;
    // Wide fields in the human-readable corpus are strings. Deserialize the
    // typed payload directly from text so 2^64 never passes through a float.
    fn numeric(key: &str, v: &Value) -> String {
        match v {
            Value::Array(items) => {
                let list = items.iter().map(|x| numeric("", x)).collect::<Vec<_>>();
                format!("[{}]", list.join(","))
            }
            Value::Object(fields) => {
                let list = fields
                    .iter()
                    .map(|(k, x)| format!("\"{k}\":{}", numeric(k, x)))
                    .collect::<Vec<_>>();
                format!("{{{}}}", list.join(","))
            }
            Value::String(_) if matches!(key, "type" | "magic" | "name") => v.to_string(),
            Value::String(s) if s.starts_with("0x") => {
                u64::from_str_radix(&s[2..], 16).unwrap().to_string()
            }
            Value::String(s) => s.parse::<u128>().unwrap().to_string(),
            _ => v.to_string(),
        }
    }
    let entries: Vec<Value> = serde_json::from_slice(&fixture(&format!("{name}.json"))).unwrap();
    entries
        .iter()
        .map(|v| {
            let text = numeric("", v);
            let body = match v["type"].as_str().unwrap() {
                "dict" => Body::Dict(serde_json::from_str(&text).unwrap()),
                "round" => Body::Round(serde_json::from_str(&text).unwrap()),
                "gap" => Body::Gap(serde_json::from_str(&text).unwrap()),
                "snapshot" => Body::Snapshot(serde_json::from_str(&text).unwrap()),
                "end" => Body::End(serde_json::from_str(&text).unwrap()),
                "invalidate" => Body::Invalidate(serde_json::from_str(&text).unwrap()),
                _ => panic!("unknown fixture"),
            };
            Record {
                header: serde_json::from_str(&text).unwrap(),
                body,
            }
        })
        .collect()
}

fn read(bytes: &[u8]) -> Result<Vec<Record>, Error> {
    let mut stream = Decoder::default();
    let mut result = Vec::new();
    stream.push(bytes, |r| result.push(r))?;
    stream.finish()?;
    Ok(result)
}

fn encode(rs: &[Record]) -> Vec<u8> {
    let mut enc = Encoder::default();
    let mut bytes = vec![];
    for r in rs {
        bytes.extend(enc.encode(r).unwrap());
    }
    enc.finish().unwrap();
    bytes
}

#[test]
fn six_golden_streams() {
    for name in ["single", "pulse", "retry", "recovery", "sentinel", "geo"] {
        let bytes = fixture(&format!("{name}.bin"));
        let rs = json(name);
        assert_eq!(encode(&rs), bytes);
        assert_eq!(read(&bytes).unwrap(), rs);
        let mut stream = Decoder::default();
        let mut received = vec![];
        for byte in &bytes {
            stream
                .push(std::slice::from_ref(byte), |r| received.push(r))
                .unwrap();
        }
        stream.finish().unwrap();
        assert_eq!(received, rs);
        assert_eq!(encode(&received), bytes);
        let mut stream = Decoder::default();
        stream.message(&bytes, |_| {}).unwrap();
        stream.finish().unwrap();
        assert!(Decoder::default().message(&bytes[..33], |_| {}).is_err());
        for i in 0..bytes.len() {
            assert!(read(&bytes[..i]).is_err(), "{name} truncated at {i}");
        }
        let first = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
        for i in [
            0,
            4,
            6,
            7,
            8,
            24,
            80,
            81,
            bytes.len() - 17,
            first + 32,
            first + 80,
        ] {
            let mut bad = bytes.clone();
            bad[i] ^= 128;
            assert!(read(&bad).is_err(), "{name} mutation at {i}");
        }
        let mut extra = bytes;
        extra.push(0);
        assert!(read(&extra).is_err());
    }
}

type Edit = (usize, u128, usize);

fn edit(name: &str, edits: &[Edit]) -> Vec<u8> {
    let mut b = fixture(name);
    for &(at, value, width) in edits {
        b[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
    }
    if name == "recovery.bin" && edits.iter().any(|(i, _, _)| (648..928).contains(i)) {
        let mut hash = 0x4636da3017512429u64;
        let mut feed = |s: &[u8]| {
            for &byte in s {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
            }
        };
        feed(&b[680..728]);
        for start in (736..928).step_by(32) {
            feed(&b[start..start + 29]);
        }
        b[728..736].copy_from_slice(&hash.to_le_bytes());
    }
    b
}

#[test]
fn cross_field_rejections_before_publication() {
    let cases: &[(&str, &[Edit], usize, &str)] = &[
        (
            "single.bin",
            &[(1280, 2000000, 8), (1296, 3, 1)],
            2,
            "sending ranks",
        ),
        ("recovery.bin", &[(1332, 100001, 8)], 3, "wait exceeds"),
        ("recovery.bin", &[(1124, 12, 16)], 3, "snapshot commands"),
        ("recovery.bin", &[(1124, 7, 16)], 3, "snapshot commands"),
        (
            "recovery.bin",
            &[(756, 1, 4), (856, 1, 4)],
            1,
            "round commands",
        ),
        ("recovery.bin", &[(840, 100001, 8)], 1, "wait exceeds"),
    ];
    for &(name, edits, before, msg) in cases {
        let mut seen = 0;
        let mut decoder = Decoder::default();
        let err = decoder.push(&edit(name, edits), |_| seen += 1).unwrap_err();
        assert!(err.to_string().contains(msg), "{err}");
        assert_eq!(seen, before);
        assert!(decoder.finish().is_err());
    }
    read(&edit("recovery.bin", &[(840, 100000, 8)])).unwrap();
    read(&edit("recovery.bin", &[(1124, 7, 16), (756, 1, 4)])).unwrap();
    let mut limits = vec![(436, 600, 8), (484, 700, 8), (532, 800, 8), (580, 900, 8)];
    read(&edit("retry.bin", &limits)).unwrap();
    limits[3].1 = 899;
    assert!(
        read(&edit("retry.bin", &limits))
            .unwrap_err()
            .to_string()
            .contains("wait exceeds")
    );
    limits.push((588, 1, 1));
    read(&edit("retry.bin", &limits)).unwrap();
}

#[test]
fn reject_bad_counts_before_allocating() {
    for at in [88, 92, 96, 100, 104, 108, 112, 616, 620] {
        assert!(read(&edit("pulse.bin", &[(at, u32::MAX.into(), 4)])).is_err());
    }
    assert!(matches!(
        read(&edit("pulse.bin", &[(8, u32::MAX.into(), 4)])),
        Err(Error::Resource(_))
    ));
}

#[test]
fn offline_pulse_matches_the_entire_cpu_stream() {
    use super::{Backend, Source};
    let path = std::path::Path::new("viz/recorder/pulse.toml");
    let cpu = Source::Offline(Backend::Cpu(2))
        .record(path, Some(2500), None, 2)
        .unwrap();
    assert_eq!(cpu, fixture("pulse.bin"));
    let scalar = Source::Offline(Backend::Scalar)
        .record(path, Some(2500), None, 2)
        .unwrap();
    let mut expected = cpu;
    expected[84] = 1;
    assert_eq!(scalar, expected);
    let empty = Source::Offline(Backend::Scalar)
        .record(path, Some(0), None, 2)
        .unwrap();
    let zero = read(&empty).unwrap();
    assert_eq!(zero.len(), 2);
    assert!(matches!(
        &zero[1].body,
        Body::End(End {
            rounds: 0,
            events_total: 0,
            messages_total: 0,
            ..
        })
    ));
    let grouped = Source::Offline(Backend::Scalar)
        .record(path, Some(2500), Some(0), 2)
        .unwrap();
    assert!(matches!(&read(&grouped).unwrap()[0].body,Body::Dict(d) if d.mode == 1));
    let live = Source::Live {
        backend: Backend::Cpu(2),
        windows: false,
        pages: 4,
        tap_headroom_bytes: 1 << 20,
    };
    assert_eq!(
        live.record(path, Some(2500), None, 2).unwrap(),
        fixture("pulse.bin")
    );
    let mut empty_cpu = empty;
    empty_cpu[84] = 2;
    assert_eq!(live.record(path, Some(0), None, 2).unwrap(), empty_cpu);
    let grouped_live = live.record(path, Some(2500), Some(0), 2).unwrap();
    assert_eq!(
        grouped_live,
        Source::Offline(Backend::Cpu(2))
            .record(path, Some(2500), Some(0), 2)
            .unwrap()
    );
}

#[test]
fn grouped_reduction_keeps_independent_maxima_and_all_decisions() {
    let a = Sample {
        busy: 7,
        wait: 100,
        xoff: 2,
        xon: 1,
        paused: 8,
        ..Default::default()
    };
    let b = Sample {
        busy: 4,
        wait: 300,
        paused: 2,
        ..Default::default()
    };
    let c = Sample {
        marks: 3,
        ..Default::default()
    };
    let groups = [vec![0, 1], vec![2]];
    assert_eq!(
        super::project(&groups, vec![a, b, c]).unwrap(),
        [
            Sample {
                wait: 300,
                paused: 10,
                ..a
            },
            c
        ]
    );
    let full = Sample {
        marks: u32::MAX,
        ..a
    };
    assert!(super::project(&groups, vec![full, c, b]).is_err());
}

fn sequence(mut rs: Vec<Record>) -> Vec<u8> {
    for (i, r) in rs.iter_mut().enumerate() {
        r.header.seq = i as u64;
    }
    encode(&rs)
}

#[test]
fn recovery_order_anchors_and_retries() {
    let pulse = json("pulse");
    let recovery = json("recovery");
    let mut periodic = pulse.clone();
    periodic.insert(5, recovery[3].clone());
    let mut leading = recovery.clone();
    leading.remove(1);
    leading[1].body = Body::Gap(Gap {
        first: 0,
        next: 4,
        reason: 3,
    });
    let periodic = sequence(periodic);
    let leading = sequence(leading);
    for bytes in [&periodic, &leading] {
        assert_eq!(
            read(bytes).unwrap().last().unwrap().body,
            pulse.last().unwrap().body
        );
    }
    let mut bad = periodic;
    bad[648 + 4 * 280 + 88] ^= 1;
    assert!(read(&bad).is_err());
    for (offset, value) in [(41, 0), (90, 255), (62, 255), (102, 255), (151, 255)] {
        let mut bad = leading.clone();
        bad[648 + 52 + offset] = value;
        assert!(read(&bad).is_err());
    }
    let mut missing = fixture("recovery.bin");
    missing.drain(980..1556);
    missing[980 + 24..980 + 32].copy_from_slice(&3u64.to_le_bytes());
    assert!(
        read(&missing)
            .unwrap_err()
            .to_string()
            .contains("missing SNAPSHOT")
    );
    for (name, offset, value, width) in [
        ("recovery.bin", 928 + 48, 3, 4), // late join after round zero
        ("retry.bin", 904 + 32, 9, 8),    // changed starting image
        ("retry.bin", 904 + 12, 0, 4),    // stale attempt
        ("retry.bin", 1620 + 12, 0, 4),   // stale round
        ("retry.bin", 604, 0, 4),         // duplicate group member
        ("single.bin", 992 + 88 + 6 * 32 + 32, 1, 8), // local root below F
        ("pulse.bin", 648 + 48, 115, 16), // wrong horizon
        ("pulse.bin", 648 + 24, 2, 8),    // discontinuous sequence
        ("pulse.bin", 648 + 80, 0, 8),    // running digest
        ("pulse.bin", 85, 1, 1),          // padding
    ] {
        assert!(
            read(&edit(name, &[(offset, value, width)])).is_err(),
            "{name} at {offset}"
        );
    }
}

#[test]
fn nonempty_maximum_time_send_is_present_at_both_ranks() {
    const U: u64 = u64::MAX;
    let t = 1u128 << 64;
    let d = Dict {
        image_bytes: 1,
        image_fnv: feed(OFFSET, b"I"),
        stop: U,
        end: t,
        lookahead: 25,
        time_unit: 1,
        size_unit: 1,
        rate_unit: 1,
        k: 2,
        hardware: vec![
            Hardware::default(),
            Hardware {
                id: 1,
                ..Default::default()
            },
        ],
        lps: vec![
            Lp::default(),
            Lp {
                id: 1,
                hw: 1,
                partition: 1,
            },
        ],
        ..Default::default()
    };
    let send = Round {
        f: U - 25,
        h: t - 1,
        events: 1,
        messages: 1,
        digest: 0x97b3ba28ce53e900,
        partitions: vec![
            Partition {
                local: U - 25,
                sent: U,
                events: 1,
                valid: 3,
            },
            Partition::default(),
        ],
        ..Default::default()
    };
    let receive = Round {
        round: 1,
        f: U,
        h: t,
        events: 1,
        digest: 0x562c886e6406a419,
        partitions: vec![
            Partition::default(),
            Partition {
                local: U,
                events: 1,
                valid: 1,
                ..Default::default()
            },
        ],
        ..Default::default()
    };
    let end = End {
        rounds: 2,
        events_total: 2,
        messages_total: 1,
        digest: receive.digest,
        result_bytes: 1,
        result_fnv: feed(OFFSET, b"S"),
    };
    let records = [
        Body::Dict(d),
        Body::Round(send),
        Body::Round(receive),
        Body::End(end),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, body)| Record {
        header: Header {
            flags: 0,
            attempt: 0,
            run_id: 5,
            seq: i as u64,
        },
        body,
    })
    .collect::<Vec<_>>();
    let mut enc = Encoder::default();
    enc.encode(&records[0]).unwrap();
    assert_eq!(enc.prefix().digest, 0x2a9918d064d46bc9);
    let bytes = encode(&records);
    assert_eq!(bytes.len(), 596);
    assert_eq!(read(&bytes).unwrap(), records);
}

#[test]
fn incomplete_eof_and_invalidated_replay_are_terminal() {
    let b = fixture("pulse.bin");
    let mut decoder = Decoder::default();
    decoder.push(&b[..32], |_| {}).unwrap();
    assert!(decoder.finish().is_err());
    assert!(decoder.push(&b[32..], |_| {}).is_err());

    let mut trace = json("recovery");
    trace.remove(1);
    trace[1].body = Body::Gap(Gap {
        first: 0,
        next: 4,
        reason: 3,
    });
    trace.last_mut().unwrap().body = Body::Invalidate(Invalidate { reason: 2 });
    for r in &mut trace {
        r.header.flags = 1;
    }
    let mut winner = json("pulse");
    for r in &mut winner {
        r.header.attempt = 1;
    }
    trace.extend(winner);
    let bytes = sequence(trace);
    read(&bytes).unwrap();
    assert!(crate::replay(&bytes, None).is_err());
}

#[path = "placement.rs"]
mod placement;

#[test]
fn scenario_placement_joins_original_keys_and_omits_partial_coordinates() {
    let Body::Dict(geo) = &json("geo")[0].body else {
        panic!()
    };
    let custom = |nodes: &str| {
        super::dictionary::placement(
            &format!("edges = [[0,1],[1,2],[2,3]]\nhosts=[0,1]\nnodes = [{nodes}]"),
            &geo.hardware,
        )
    };
    let full = custom(
        r#"
        {id=3,name="Luna",lat=-20.25,lon=-170.5},
        {id=0,name="Kōwhai",lat=-17.75,lon=178.5},
        {id=2,name="Motu",lat=-11.75,lon=174.25},
        {id=1,name="Vela",lat=-14.25,lon=-170.75}
        "#,
    )
    .unwrap();
    assert_eq!(full, geo.placement);
    assert!(custom("").unwrap().is_none());
    let partial = custom(r#"{id=1,name="B",lat=2,lon=3}"#).unwrap().unwrap();
    assert_eq!(partial.system, 0);
    assert!(
        partial
            .nodes
            .iter()
            .all(|n| n.lat.is_none() && n.lon.is_none())
    );
    let names = partial
        .nodes
        .iter()
        .map(|n| n.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        ["host-0", "B", "switch-0", "B", "switch-2", "switch-3"]
    );
    let xyz = custom("{id=2,x=2,y=0,z=0},{id=1,x=1,y=0,z=0},{id=3,x=3,y=0,z=0},{id=0,x=0,y=0,z=0}")
        .unwrap()
        .unwrap();
    assert_eq!(xyz.system, 2);
    for (node, hw) in xyz.nodes.iter().zip(&geo.hardware) {
        assert_eq!(node.x, Some(hw.id as f64));
        assert_eq!((node.y, node.z), (Some(0.0), Some(0.0)));
    }
    for bad in [
        "{id=4,name='missing'}",
        "{id=1,name='a'},{id=1,name='b'}",
        "{id=0}",
        "{id=0,lat=10}",
        "{id=0,x=0,y=1}",
        "{id=0,x=0,y=1,z=inf}",
        "{id=0,lat=10,lon=nan}",
        "{id=1,lat=100,lon=0}",
        "{id=1,lat=10,lon=5,x=1,y=2,z=3}",
        "{id=0,lat=10,lon=5},{id=1,x=1,y=2,z=3}",
        "{id=0,name='switch-3'}",
        "{id=0,name='host-1'}",
        "{id=0,name=''}",
        "{id=1,kind='switch',name='bad'}",
    ] {
        assert!(custom(bad).is_err(), "{bad}");
    }
    let named = super::dictionary::placement(
        "nodes = [{id=0,kind='host',name='A'},{id=0,kind='switch',name='B'}]",
        &geo.hardware,
    )
    .unwrap()
    .unwrap();
    assert_eq!(named.nodes[0].name, "A");
    assert_eq!(named.nodes[2].name, "B");
}

fn wfq_star(packets: u64) -> String {
    let mut config = String::from(
        r#"seed = 1000
edges = [[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8]]
hosts = [0,1,2,3,4,5,6,7,8]
duration = 1.0
[switch]
port_rate = 8000000000
capacity = 10000000
weights = [1]
discipline = "WFQ"
drop = "TailDrop"
[link]
propagation_ns = 100000000
"#,
    );
    for src in 1..=8 {
        config.push_str(&format!(
            r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[{src},0]]
priority = 0
[flow.traffic]
initial_delay = 0.0
size = {}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
"#,
            packets * 1000
        ));
    }
    config
}

#[test]
fn wfq_star_refuses_unbounded_full_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("wfq.toml");
    // Keep the regression safe even if admission is accidentally removed.
    std::fs::write(&path, wfq_star(32)).unwrap();
    let result = super::Source::Offline(super::Backend::Scalar).record(&path, None, None, 1);
    let Err(error) = result else {
        panic!("the WFQ star bypassed Full admission")
    };
    assert!(
        error.contains("unsupported offline") && error.contains("WFQ"),
        "{error}"
    );

    // A single snapshot now fits, but the sum over four rounds is too large.
    std::fs::write(
        &path,
        wfq_star(32).replace("capacity = 10000000", "capacity = 256"),
    )
    .unwrap();
    let result = super::Source::Offline(super::Backend::Scalar).record(&path, None, None, 1);
    assert!(matches!(result, Err(e) if e.contains("variable storage budget")));

    // Test the 140 GiB case at admission only, without ever dispatching it.
    std::fs::write(&path, wfq_star(8192)).unwrap();
    let image = days::scenario::compile_config(&path).unwrap();
    assert!(
        super::witness::full_event_limit(&image)
            .unwrap_err()
            .contains("WFQ")
    );
}

#[test]
fn small_wfq_capture_remains_exact() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("single.toml");
    let config = include_str!("../../configs/ci/leanguard_wfq.toml").replace("flow_id = 0\n", "");
    std::fs::write(&path, config).unwrap();
    let bytes = super::Source::Offline(super::Backend::Scalar)
        .record(&path, None, None, 1)
        .unwrap();
    let Body::End(end) = read(&bytes).unwrap().pop().unwrap().body else {
        panic!()
    };
    assert_eq!(end.digest, 0x00643e47f6f11c85);
}

#[test]
fn recording_resolves_trace_inputs_relative_to_the_source_path() {
    let path = std::path::Path::new("tests/fixtures/aicb/reduced-dense-simai.toml");
    let expected = super::fingerprint(&days::scenario::compile_config(path).unwrap()).unwrap();
    let bytes = super::Source::Offline(super::Backend::Scalar)
        .record(path, Some(0), None, 1)
        .unwrap();
    let records = read(&bytes).unwrap();
    let Body::Dict(d) = &records[0].body else {
        panic!()
    };
    assert_eq!(
        (d.image_bytes, d.image_fnv),
        (expected.bytes, expected.hash)
    );
    assert_eq!(records.len(), 2);
}

#[cfg(unix)]
#[test]
fn replacing_rail_during_read_keeps_the_first_image_and_dictionary() {
    use std::fs::{self, File};
    use std::io::Write;
    use std::process::Command;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("rail.toml");
    let replacement = dir.path().join("next.toml");
    let first = include_str!("../../configs/rail/rail_mini_roce.toml")
        .replace("nics_per_asw = 2", "nics_per_asw = 1");
    let second = first.replace("gpus_per_server = 2", "gpus_per_server = 4");
    let record = |path: &std::path::Path| {
        super::Source::Offline(super::Backend::Scalar)
            .record(path, Some(5000), None, 1)
            .unwrap()
    };
    fs::write(&path, &first).unwrap();
    fs::write(&replacement, &second).unwrap();
    let original = record(&path);
    assert_ne!(original, record(&replacement));
    fs::remove_file(&path).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&path)
            .status()
            .unwrap()
            .success()
    );
    let raced = std::thread::scope(|scope| {
        let reader = scope.spawn(|| record(&path));
        // Opening the writer waits for the reader. Replace its path before EOF.
        let mut pipe = File::create(&path).unwrap();
        fs::rename(&replacement, &path).unwrap();
        pipe.write_all(first.as_bytes()).unwrap();
        drop(pipe);
        reader.join().unwrap()
    });
    assert!(
        raced == original,
        "the recorded image came from a second read"
    );
}
