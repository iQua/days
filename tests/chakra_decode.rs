//! Wire-format and jsonizer oracles from the pinned Chakra release.

use days::workload::chakra::{Attribute, AttributeValue, Metadata, Node, Trace, decode_et};
use serde_json::Value;
use std::path::Path;

fn number(value: &Value) -> u64 {
    value.as_str().map_or(0, |text| text.parse().unwrap())
}

fn string(value: &Value) -> String {
    value.as_str().unwrap_or_default().to_owned()
}

fn dependencies(value: &Value) -> Vec<u64> {
    value.as_array().into_iter().flatten().map(number).collect()
}

fn attributes(value: &Value) -> Vec<Attribute> {
    value
        .as_array()
        .into_iter()
        .flatten()
        .map(|attribute| {
            let value = attribute["int64Val"]
                .as_str()
                .map(|val| AttributeValue::Int64(val.parse().unwrap()))
                .or_else(|| attribute["boolVal"].as_bool().map(AttributeValue::Bool))
                .or_else(|| {
                    attribute["stringVal"]
                        .as_str()
                        .map(|val| AttributeValue::String(val.to_owned()))
                });
            Attribute {
                name: string(&attribute["name"]),
                value,
            }
        })
        .collect()
}

fn oracle(et: &Path) {
    let wire = std::fs::read(et).unwrap();
    let json = std::fs::read(et.with_extension("json")).unwrap();
    let mut records = serde_json::Deserializer::from_slice(&json).into_iter::<Value>();
    let metadata = records.next().unwrap().unwrap();
    let nodes = records
        .map(|record| {
            let node = record.unwrap();
            let node_type = match node["type"].as_str().unwrap() {
                "COMP_NODE" => 4,
                "COMM_COLL_NODE" => 7,
                other => panic!("unexpected jsonizer node type {other}"),
            };
            Node {
                id: number(&node["id"]),
                name: string(&node["name"]),
                node_type,
                data_deps: dependencies(&node["dataDeps"]),
                ctrl_deps: dependencies(&node["ctrlDeps"]),
                start_time_micros: number(&node["startTimeMicros"]),
                duration_micros: number(&node["durationMicros"]),
                attributes: attributes(&node["attr"]),
            }
        })
        .collect();
    let expected = Trace {
        metadata: Metadata {
            version: string(&metadata["version"]),
            attributes: attributes(&metadata["attr"]),
        },
        nodes,
    };
    assert_eq!(decode_et(&wire).unwrap(), expected, "{}", et.display());
}

#[test]
fn chakra_rank_zero_trace_matches_pinned_jsonizer() {
    oracle(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/chakra/mini_gpt13b.0.et"));
}

#[test]
fn text_converter_et_matches_pinned_jsonizer() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/chakra/dp_3layer");
    for rank in 0..8 {
        oracle(&dir.join(format!("dp_3layer.{rank}.et")));
    }
}

fn varint(wire: &mut Vec<u8>, mut value: u64) {
    while value > 0x7f {
        wire.push(value as u8 | 0x80);
        value >>= 7;
    }
    wire.push(value as u8);
}

fn frame(wire: &mut Vec<u8>, payload: &[u8]) {
    varint(wire, payload.len() as u64);
    wire.extend_from_slice(payload);
}

#[test]
fn mixed_packed_and_unpacked_dependencies_preserve_wire_order() {
    let node = [
        0x2a, 2, 0, 8, // packed data deps
        0x20, 4, // unpacked control dep
        0x28, 9, // unpacked data dep
        0x22, 2, 0xac, 2, // packed control dep, 300
        0x2a, 0, // an empty packed field
        0x30, 13, 0x38, 17, 0x18, 4, // timing and COMP type
    ];
    let mut wire = vec![0]; // proto3 default metadata
    frame(&mut wire, &node);
    let trace = decode_et(&wire).unwrap();
    assert_eq!(
        trace.metadata,
        Metadata {
            version: String::new(),
            attributes: vec![]
        }
    );
    assert_eq!(
        trace.nodes,
        vec![Node {
            id: 0,
            name: String::new(),
            node_type: 4,
            data_deps: vec![0, 8, 9],
            ctrl_deps: vec![4, 300],
            start_time_micros: 13,
            duration_micros: 17,
            attributes: vec![],
        }]
    );
}

#[test]
fn unknown_fields_do_not_displace_understood_values() {
    let mut node = vec![0x18, 4]; // COMP
    for (kind, data) in [(0, &[1][..]), (1, &[0; 8]), (2, &[2, 0, 0]), (5, &[0; 4])] {
        varint(&mut node, (99 << 3) | kind);
        node.extend_from_slice(data);
    }
    let mut attribute = vec![0x0a, 1, b'x', 0x48]; // name and int64 value
    varint(&mut attribute, u64::MAX); // int64 -1
    varint(&mut attribute, 99 << 3);
    varint(&mut attribute, 12);
    node.push(0x52);
    frame(&mut node, &attribute);
    let mut wire = vec![0];
    frame(&mut wire, &node);
    let trace = decode_et(&wire).unwrap();
    assert_eq!(trace.nodes[0].node_type, 4);
    assert_eq!(
        trace.nodes[0].attributes,
        vec![Attribute {
            name: "x".to_owned(),
            value: Some(AttributeValue::Int64(-1)),
        }]
    );
}

// Encode rank 3's COMP -> AllReduce -> COMP sequence with a suffix in `comm_size`.
fn reviewed_all_reduce(size_suffix: &[u8]) -> Vec<u8> {
    let mut wire = vec![0, 2, 0x18, 4]; // default metadata and first COMP
    let mut collective = vec![0x08, 1, 0x18, 7, 0x20, 0, 0x52];
    frame(&mut collective, b"\x0a\x09comm_type\x48\x00");
    let mut size = b"\x0a\x09comm_size\x48\x80\x20".to_vec(); // int64_val = 4096
    size.extend_from_slice(size_suffix);
    collective.push(0x52);
    frame(&mut collective, &size);
    frame(&mut wire, &collective);
    frame(&mut wire, &[0x08, 2, 0x18, 4, 0x20, 1]);
    wire
}

#[test]
fn wrong_wire_oneof_members_preserve_the_previous_value() {
    let control = decode_et(&reviewed_all_reduce(&[])).unwrap();
    assert_eq!(
        control.nodes[1].attributes[1].value,
        Some(AttributeValue::Int64(4096))
    );
    for suffix in [
        &[0x18, 0][..], // review reproduction: double_val sent as varint
        &[0x4a, 0][..], // duplicate int64_val sent as an empty length-delimited field
    ] {
        assert_eq!(decode_et(&reviewed_all_reduce(suffix)).unwrap(), control);
    }
    let mut double = vec![0x19]; // correctly encoded double_val supersedes int64_val
    double.extend_from_slice(&[0; 8]);
    let trace = decode_et(&reviewed_all_reduce(&double)).unwrap();
    assert_eq!(trace.nodes[1].attributes[1].value, None);
}

#[test]
fn malformed_wrong_wire_oneof_names_the_rank_file_and_record() {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("case.toml");
    let (topology, _) = include_str!("fixtures/aicb/gpt13b-simai.toml")
        .split_once("[workload.aicb]")
        .unwrap();
    let topology = topology
        .replace("gpus = 128", "gpus = 8")
        .replace("gpus_per_server = 8", "gpus_per_server = 4");
    std::fs::write(
        &config,
        format!(
            "{topology}[workload.chakra]\n\
             et_prefix = \"review\"\n\
             simai_conf = \"SimAI.conf\"\n\
             simai_conf_sha256 = \"1fe56bee9c2a0e0f27fdbe816c2c51c9254b5d5a6c5e05adaac347a758e77fcf\"\n"
        ),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("SimAI.conf"),
        include_bytes!("fixtures/aicb/SimAI.conf"),
    )
    .unwrap();
    for rank in 0..8 {
        let suffix = if rank == 3 { &[0x18, 0x80][..] } else { &[] }; // truncated varint
        std::fs::write(
            dir.path().join(format!("review.{rank}.et")),
            reviewed_all_reduce(suffix),
        )
        .unwrap();
    }
    let error = days::scenario::compile_config(&config)
        .unwrap_err()
        .to_string();
    for expected in [
        "InvalidChakraEt",
        "review.3.et",
        "record at offset 4",
        "truncated varint",
    ] {
        assert!(error.contains(expected), "missing {expected}: {error}");
    }
}

#[test]
fn malformed_records_identify_the_record_offset() {
    let cases = [
        (&[][..], 0),                             // no metadata record
        (&[0x80][..], 0),                         // truncated length
        (&[0x80, 0x80, 0x80, 0x80, 0x10][..], 0), // length wider than uint32
        (&[0, 2, 0x08][..], 1),                   // truncated record
        (&[0, 1, 0][..], 1),                      // field zero
        (&[0, 1, 0x7f][..], 1),                   // invalid wire type
        (&[0, 2, 0x0a, 0][..], 1),                // Node.id has the wrong wire type
        (&[0, 3, 0x12, 1, 0xff][..], 1),          // invalid UTF-8
        (&[0, 3, 0x2a, 1, 0x80][..], 1),          // truncated packed varint
        (
            &[
                0, 11, 0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2,
            ][..],
            1,
        ), // overflowing uint64
    ];
    for (wire, offset) in cases {
        let error = decode_et(wire).unwrap_err().to_string();
        assert!(error.contains("InvalidChakraEt"), "{wire:?}: {error}");
        assert!(
            error.contains(&format!("offset {offset}")),
            "{wire:?}: {error}"
        );
    }
}
