//! Revision 2. Mutate only the first DICT, keeping the next records adjacent.
use super::*;

fn dict(rs: &mut [Record]) -> &mut Dict {
    let Body::Dict(d) = &mut rs[0].body else {
        panic!("expected DICT")
    };
    d
}

fn suffix(stream: &[u8], base: usize, block: &[u8]) -> Vec<u8> {
    let end = u32::from_le_bytes(stream[8..12].try_into().unwrap()) as usize;
    let mut bytes = [&stream[..base], block, &stream[end..]].concat();
    bytes[8..12].copy_from_slice(&((base + block.len()) as u32).to_le_bytes());
    bytes
}

fn reject(bytes: &[u8], case: &str) {
    let result = Decoder::default().push(bytes, |_| panic!("published bad DICT: {case}"));
    assert!(
        matches!(result, Err(Error::Invalid(_))),
        "{case}: {result:?}"
    );
}

#[test]
fn geo_can_be_removed_renamed_or_moved_without_changing_the_run() {
    let geo = fixture("geo.bin");
    assert_eq!(&geo[1208..1218], b"\x01\x01\x07K\xc5\x8dwhai");
    assert_eq!(
        [1210, 1234, 1255, 1279, 1300, 1321].map(|i| geo[i]),
        [7, 4, 7, 4, 4, 4]
    );
    let mut stripped = json("geo");
    let placement = dict(&mut stripped).placement.take().unwrap();
    assert_eq!(placement.nodes[0], placement.nodes[2]);
    assert_eq!(placement.nodes[1], placement.nodes[3]);
    let plain = suffix(&geo, 1208, &[]);
    assert_eq!(read(&plain).unwrap(), stripped);
    assert_eq!(encode(&stripped), plain);

    let mut renamed = json("geo");
    dict(&mut renamed).placement.as_mut().unwrap().nodes[0].name = "Node A".into();
    let bytes = encode(&renamed);
    assert_eq!(&bytes[1341..], &geo[1342..]); // New name is one byte shorter.
    assert_eq!(read(&bytes).unwrap(), renamed);
    for (lat, lon) in [(-90.0_f64, 180.0_f64), (90.0, -180.0), (-0.0, 0.0)] {
        let mut moved = geo.clone();
        moved[1218..1226].copy_from_slice(&lat.to_le_bytes());
        moved[1226..1234].copy_from_slice(&lon.to_le_bytes());
        let mut expected = json("geo");
        let site = &mut dict(&mut expected).placement.as_mut().unwrap().nodes[0];
        (site.lat, site.lon) = (Some(lat), Some(lon));
        assert_eq!(read(&moved).unwrap(), expected);
        assert_eq!(encode(&expected), moved);
    }
}

#[test]
fn geo_rejects_bad_suffixes_before_publication() {
    let geo = fixture("geo.bin");
    let block = &geo[1208..1342];
    for n in 1..block.len() {
        reject(
            &suffix(&geo, 1208, &block[..n]),
            &format!("prefix of {n} bytes"),
        );
    }
    reject(
        &suffix(&geo, 1208, &[block, &[0]].concat()),
        "trailing byte",
    );
    reject(&suffix(&geo, 1208, &block.repeat(2)), "second block");
    for (at, bytes) in [
        (1208, &[0][..]),
        (1208, &[2]),
        (1209, &[3]),
        (1209, &[0]),
        (1209, &[2]),
        (1210, &[0]),
        (1210, &[255]),
        (1211, &[0]),
        (1212, &[255]),
        (1212, b"\xc0\x80"),
        (1211, b"\xed\xa0\x80"),
        (1211, b"\xf4\x90\x80\x80"),
        (1217, b"\xc3"),
        (1322, b"Motu"),
    ] {
        let mut bad = geo.clone();
        bad[at..at + bytes.len()].copy_from_slice(bytes);
        reject(&bad, &format!("{bytes:x?} at {at}"));
    }
    for (at, limit) in [(1218, 90.0_f64), (1226, 180.0)] {
        for v in [
            -limit - 0.0001,
            limit + 0.0001,
            -limit.next_up(),
            limit.next_up(),
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ] {
            let mut bad = geo.clone();
            bad[at..at + 8].copy_from_slice(&v.to_le_bytes());
            reject(&bad, &format!("geo {v} at {at}"));
        }
    }
}

fn labels(names: [&str; 4]) -> Placement {
    Placement {
        version: 1,
        system: 0,
        nodes: names
            .into_iter()
            .map(|name| PlacementNode {
                name: name.into(),
                ..Default::default()
            })
            .collect(),
    }
}

#[test]
fn labels_are_exact_utf8_scoped_to_kind_and_attempt() {
    let longest = "🍎".repeat(63) + "abc";
    let names = ["A", "a", "A", &longest];
    for (name, base, labels_in) in [
        ("single", 648, names),
        ("single", 648, ["é", "e\u{301}", "\u{feff}x", "x"]),
        ("retry", 716, names), // The replacement DICT has no placement.
    ] {
        let mut block = vec![1, 0];
        for label in labels_in {
            block.push(u8::try_from(label.len()).unwrap());
            block.extend(label.as_bytes());
        }
        let bytes = suffix(&fixture(&format!("{name}.bin")), base, &block);
        let mut expected = json(name);
        dict(&mut expected).placement = Some(labels(labels_in));
        assert_eq!(read(&bytes).unwrap(), expected);
        assert_eq!(encode(&expected), bytes);
    }

    for block in [
        &b"\x01\x00\x01A\x01A\x01C\x01D"[..],
        "\x01\x00\x01a\x01b\x03東\x03東".as_bytes(),
        b"\x01\x00\x03a\0b\x01b\x01c\x01d",
    ] {
        reject(
            &suffix(&fixture("single.bin"), 648, block),
            "duplicate within kind or NUL",
        );
    }
    for bad in ["", "a\0b", "a", &(longest + "!")] {
        let mut rs = json("single");
        dict(&mut rs).placement = Some(labels([bad, "a", "b", "c"]));
        assert!(
            Encoder::default().encode(&rs[0]).is_err(),
            "bad name {bad:?}"
        );
    }
}

#[test]
fn placement_counts_toward_the_record_budget() {
    let mut rs = json("sentinel");
    let d = dict(&mut rs);
    // 60,000 * (24 hardware + 256 label) alone exceeds 16 MiB.
    let hw = d.hardware[0];
    d.hardware = (0..60_000).map(|id| Hardware { id, ..hw }).collect();
    let nodes = d
        .hardware
        .iter()
        .map(|h| PlacementNode {
            name: format!("{:0255}", h.id),
            ..Default::default()
        })
        .collect();
    d.placement = Some(Placement {
        version: 1,
        system: 0,
        nodes,
    });
    let mut encoder = Encoder::default();
    assert!(matches!(encoder.encode(&rs[0]), Err(Error::Resource(_))));
    dict(&mut rs).placement = None;
    encoder.encode(&rs[0]).unwrap();
}

#[test]
fn encoder_requires_one_complete_entry_per_hardware_of_the_declared_system() {
    let geo = json("geo");
    let reject = |edit: fn(&mut Placement)| {
        let mut rs = geo.clone();
        edit(dict(&mut rs).placement.as_mut().unwrap());
        assert!(matches!(
            Encoder::default().encode(&rs[0]),
            Err(Error::Invalid(_))
        ));
    };
    reject(|p| p.version = 0);
    reject(|p| p.version = 2);
    reject(|p| p.system = 3);
    reject(|p| p.system = 0);
    reject(|p| p.system = 2);
    reject(|p| p.nodes.truncate(5));
    reject(|p| p.nodes.push(p.nodes[0].clone()));
    reject(|p| p.nodes[0].lat = None);
    reject(|p| p.nodes[0].lon = None);
    reject(|p| p.nodes[0].z = Some(0.0));
    reject(|p| p.nodes[0].lat = Some(f64::NAN));
    reject(|p| p.nodes[0].lon = Some(180.0_f64.next_up()));
    reject(|p| p.nodes[1].name = p.nodes[0].name.clone());
}

#[test]
fn xyz_preserves_all_finite_bits_and_rejects_nonfinite_axes() {
    let mut rs = json("single");
    let mut p = labels(["A", "a", "A", "B"]);
    p.system = 2;
    let mut block = vec![1, 2];
    for node in &mut p.nodes {
        let [x, y, z] = [-f64::MAX, f64::from_bits(1), -0.0];
        (node.x, node.y, node.z) = (Some(x), Some(y), Some(z));
        block.extend([1, node.name.as_bytes()[0]]);
        for value in [x, y, z] {
            block.extend(value.to_le_bytes());
        }
    }
    dict(&mut rs).placement = Some(p);
    let bytes = suffix(&fixture("single.bin"), 648, &block);
    let decoded = read(&bytes).unwrap();
    assert_eq!(decoded, rs);
    assert_eq!(encode(&decoded), bytes);
    for at in [652, 660, 668] {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let mut bad = bytes.clone();
            bad[at..at + 8].copy_from_slice(&v.to_le_bytes());
            reject(&bad, &format!("xyz {v} at {at}"));
        }
    }
}
