//! The records of a run with several queues at one switch.
use super::*;

type Rows = Vec<BTreeMap<String, String>>;

fn rows(text: &str) -> Rows {
    let mut lines = text.lines().map(|line| line.split(','));
    let names: Vec<_> = lines.next().unwrap().map(str::to_owned).collect();
    let row = |cells| names.iter().cloned().zip(cells).collect();
    lines
        .map(|line| row(line.map(str::to_owned).collect::<Vec<_>>()))
        .collect()
}

/// Each service of a queue in the records is the start of one departure of the link of that queue.
#[test]
fn each_service_names_its_queue() {
    for (name, keys) in [
        ("FIFO", ""),
        ("SP", "priorities = [1, 2]\n"),
        ("DRR", "weights = [500, 700]\n"),
        ("WRR", "weights = [1, 2]\n"),
        ("WFQ", "weights = [1, 2]\n"),
    ] {
        let switch = format!("discipline = \"{name}\"\n{keys}drop = \"TailDrop\"\ncapacity = 3\n");
        let net = Net {
            seed: 11,
            topology: TREE,
            delay_ns: 500,
            switch: &switch,
        };
        let mut flows = Vec::new();
        for (a, b) in [(0, 6), (8, 14), (1, 7), (9, 15), (6, 1), (4, 6)] {
            flows.push(roce((a, b), 12_000, 0, "none"));
            flows.push(tcp((b, a), 9000, 100, "Reno", false));
        }
        let image = net.image(&flows);
        let run = check(&image, None);
        let records = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
        let fifo = fifo_transitions_csv(&run, &image).unwrap();
        let (text, column, kind) = match name {
            "FIFO" => (fifo.clone(), "payload", Some("schedule")),
            "SP" => (
                sp_transitions_csv(records, &image).unwrap(),
                "packet_id",
                Some("schedule"),
            ),
            "DRR" => (
                drr_transitions_csv(records).unwrap(),
                "selected_payload",
                None,
            ),
            "WRR" => (
                wrr_transitions_csv(records).unwrap(),
                "selected_payload",
                None,
            ),
            _ => (
                wfq_transitions_csv(records, &image).unwrap(),
                "payload",
                Some("select"),
            ),
        };
        let mut served = Vec::new();
        let mut kinds = std::collections::BTreeSet::new();
        for row in rows(&text) {
            let of = row.get("kind").cloned();
            kinds.extend(of.clone());
            if of.as_deref() != kind {
                continue;
            }
            let number = |name: &str| row[name].parse::<usize>().unwrap();
            let slot = image.nodes[number("node_id")].state_slot as usize;
            let queue = &image.switch_states[slot].queues[number("queue_id")];
            served.push((number(column) as u64, queue.egress_link.unwrap()));
        }
        let mut left: Vec<_> = run
            .departures
            .iter()
            .scan(BTreeMap::<PayloadId, usize>::new(), |hops, d| {
                let i = run
                    .observed_packets
                    .binary_search_by_key(&d.payload, |p| p.id);
                let links = route(&image, &run, &run.observed_packets[i.unwrap()]);
                let hop = hops.entry(d.payload).or_default();
                *hop += 1;
                Some((d.payload.0, links[*hop - 1]))
            })
            .filter(|(_, link)| {
                let node = image.links[link.0 as usize].source;
                image.nodes[node.0 as usize].kind == NodeKind::Switch
            })
            .collect();
        served.sort_unstable();
        left.sort_unstable();
        assert_eq!(served, left, "{name} has rows of {kinds:?}");
        // The rows of arrivals name the same queues.
        let queues: std::collections::BTreeSet<_> = rows(&fifo)
            .iter()
            .filter(|row| !row["time_ns"].is_empty() && !row["queue_id"].is_empty())
            .map(|row| (row["node_id"].clone(), row["queue_id"].clone()))
            .collect();
        assert!(queues.len() > image.switch_states.len(), "{queues:?}");
        assert!(
            !aqm_transitions_csv(
                &run.diagnostics.as_ref().unwrap().aqm_transitions,
                &run.observed_packets,
                image.seed
            )
            .unwrap()
            .is_empty()
        );
    }
}
