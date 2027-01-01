// The text of two pages, "Comparisons with other simulators" and "How we measured". generate.mjs writes them to content/docs.
import { CONFIG, output } from "./first-run";
import * as V from "./numbers";
import { AI_PANELS } from "./tables";

const SITE_URL = "https://days.sh";
const REPOS = {
  days: "https://github.com/iQua/days",
  nspy: "https://github.com/TL-System/ns.py",
};
/** The tag has the code of the experiments in the LeanGuard paper. */
const TAG = "leanguard-infocom27";

const { n0, span } = V;
const sec = (x: number | null) =>
  x === null ? "not run" : x >= 100 ? n0(Math.round(x)) : x.toFixed(2);
/** The first `words` columns hold words, the others numbers. */
const table = (head: string[], rows: (string | number)[][], words = 1) =>
  [head, head.map((_, i) => (i < words ? "---" : "---:")), ...rows]
    .map((r) => `| ${r.join(" | ")} |`)
    .join("\n");
const cap = (s: string) => s[0].toUpperCase() + s.slice(1);
const by = (group: string, ...sims: string[]) =>
  V.rows.filter(
    (r) => r.group === group && (!sims.length || sims.includes(r.sim)),
  );
const get = (sim: string, part: string) =>
  V.rows.find((r) => r.sim === sim && r.traffic.includes(part)) as V.Row;
const time = (x: number | null) => (x === null ? "not run" : `${sec(x)} s`);
const percent = (s: string) => s.replace(/(\d)%/g, "$1 %");
const times = (x: number) => V.three(x);
const x = V.exactness;
const g = V.leanguard;
const it = V.iteration;
const c = V.cluster;
const ring = get("htsim", "one ring");
const incast = get("HPCC simulator", "64 senders");
const layer = get("HPCC simulator", "layers");
const whole = get("HPCC simulator", "the whole iteration");
const f = Object.fromEntries(V.fidelity.map((r) => [r.metric, r]));
const factors = g.tlc.map((t) => t.tlcMs / t.leanguardMs);
const active = [...new Set(V.width.map((w) => w.active))];
const wide = (d: string, a: number) =>
  (
    V.width.find((w) => w.device === d && w.active === a) as { speedup: number }
  ).speedup.toFixed(2);
const under = (load: number) => {
  const d = x.delivered.find((r) => r.load === load) as (typeof x.delivered)[0];
  return `${(((d.ns3 - d.days) / d.ns3) * 100).toFixed(2)} %`;
};
const wholeRange = (sim: string) =>
  V.range(V.of(sim, (r) => r.group === "general").map(V.wholeFactor));
/** Days against the faster one of the two parallel simulators. */
const general = [...new Set(by("general").map((r) => r.traffic))].map(
  (traffic) => {
    const of = (sim: string) =>
      by("general", sim).find((r) => r.traffic === traffic);
    const [mpi, unison] = [of("ns-3, parallel"), of("Unison")] as V.Row[];
    return {
      traffic,
      row: mpi,
      other: ["ns-3", "OMNeT++"].map((sim) => of(sim)?.other ?? null),
      parallel: [mpi.other, unison.other],
      factor: Math.min(V.factor(mpi), V.factor(unison)),
    };
  },
);
const generalFactors = general.map((r) => r.factor);
const figure = (name: string, height: number, alt: string) => `<Figure
  src="/figures/${name}.svg"
  height={${height}}
  alt="${alt}"
/>`;
const s1 = (v: number | null) => (v === null ? "not run" : `${times(v)} s`);
const list = (words: string[]) =>
  words.length < 2
    ? words.join()
    : `${words.slice(0, -1).join(", ")} and ${words[words.length - 1]}`;
const aiRange = (name: keyof typeof AI_PANELS) =>
  V.range(AI_PANELS[name].flat().map(V.factor));
/** What a figure of AI workloads shows: for each, the two times of Days and that of the other simulator. */
const aiAlt = (name: keyof typeof AI_PANELS) =>
  AI_PANELS[name]
    .flat()
    .map(
      (r) =>
        `${r.sim}, ${r.traffic.replaceAll(", ", " ")}: ${s1(r.other)}, multicore ${s1(r.cpu)}, CUDA ${s1(r.gpu)}`,
    )
    .join(". ");
const udp = [1, 10, 30, 60].map(
  (load) =>
    general.find(
      (r) => r.traffic === `UDP, ${load}% load`,
    ) as (typeof general)[0],
);
const tcp = general.filter((r) => r.traffic.startsWith("TCP"));
const over = (r: (typeof general)[0], engine: number) =>
  times(Math.min(...r.parallel) / engine);
const hours = (v: number) => (v / 3600).toFixed(1);
const gedes = [1, 10, 30, 60].map((load) => get("GeDES", `UDP, ${load}% load`));
const gedesTcp = get("GeDES", "TCP Reno");
const multiverse = get("Multiverse", "");

const NOTE =
  "{/* This page is generated: its text is in docs/data/pages.ts, its numbers are in docs/data/numbers.json. Write it with `bun run numbers` in docs. */}";

export const results = `---
title: Comparisons with other simulators
description: How long Days and ten other simulators need for the same traffic, and the cases in which Days is slower.
---

${NOTE}

We compared Days with ns-3 on one thread and in parallel, Unison, OMNeT++, GeDES, htsim, SimAI, ASTRA-sim, Multiverse, and the simulator that the authors of HPCC published, called HPCC simulator here. In each of the ${V.rows.length} comparisons, both programs ran the same traffic on the same computer. In one of them, [the longest](#one-training-iteration-of-2048-gpus), they get it in different forms. The fastest engine of Days was always faster, by a factor between ${times(Math.min(...V.rows.map(V.factor)))} and ${times(Math.max(...V.rows.map(V.factor)))}. The smallest factor is that of a small scenario with 64 senders, the largest that of OMNeT++, which uses one thread.

All times are medians. [How we measured](/docs/speed/method) has the versions, the settings and the conditions.

## General traffic

A fat tree with ${n0(8192)} hosts carries UDP at four loads, or TCP with one flow for each host. The computer has an ${V.machines.E.replace(" (24 cores), ", " with 24 cores and an ")}. ns-3 and OMNeT++ use one thread. Parallel ns-3 ran with 32 processes and Unison with 24 to 48 threads, so these two are the ones to compare with our multicore engine.

The first figure is for UDP. On all time axes with 1, 10 and 100, each number is ten times the one below it. The boxes say how many times as fast an engine of Days is as the faster one of parallel ns-3 and Unison:

${figure(
  "results-udp",
  560,
  `Time of the simulation against the load, on a logarithmic axis, for six programs. OMNeT++ is at the top, followed by ns-3 with one thread, then parallel ns-3 and Unison close together, then the multicore engine of Days, and the CUDA engine at the bottom at every load. Against the faster one of parallel ns-3 and Unison, the multicore engine is ${list(udp.map((r) => over(r, r.row.cpu as number)))} times as fast at 1, 10, 30 and 60 % load, and the CUDA engine ${list(udp.map((r) => over(r, r.row.gpu as number)))} times.`,
)}

With TCP, the boxes also have the time. The factor is over the same two programs. We did not run DCTCP with our CUDA engine:

${figure(
  "results-tcp",
  620,
  tcp
    .map(
      (r) =>
        `${r.traffic.replace(", 8,192 flows", "")}: ns-3 ${s1(r.other[0])}, parallel ns-3 ${s1(r.parallel[0])}, Unison ${s1(r.parallel[1])}, Days with the multicore engine ${s1(r.row.cpu)}, which is ${over(r, r.row.cpu as number)} times as fast as the faster one of parallel ns-3 and Unison, and with the CUDA engine ${r.row.gpu === null ? "not run" : `${s1(r.row.gpu)}, ${over(r, r.row.gpu)} times as fast`}.`,
    )
    .join(" "),
)}

The fastest engine of Days is ${times(Math.min(...generalFactors))} to ${times(Math.max(...generalFactors))} times as fast as the faster one of parallel ns-3 and Unison.

<details>
<summary>The numbers</summary>

The columns show the time of the simulation in seconds. OMNeT++ was not run with TCP.

${table(
  [
    "Traffic",
    "ns-3",
    "OMNeT++",
    "ns-3, parallel",
    "Unison",
    "Days, `multicore`",
    "Days, `cuda`",
  ],
  general.map((r) => [
    percent(r.traffic.replace(", 8,192 flows", "")),
    ...r.other.map(sec),
    ...r.parallel.map(sec),
    sec(r.row.cpu),
    sec(r.row.gpu),
  ]),
)}

</details>

## AI workloads

Each workload comes from the other simulator: its own example, or an input that it reads. Days runs a scenario with the same messages. The computer has two Intel Xeon Silver 4210R and an NVIDIA RTX A4500. Days uses ${V.daysThreads.D} threads or one GPU. The time is that of the whole program, from its start to its end. The box stands above the faster engine of Days, and says how many times as fast this engine is as the other simulator.

These are the workloads of htsim and ASTRA-sim, and those with TCP:

${figure("results-ai-htsim", 800, `Three bars for each workload, on a logarithmic axis. ${aiAlt("results-ai-htsim")}. The faster engine of Days is ${aiRange("results-ai-htsim")} times as fast as the other simulator.`)}

These are the workloads of SimAI and of the HPCC simulator for up to 128 GPUs:

${figure("results-ai-simai", 1120, `Three bars for each workload, on a logarithmic axis. ${aiAlt("results-ai-simai")}. The faster engine of Days is ${aiRange("results-ai-simai")} times as fast as the other simulator.`)}

Up to 128 GPUs, the faster engine of Days is always \`multicore\`. From ${n0(1024)} GPUs on, it is \`cuda\`:

${figure("results-ai-large", 460, `Three bars for each workload, on a logarithmic axis. ${aiAlt("results-ai-large")}. The faster engine of Days is ${aiRange("results-ai-large")} times as fast as the other simulator.`)}

"One of ${c.layers} layers" is the network traffic of one layer of the iteration in the next section. Days needs ${span(layer.gpu as number)}, and the HPCC simulator ${span(layer.other)}. Of this time, it uses ${Math.round(c.hpccSetup / 60)} minutes to prepare the run.

<details>
<summary>The numbers</summary>

The times are in seconds. Where no number of threads is given, the simulator uses one. The factor is that of the faster engine of Days.

${table(
  ["Simulator", "Workload", "Its time", "`multicore`", "`cuda`", "Factor"],
  by("ai")
    .filter((r) => r !== whole)
    .map((r) => [
      `${r.sim}${r.sim === "ns-3" || / one /.test(` ${r.setting} `) === false ? `, ${r.setting}` : ""}`,
      cap(r.traffic),
      sec(r.other),
      sec(r.cpu),
      sec(r.gpu),
      times(V.factor(r)),
    ]),
  2,
)}

</details>

## One training iteration of ${n0(it.gpus)} GPUs

A mixture-of-experts model in the style of Qwen3-30B-A3B is trained on ${n0(c.gpus)} GPUs in ${c.servers} servers. One iteration has ${n0(it.events)} events. The packets between the servers are simulated one by one. For the messages within a server, a delay is computed.

The upper part of the figure compares Days with the HPCC simulator on the server with three RTX A4500, and the boxes have the time of the whole program and the factor over the HPCC simulator. The lower part has our runs on two computers. Both axes begin at 0 and have equal steps:

${figure(
  "results-iteration",
  860,
  `Upper part, in hours: the HPCC simulator with one thread ${hours(whole.other)}, the multicore engine of Days with 20 threads ${hours(whole.cpu as number)}, which is ${times(whole.other / (whole.cpu as number))} times as fast, and the CUDA engine with three GPUs ${hours(whole.gpu as number)}, which is ${times(whole.other / (whole.gpu as number))} times as fast. Lower part, in minutes for the whole program, with the simulation as the larger part of each bar: ${it.runs.map((r) => `${r.machine.replace(/^One /, "").replace(/^server/, "server")}, ${r.engine}: ${(r.process / 60).toFixed(0)}`).join("; ")}.`,
)}

The HPCC simulator ran the same iteration on the server with the three RTX A4500. It uses one thread. Its run took ${span(whole.other)}, and ${Math.round(c.whole.setup / 60)} minutes of this were its preparation. It sent ${n0(c.whole.flows)} messages between servers in ${n0(c.packets)} data packets, and dropped none. For the whole program, Days was ${times(whole.other / (whole.gpu as number))} times as fast with three GPUs and ${times(whole.other / (whole.cpu as number))} times as fast with 20 threads.

The two programs do not get the same input here. The HPCC simulator gets a list of all messages with fixed start times, which a run of Days recorded. Days reads the iteration itself, and also has to compute when each message can start. Days cannot run this list on that server, because it would need more memory than the server has.

Each run was made once, and all four results of Days are equal.

<details>
<summary>The numbers</summary>

${table(
  ["Computer", "Engine", "Simulation", "Whole program"],
  it.runs.map((r) => [
    r.machine.replace(/^One /, "").replace(/^server/, "Server"),
    r.engine.replace("CUDA", "`cuda`").replace("Multicore", "`multicore`"),
    `${(r.run / 60).toFixed(0)} min`,
    `${(r.process / 60).toFixed(0)} min`,
  ]),
  2,
)}

</details>

## Other simulators on GPUs

GeDES runs on a GPU, as our CUDA engine does. It divides time into slots of 1 µs. So Days gains most where many slots are empty, and [little where all are full](/docs/speed/why#rounds-go-where-the-events-are). The computer has an ${V.machines.A.replace(", ", " and an ")}, and the time is that of the simulation loop. The boxes have the factor over the other simulator, and in the lower part also the time:

${figure(
  "results-gpu",
  800,
  `Two logarithmic plots. Upper part: with UDP on 8,192 hosts at 1, 10, 30 and 60 % load, GeDES needs ${list(gedes.map((r) => r.other.toFixed(2)))} s and the CUDA engine of Days ${list(gedes.map((r) => (r.gpu as number).toFixed(2)))} s, which is ${list(gedes.map((r) => times(V.factor(r))))} times as fast. Lower part: for the first phase with TCP Reno, GeDES needs ${time(gedesTcp.other)} and Days ${time(gedesTcp.gpu)}. For a ring with 686 flows, Multiverse needs ${time(multiverse.other)} and Days ${time(multiverse.gpu)}.`,
)}

For TCP, we compare only the time until the network is idle for the first time. After it, the flows wait for timeouts of one second. GeDES goes through every slot of this time, and a complete run takes it ${n0(Math.round(V.idle.gedesAll))} s. Days needs ${V.idle.daysAll.toFixed(2)} s for all of it.

Multiverse simulates AI networks on a GPU. We ran the ring of its own example with 686 flows on the RTX A4500. Its time leaves out its setup and its first step, and ours includes the setup of CUDA.

<details>
<summary>The numbers</summary>

${table(
  ["Traffic", "Other simulator", "Its time", "Days, `cuda`", "Factor"],
  by("gpu").map((r) => [
    percent(cap(r.traffic)),
    r.sim,
    time(r.other),
    time(r.gpu),
    times(V.factor(r)),
  ]),
  2,
)}

</details>

## Where Days is slower

The fastest engine of Days won every comparison, but a single engine did not. A GPU needs many hosts and ports that have something to do at the same time. In two comparisons, our CUDA engine was slower than the other simulator, and our multicore engine was the fastest: one ring of 16 GPUs, and 64 senders with one receiver. They are the upper part of the figure, with times of the whole program.

The lower part compares our own engines, each GPU with the multicore engine on the same computer. Below the dashed line, the GPU is slower. The lines only connect the three inputs that we measured:

${figure(
  "results-slower",
  860,
  `Upper part, on an axis with equal steps. One ring of 16 GPUs: htsim ${time(ring.other)}, multicore engine ${time(ring.cpu)}, CUDA engine ${time(ring.gpu)}. 64 senders to one receiver: HPCC simulator ${time(incast.other)}, multicore engine ${time(incast.cpu)}, CUDA engine ${time(incast.gpu)}. Lower part, the speed of a GPU as a multiple of the multicore engine, with ${list(active.map(n0))} hosts and ports that have events in a round: ${["RTX 4000 Ada", "GB10", "Metal"].map((d) => `${d === "Metal" ? "M5 Max" : d} ${list(active.map((a) => wide(d, a)))}`).join("; ")}.`,
)}

The number of busy hosts and ports is not the only thing that counts. With TCP Reno on ${n0(8192)} hosts, the GPU of the M5 Max needs ${V.metalTcp.metal.toFixed(2)} s and its CPU ${V.metalTcp.cpu.toFixed(2)} s. If you are not sure, [try both](/docs/run/engine#what-decides).

<details>
<summary>The numbers</summary>

A number below 1 means that the GPU is slower.

${table(
  ["Hosts and ports with events in a round", "RTX 4000 Ada", "GB10", "M5 Max"],
  active.map((a) => [
    n0(a),
    wide("RTX 4000 Ada", a),
    wide("GB10", a),
    wide("Metal", a),
  ]),
)}

</details>
`;

export const method = `---
title: How we measured
description: The conditions of the comparisons, the computers, the versions and build options, whether the simulators compute the same, and how to repeat a run.
---

${NOTE}

Two programs can only be compared if both do the same work under the same conditions. The rules and settings below hold for all times on [Comparisons with other simulators](/docs/speed/results) and on the [website](${SITE_URL}/speed). The numbers are also in CSV files: ${["comparisons", "iteration", "which-engine", "threads", "link-delay", "exact-runs", "one-slot", "same-traffic", "delivered", "nspy", "leanguard-tlc"].map((name) => `[${name}](${SITE_URL}/data/${name}.csv)`).join(", ")}.

## The rules

- **The same computer.** Both programs of a comparison ran on one computer, and we made sure that no other program kept it busy. We never compare times of two computers.
- **The same part of the program.** For general traffic, the time is that of the simulation, without reading the scenario and writing the result. For AI workloads, it is that of the whole program. If we took the whole program for general traffic too, the factor over parallel ns-3 would be ${wholeRange("ns-3, parallel")}, and over Unison ${wholeRange("Unison")}.
- **The same traffic.** For general traffic, all simulators send the same flows over the same paths and links. For AI workloads, the messages are the same.
- **The best setting of each.** We tried several numbers of threads for ns-3, Unison and SimAI and took the fastest. For DCTCP, we tried only 24 threads for Unison. Days ran with 24 and 48 threads on the Threadripper, and 48 were always faster.
- **Different hardware.** Most simulators run only on a CPU, and our fastest engine is often the GPU of the same computer. So for these simulators we always show our multicore engine too.
- **The median.** The other simulators ran 1 to ${Math.max(...V.rows.map((r) => r.n))} times. Those with one run took many minutes or hours. Days ran ${V.dates.daysRuns} times, and once for the two longest comparisons.
- **No recording.** Days ran without \`--observe full\`. Neither the time of the simulation nor that of the whole program contains the calculation of the [fingerprint](/docs/run/results#the-fingerprint).

Days ran on ${V.dates.days}, at revision \`${V.revision}\`, and on three GPUs at revision \`${V.revisionThreeGpus}\`. A later revision, \`${V.revisionResults}\`, corrects some rules of protocols. We compared the times of the two in ${V.dates.corrected.comparisons} pairs of scenarios and engines. Where they differ by more than the spread of the runs, the corrected program is at most ${V.dates.corrected.slowerPercent} % slower. The other simulators ran ${V.dates.others}.

## Computers

${table(
  ["Used for", "Processor", "GPU", "Threads of Days"],
  [
    [
      "General traffic",
      "AMD Threadripper PRO 5965WX, 24 cores",
      "RTX 4000 Ada",
      `${V.daysThreads.E[1]}`,
    ],
    [
      "AI workloads, Multiverse",
      "Two Intel Xeon Silver 4210R, 20 cores together",
      "RTX A4500, up to three",
      `${V.daysThreads.D}, and 20 for the iteration of ${n0(it.gpus)} GPUs`,
    ],
    ["GeDES", "Intel Core i7-13700K", "RTX 4090", "not used"],
    [
      "The iteration, engines compared",
      "NVIDIA GB10, 20 cores",
      "that of the GB10",
      "20",
    ],
    ["Engines compared", "Apple M5 Max, 18 cores", "that of the M5 Max", "18"],
  ],
  4,
)}

The threads of Days were tied to cores, except those on the GB10, where this was so only for the iteration, and on the M5 Max. The other simulators placed their threads themselves.

## Versions and build options

${table(
  ["Program", "Version", "Build"],
  [
    [
      "Days",
      `\`${V.revision}\``,
      "Release with `--features cuda`, Rust 1.100.1, CUDA 13",
    ],
    [
      "ns-3",
      "3.46.1",
      "Release, `-O3`, without assertions and logging. For parallel ns-3, with MPI",
    ],
    ["Unison", "3.46.1, `d3b620b`", "As ns-3"],
    ["OMNeT++", "6.5.0 with INET 4.7.0", "Release, `-O3`"],
    ["GeDES", "`1376c63`", "Release"],
    ["SimAI", "`f5efb5a`", "`-O3`, for the processor of the computer"],
    ["htsim", "`841d9e7`", "`-O3` for the library, `-O2` for the program"],
    ["HPCC simulator", "`9f4be2a`", "Release, `-O3`"],
    ["Multiverse", "`2c3d5f8`", "900 steps, which cover every flow"],
    ["ASTRA-sim", "`518bd51` with ns-3", "Release, `-O3`"],
  ],
  3,
)}

On the Threadripper, ns-3 and Unison were tuned for the processor for TCP and not for UDP.

We had to change three programs to run the same traffic. In INET, we changed two places, so that packets have the same size and simultaneous events the same order as in ns-3. To GeDES, we added UDP traffic with a given load, TCP Reno, the same paths, and counters. htsim got a fixed random seed for RoCE.

## Do the simulators compute the same?

### General traffic

With UDP on ${n0(8192)} hosts, all should deliver the same number of packets:

${table(
  ["Load", "ns-3, OMNeT++, parallel ns-3", "Unison", "Days"],
  x.delivered.map((d) => [`${d.load} %`, n0(d.ns3), n0(d.unison), n0(d.days)]),
)}

Days counts whole nanoseconds. A packet of 1,540 bytes takes ${x.packetNs.days} ns at 100 Gbit/s, where the others compute ${x.packetNs.exact} ns. So it delivers ${under(30)} fewer packets at 30 % load and ${under(60)} fewer at 60 %. When we computed the same traffic with ${x.packetNs.exact} ns, the totals were those of ns-3. Unison orders simultaneous events in its own way. In parallel ns-3, the arrivals at the hosts differ from run to run, although the total is the same.

### GeDES

For TCP, we gave Days and GeDES the same flows, paths and queue sizes. The results differ:

${table(
  ["", "Days", "GeDES"],
  [
    ["Packets dropped", n0(f["All drops"].days), n0(f["All drops"].gedes)],
    [
      "Acknowledgments among them",
      n0(f["ACK losses"].days),
      n0(f["ACK losses"].gedes),
    ],
    ["Timeouts", n0(f["RTO fires"].days), n0(f["RTO fires"].gedes)],
    [
      "End of the last flow",
      `${n0(Math.round(f["Completion instant"].days / 1e6))} ms`,
      `${n0(Math.round(f["Completion instant"].gedes / 1e6))} ms`,
    ],
  ],
)}

GeDES takes all packets that arrive at a queue within a slot of 1 µs together, one input port after another. It decides which of them to drop, and only then sorts the rest by time. We recorded all ${x.replay.batches} cases in which a queue dropped a packet, and decided again in the order of time. Of the ${x.replay.lost} acknowledgments that GeDES dropped, ${x.replay.kept} then stay. This explains the lost acknowledgments. We do not know whether it also explains the timeouts, because we did not run GeDES again with the other order.

### AI workloads

Here the models differ in more points, such as the size of the headers, a fixed delay before each message, and the choice of paths. The figure shows how much earlier a workload ends in Days, in simulated time. "Iteration" is a training iteration. Where no number of GPUs is given, the workload has 128, or 16 in each ring:

${figure(
  "method-finish",
  660,
  `One line for each workload, on an axis from 0 to 10 %. ${by("ai")
    .filter((r) => r.finish !== undefined)
    .map(
      (r) =>
        `${r.sim}, ${r.traffic.replaceAll(", ", " ")}: ${(-(r.finish as number)).toFixed(2)} %`,
    )
    .join("; ")}.`,
)}

With TCP, the difference is the largest. With the HPCC simulator, it is at most 0.03 %.

<details>
<summary>The numbers</summary>

${table(
  ["Simulator", "Workload", "Days ends earlier by"],
  by("ai")
    .filter((r) => r.finish !== undefined)
    .map((r) => [
      r.sim,
      cap(r.traffic),
      `${(-(r.finish as number)).toFixed(2)} %`,
    ]),
  2,
)}

</details>

For the iteration of ${n0(it.gpus)} GPUs, the time from the first start to the last completion is ${n0(c.whole.endUs.hpcc)} µs in the HPCC simulator and ${n0(c.whole.endUs.days)} µs in Days. This alone says little, because the start times are given. The time that each message takes says more. In Days, it is ${c.whole.medianRatio} times that of the HPCC simulator in the median, and for ${c.whole.within5Percent} % of the messages the difference is at most 5 %.

For the other workloads that are missing here, we did not compare the end. SimAI gave two different ends for one iteration of a mixture-of-experts model on ${x.simai.gpus} GPUs, ${x.simai.endUs.map(n0).join(" and ")} µs, both with one thread. We do not know the cause. In Multiverse, the flows end about ${V.multiverse.earlierUs} µs earlier than in Days, probably because it leaves out the time to send acknowledgments.

## One scenario on every engine

TCP Reno with ${n0(8192)} flows on ${n0(8192)} hosts ran on every engine: the serial engine, the multicore engine with ${x.run.threads.slice(0, -1).join(", ")} and ${x.run.threads.at(-1)} threads, the CUDA engine on ${x.run.gpus
  .slice(0, 3)
  .map(
    (gpu, i) =>
      `${i === 2 ? "and " : ""}${gpu.startsWith("RTX") ? "an" : "a"} ${gpu}`,
  )
  .join(
    ", ",
  )}, and the Metal engine on an ${x.run.gpus[3]}. Every run returned the same ${n0(x.run.bytes)} bytes, with the fingerprint \`${x.run.fingerprint}\`. This was at revision \`${V.revisionResults}\`, up to a simulated time of 4 s. The file in the repository stops at 3 s, when the network has long been idle, so its result is the same. To repeat it:

\`\`\`sh
cargo run --release --bin days -- \\
  ${x.run.scenario} \\
  --engine multicore
\`\`\`

## LeanGuard and TLC

A TCP certificate of ${n0(g.big.rows)} rows took ${(g.big.ms / 1000).toFixed(1)} s. For the comparison with TLC, the model checker of TLA+, we wrote the same rules in TLA+. The time of TLC contains writing its input from the certificate. On ${g.tlc.length} certificates that both finish, LeanGuard is ${Math.round(factors[0])} to ${Math.round(factors[factors.length - 1])} times as fast, with a median of ${Math.round(factors[(factors.length - 1) / 2])}. TLC finished ${g.large.finished} of ${g.large.tried} certificates with 100,000 rows or more, within ${g.large.limitSeconds} s and 8 GB of memory. TLC is made for other tasks and can do much more than follow a certificate.

These are medians of five runs of the whole checker on an M5 Max with 128 GB, on December 29, 2026, with TLA+ 1.7.4 and TLC 2.19. The code is that of the tag [\`${TAG}\`](${REPOS.days}/tree/${TAG}), and the rules in TLA+ are in [pull request 120](${REPOS.days}/pull/120).

## ns.py and ns-3

[ns.py](${REPOS.nspy}) takes about twice as long as ns-3 with one thread. The boxes say how many times the time of ns-3 it needs:

${figure(
  "method-nspy",
  440,
  `Two bars for each of four scenarios. ${V.nspy.rows.map((r) => `${r.traffic} on ${r.hosts} hosts: ns-3 ${r.ns3.toFixed(2)} s, ns.py ${r.nspy.toFixed(2)} s, ${times(r.nspy / r.ns3)} times as long`).join(". ")}.`,
)}

<details>
<summary>The numbers</summary>

${table(
  ["Hosts", "Traffic", "ns-3", "ns.py", "Factor"],
  V.nspy.rows.map((r) => [
    r.hosts,
    r.traffic,
    `${r.ns3.toFixed(2)} s`,
    `${r.nspy.toFixed(2)} s`,
    (r.nspy / r.ns3).toFixed(1),
  ]),
  2,
)}

</details>

The times are from the README of ns.py ${V.nspy.version}. They were measured on one core of a virtual machine, with ns.py ${V.nspy.timedVersion}, ns-3.46.1 and Python 3.15, as medians of 10 to 12 runs. Do not compare them with the times of Days, which come from other computers.

The files of ns.py ${V.nspy.version} are equal to those of Days. The release is commit [\`${V.nspy.revision.slice(0, 7)}\`](${REPOS.nspy}/commit/${V.nspy.revision}).

## Repeat a run

This small scenario runs in a moment:

\`\`\`sh
cargo run --release --bin days -- \\
  ${CONFIG} \\
  --engine serial
\`\`\`

It prints, among other lines:

\`\`\`text
${output}
\`\`\`

The scenarios with UDP are in the repository too. This is the one with 1 % load, on the CPU and on an NVIDIA GPU:

\`\`\`sh
cargo run --release --bin days -- \\
  configs/benchmarks/evaluation/cbr_k32_load_01.toml \\
  --engine multicore
cargo run --release --features cuda --bin days -- \\
  configs/benchmarks/evaluation/cbr_k32_load_01.toml \\
  --engine cuda
\`\`\`

For our runs with 48 threads, we added \`--workers 48 --pin-workers=always\` to the first command. The other loads are in the files that end with \`_10\`, \`_30\` and \`_60\`, and need more memory. The field \`run_ns\` in the line \`record=days_result\` is the time of the simulation.
`;
