// The tables behind the plots of measured times. generate.mjs writes them to figures/data, and figures/plots.R draws them.
import * as V from "./numbers";

type Cell = string | number | null;
const quote = (v: Cell) => {
  const s = v === null ? "" : String(v);
  return /[",]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
};
const table = (head: string[], rows: Cell[][]) =>
  `${[head, ...rows].map((r) => r.map(quote).join(",")).join("\n")}\n`;

const OTHERS = ["OMNeT++", "ns-3", "ns-3, parallel", "Unison"];
/**
 * One line for each program. The factor is that of an engine of Days over the faster one of parallel ns-3 and Unison,
 * which also use all cores.
 */
const general = (traffic: string) => {
  const of = (sim: string) =>
    V.rows.find(
      (r) => r.group === "general" && r.sim === sim && r.traffic === traffic,
    );
  const time = (sim: string) => of(sim)?.other ?? null;
  const best = Math.min(
    time("ns-3, parallel") as number,
    time("Unison") as number,
  );
  const { cpu, gpu } = of("Unison") as V.Row;
  const over = (x: number | null) =>
    x === null ? null : (best / x).toFixed(3);
  return [
    ...OTHERS.filter((sim) => of(sim)).map((sim) => [
      sim,
      "other",
      time(sim),
      null,
    ]),
    ["Days, multicore", "cpu", cpu, over(cpu)],
    ["Days, CUDA", "gpu", gpu, over(gpu)],
  ] as Cell[][];
};

const row = (sim: string, part: string) =>
  V.rows.find((r) => r.sim === sim && r.traffic.includes(part)) as V.Row;
const factor = (other: number, x: number | null) =>
  x === null ? null : (other / x).toFixed(3);

/** Three bars for each workload. Only the faster engine has a factor, over the other simulator. */
const AI = ["panel", "sim", "setting", "workload", "role", "seconds", "factor"];
const workloads = (panels: V.Row[][]) =>
  table(
    AI,
    panels.flatMap((rows, i) =>
      rows.flatMap((r) => {
        const head = [
          i + 1,
          r.sim.replace(" with ns-3", ""),
          r.setting,
          r.traffic,
        ];
        const gpu = V.usesGpu(r);
        return [
          [...head, "other", r.other, null],
          [...head, "cpu", r.cpu, gpu ? null : factor(r.other, r.cpu)],
          [...head, "gpu", r.gpu, gpu ? factor(r.other, r.gpu) : null],
        ];
      }),
    ),
  );
const ai = (sim: string, test: (r: V.Row) => boolean = () => true) =>
  V.of(sim, (r) => r.group === "ai" && test(r));
const large = (r: V.Row) => /1,024|2,048/.test(r.traffic);
const whole = row("HPCC simulator", "the whole iteration");
const layer = row("HPCC simulator", "one of");
/** The rows of the three figures of AI workloads, panel by panel. The whole iteration has a figure of its own. */
export const AI_PANELS = {
  "results-ai-htsim": [
    [...ai("htsim"), ...ai("ASTRA-sim with ns-3")],
    [...ai("Unison"), ...ai("ns-3, parallel"), ...ai("ns-3")],
  ],
  "results-ai-simai": [
    ai("SimAI", (r) => !large(r)),
    ai("HPCC simulator", (r) => r.traffic.startsWith("DCQCN") && !large(r)),
    ai("HPCC simulator", (r) => r.traffic.startsWith("HPCC")),
  ],
  "results-ai-large": [[...ai("SimAI", large), layer]],
};

const it = V.iteration;
const multiverse = row("Multiverse", "");
const gedesTcp = row("GeDES", "TCP Reno");
const slower = [row("htsim", "one ring"), row("HPCC simulator", "64 senders")];

export const tables: Record<string, string> = {
  "results-udp": table(
    ["load", "program", "role", "seconds", "factor"],
    [1, 10, 30, 60].flatMap((load) =>
      general(`UDP, ${load}% load`).map((r) => [load, ...r]),
    ),
  ),
  "results-tcp": table(
    ["traffic", "program", "role", "seconds", "factor"],
    ["TCP Reno, 8,192 flows", "TCP DCTCP, 8,192 flows"].flatMap((traffic) =>
      general(traffic).map((r) => [traffic, ...r]),
    ),
  ),
  ...Object.fromEntries(
    Object.entries(AI_PANELS).map(([name, panels]) => [
      name,
      workloads(panels),
    ]),
  ),
  "results-iteration": table(
    ["panel", "computer", "engine", "role", "simulation", "process", "factor"],
    [
      ["compare", "", "HPCC simulator", "other", null, whole.other, null],
      [
        "compare",
        "",
        "Days, multicore",
        "cpu",
        null,
        whole.cpu,
        factor(whole.other, whole.cpu),
      ],
      [
        "compare",
        "",
        "Days, CUDA",
        "gpu",
        null,
        whole.gpu,
        factor(whole.other, whole.gpu),
      ],
      ...it.runs.map((r) => [
        "runs",
        r.machine,
        r.engine,
        r.engine.startsWith("CUDA") ? "gpu" : "cpu",
        r.run,
        r.process,
        null,
      ]),
    ],
  ),
  "results-gpu": table(
    ["panel", "traffic", "program", "role", "seconds", "factor"],
    [
      ...[1, 10, 30, 60].flatMap((load) => {
        const r = row("GeDES", `UDP, ${load}% load`);
        return [
          ["udp", load, "GeDES", "other", r.other, null],
          ["udp", load, "Days, CUDA", "gpu", r.gpu, factor(r.other, r.gpu)],
        ];
      }),
      ...[gedesTcp, multiverse].flatMap((r) => [
        ["bars", r.traffic, r.sim, "other", r.other, null],
        ["bars", r.traffic, "Days, CUDA", "gpu", r.gpu, factor(r.other, r.gpu)],
      ]),
    ],
  ),
  "results-slower": table(
    ["panel", "case", "role", "x", "value"],
    [
      ...slower.flatMap((r) =>
        (["other", "cpu", "gpu"] as const).map((k) => [
          "cases",
          r.sim,
          k,
          null,
          r[k],
        ]),
      ),
      ...V.width.map((w) => [
        "width",
        w.device === "Metal" ? "M5 Max" : w.device,
        "gpu",
        w.active,
        w.speedup,
      ]),
    ],
  ),
  speedups: table(
    ["sim", "group", "role", "factor"],
    V.rows.map((r) => [
      r.sim,
      r.group,
      V.usesGpu(r) ? "gpu" : "cpu",
      V.factor(r).toFixed(3),
    ]),
  ),
  /** The line of the formula on speed/why and run/engine: the time of a round against its events. */
  "gpu-round": table(
    ["events", "fixed", "us"],
    [0, 3000, 100_000, 200_000].map((n) => [
      n,
      (V.cost.perRoundMs * 1000).toFixed(2),
      (V.cost.perRoundMs * 1000 + (V.cost.perEventNs * n) / 1000).toFixed(2),
    ]),
  ),
  "why-delay": table(
    ["us", "program", "role", "seconds"],
    V.delay.flatMap((d) => [
      [d.us, "GeDES", "other", d.gedes],
      [d.us, "Days, CUDA", "gpu", d.days],
    ]),
  ),
  "why-threads": table(
    ["threads", "seconds"],
    V.threads.map((t) => [t.threads, t.seconds]),
  ),
  "method-finish": table(
    ["sim", "workload", "percent"],
    V.rows
      .filter((r) => r.group === "ai" && r.finish !== undefined)
      .map((r) => [
        r.sim.replace(" with ns-3", ""),
        r.traffic,
        (-(r.finish as number)).toFixed(3),
      ]),
  ),
  "method-nspy": table(
    ["hosts", "traffic", "program", "role", "seconds"],
    V.nspy.rows.flatMap((r) => [
      [r.hosts, r.traffic, "ns-3", "other", r.ns3],
      [r.hosts, r.traffic, "ns.py", "rest", r.nspy],
    ]),
  ),
};
