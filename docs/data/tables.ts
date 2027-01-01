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
};
