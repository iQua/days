// All measured numbers of the documentation and of the website days.sh come from numbers.json. This file only computes
// with them and formats them.
import data from "./numbers.json";

export type Row = {
  sim: string;
  setting: string;
  group: string;
  traffic: string;
  machine: string;
  clock: string;
  other: number;
  cpu: number | null;
  gpu: number | null;
  /** Times of the whole process, where `clock` is not the whole process already. */
  wall?: { other: number; cpu: number | null; gpu: number | null };
  /** Finish time of the workload in Days against the other simulator, in percent. */
  finish?: number;
  /** false: the comparison is not in the chart on the start page of the website. */
  chart?: boolean;
  n: number;
  source: string;
};
export const rows = data.comparisons as Row[];
export const {
  cluster,
  cost,
  dates,
  daysThreads,
  delay,
  exactness,
  fidelity,
  idle,
  iteration,
  leanguard,
  metalTcp,
  multiverse,
  nspy,
  proofs,
  revision,
  revisionResults,
  revisionThreeGpus,
  threads,
  width,
} = data;
export const machines: Record<string, string> = data.machines;

export const n0 = (x: number) => x.toLocaleString("en-US");
/** Three significant digits. */
export const three = (x: number) =>
  x >= 100 ? n0(Math.round(x)) : x >= 10 ? x.toFixed(1) : x.toFixed(2);
export const span = (s: number) => {
  if (s < 100) return `${three(s)} s`;
  if (s < 600)
    return `${Math.floor(Math.round(s) / 60)} min ${Math.round(s) % 60} s`;
  const m = Math.round(s / 60);
  return m < 60 ? `${m} min` : `${Math.floor(m / 60)} h ${m % 60} min`;
};

const least = (...x: (number | null)[]) =>
  Math.min(...x.filter((v): v is number => v !== null));
/** How many times faster the fastest engine of Days is. */
export const factor = (r: Row) => r.other / least(r.cpu, r.gpu);
export const wholeFactor = (r: Row) =>
  r.wall ? r.wall.other / least(r.wall.cpu, r.wall.gpu) : factor(r);
export const usesGpu = (r: Row) =>
  r.gpu !== null && (r.cpu === null || r.gpu < r.cpu);
export const range = (list: number[]) => {
  const [lo, hi] = [Math.min(...list), Math.max(...list)];
  return lo === hi ? three(lo) : `${three(lo)} to ${three(hi)}`;
};
export const of = (sim: string, test: (r: Row) => boolean = () => true) =>
  rows.filter((r) => r.sim === sim && test(r));

export const smallest = rows.reduce((a, b) => (factor(b) < factor(a) ? b : a));
/** The multicore engine alone, against each simulator that runs on the CPU. */
export const multicoreAlone = rows
  .filter((r) => r.cpu !== null && r.group !== "gpu")
  .map((r) => r.other / (r.cpu as number));
export const planted = proofs.planted.rust + proofs.planted.lean;

/** One entry for each simulator: the lowest and the highest factor of all its comparisons. */
const entry = (sim: string) => {
  const list = of(sim).sort((a, b) => factor(a) - factor(b));
  const [low, high] = [list[0], list[list.length - 1]];
  return {
    sim,
    low: factor(low),
    high: factor(high),
    least: low,
    most: high,
    n: list.length,
  };
};
export type Bar = ReturnType<typeof entry>;
const sims = (list: Row[]) =>
  [...new Set(list.map((r) => r.sim))]
    .map(entry)
    .sort((a, b) => b.high - a.high);
export const everyBar = sims(rows);
export const bars = sims(rows.filter((r) => r.chart !== false));
