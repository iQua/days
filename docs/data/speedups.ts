import { factor, rows } from "./numbers";

/* The figure on the first page about speed, public/figures/speedups.svg, in the look of
   docs/figures/plot.py of iQua/days: a dot for each comparison, on a logarithmic axis. */
const THEMES = {
  "": {
    ink: "#12181a",
    quiet: "#5b676a",
    grid: "#e3e8e7",
    general: ["#b4d3ff", "#4f8fd0"],
    ai: ["#df7cb8", "#a5528f"],
  },
  "-dark": {
    ink: "#eaf0ee",
    quiet: "#93a09e",
    grid: "#232c2e",
    general: ["#0c4a9c", "#86bdf5"],
    ai: ["#6f1868", "#e39ad0"],
  },
};
const [LEFT, TOP, WIDTH, HIGH] = [222, 52, 454, 34];
const TICKS = [1, 10, 100, 1000];
const x = (times: number) =>
  LEFT + (Math.log10(times) / Math.log10(6000)) * WIDTH;

const sims = [...new Set(rows.map((r) => r.sim))]
  .map((name) => ({ name, list: rows.filter((r) => r.sim === name) }))
  .sort(
    (a, b) => Math.max(...b.list.map(factor)) - Math.max(...a.list.map(factor)),
  );
const foot = TOP + sims.length * HIGH;

function draw(c: (typeof THEMES)[""]) {
  const text = (
    at: number,
    y: number,
    s: string,
    colour: string,
    anchor: string,
  ) =>
    `<text x="${at.toFixed(1)}" y="${y}" dy="0.35em" fill="${colour}" text-anchor="${anchor}">${s}</text>`;
  const dot = (at: number, y: number, [fill, line]: string[]) =>
    `<circle cx="${at.toFixed(1)}" cy="${y}" r="7" fill="${fill}" stroke="${line}" stroke-width="2"/>`;
  const colours = (group: string) => (group === "ai" ? c.ai : c.general);
  return [
    `<svg xmlns="http://www.w3.org/2000/svg" width="700" height="${foot + 64}" viewBox="0 0 700 ${foot + 64}" font-family="Helvetica, Arial, Liberation Sans, sans-serif" font-size="20">`,
    dot(17, 16, c.general),
    text(32, 16, "general traffic", c.ink, "start"),
    dot(197, 16, c.ai),
    text(212, 16, "AI workloads", c.ink, "start"),
    ...TICKS.flatMap((t) => [
      `<line x1="${x(t).toFixed(1)}" x2="${x(t).toFixed(1)}" y1="${TOP}" y2="${foot}" stroke="${c.grid}" stroke-width="2"/>`,
      text(x(t), foot + 18, t.toLocaleString("en-US"), c.quiet, "middle"),
    ]),
    ...sims.flatMap(({ name, list }, i) => {
      const y = TOP + (i + 0.5) * HIGH;
      return [
        text(LEFT - 16, y, name, c.ink, "end"),
        ...list.map((r) => dot(x(factor(r)), y, colours(r.group))),
      ];
    }),
    text(
      LEFT + WIDTH,
      foot + 46,
      "How many times as fast Days is",
      c.ink,
      "end",
    ),
    "</svg>\n",
  ].join("\n");
}

export const speedups: Record<string, string> = Object.fromEntries(
  Object.entries(THEMES).map(([end, c]) => [
    `public/figures/speedups${end}.svg`,
    draw(c),
  ]),
);
