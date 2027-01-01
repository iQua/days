// bun run numbers        writes the files of the documentation that are made from data/numbers.json
// bun run numbers:check  fails when one of them differs, or when a page no longer agrees with the numbers
// The website days.sh has a copy of this folder beside its copy of the pages, and runs the same check there.
import { createHash } from "node:crypto";
import { existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import * as V from "./numbers";
import data from "./numbers.json" with { type: "json" };
import { method, results } from "./pages";
import { tables } from "./tables";
import { drawings, README, typed } from "./typed";

const root = new URL("..", import.meta.url).pathname;
const read = (path) =>
  existsSync(root + path) ? readFileSync(root + path, "utf8") : null;
const problems = [];
const expect = (ok, text) => ok || problems.push(text);

/* ---------- What the sentences of the two generated pages say ---------- */
const { delivered, replay } = V.exactness;
const lost = (metric) => V.fidelity.find((f) => f.metric === metric);
expect(
  V.rows
    .filter((r) => r.gpu !== null && r.gpu > r.other)
    .map((r) => `${r.sim}: ${r.traffic}`)
    .join() ===
    "htsim: reduce-scatter, one ring of 16,HPCC simulator: HPCC, 64 senders to one receiver",
  "How we measured: the CUDA engine is slower than the other simulator in exactly two comparisons, one ring and 64 senders",
);
expect(
  V.width.filter((w) => w.device === "Metal").every((w) => w.speedup < 1) &&
    V.metalTcp.metal < V.metalTcp.cpu,
  "How we measured: Metal is slower than the CPU of the same Mac in the table, and faster with TCP on 8,192 hosts",
);
expect(
  V.threads.every((t) => t.seconds >= V.threads.at(-1).seconds) &&
    V.threads.at(-1).threads === V.daysThreads.E[1],
  "How we measured: our multicore engine is fastest with 48 threads on the Threadripper",
);
expect(
  V.rows
    .filter((r) => r.group === "general" && r.gpu !== null)
    .every(V.usesGpu),
  "Comparisons: CUDA is the faster engine for general traffic on 8,192 hosts",
);
expect(
  V.rows
    .filter((r) => r.group === "ai" && r.gpu !== null)
    .every((r) => V.usesGpu(r) === /1,024|2,048/.test(r.traffic)),
  "Speed: up to 128 simulated GPUs use the CPU, from 1,024 use the GPU",
);
expect(
  V.nspy.rows.every((r) => r.nspy / r.ns3 > 1.65 && r.nspy / r.ns3 < 2.2),
  "How we measured: ns.py takes about twice the time of ns-3",
);
expect(
  V.of("ns-3, parallel", (r) => r.group === "general").every(
    (r) => r.setting === "32 processes",
  ) &&
    V.of("Unison", (r) => r.group === "general")
      .map((r) => Number.parseInt(r.setting, 10))
      .sort((a, b) => a - b)
      .filter((_, i, all) => i === 0 || i === all.length - 1)
      .join() === "24,48",
  "Comparisons: 32 processes of ns-3, and 24 to 48 threads of Unison",
);
expect(
  replay.kept > lost("ACK losses").gedes - lost("ACK losses").days,
  "How we measured: the order of time saves more acknowledgments than the two simulators differ by",
);
expect(
  delivered.every((d) => d.omnet === d.ns3 && d.mpi === d.ns3) &&
    delivered.map((d) => d.unison - d.ns3).join() === "0,0,0,43" &&
    delivered.map((d) => d.ns3 - d.days).join() === "0,0,53452,290830",
  "Exactness: who delivers as many packets as ns-3",
);
expect(
  V.rows.every((r) => V.factor(r) > 1 && V.wholeFactor(r) > 1),
  "Comparisons: Days is faster in all comparisons",
);

/* ---------- The numbers in the sentences of all other pages ---------- */
const has = (path, words) => {
  const text = read(path);
  expect(
    text?.includes(words),
    `${path} does not say "${words}". Change the page, or data/typed.ts if the sentence is a new one`,
  );
};
for (const [page, words] of typed) has(`content/docs/${page}.mdx`, words);
for (const [figure, words] of drawings)
  for (const end of ["", "-dark"])
    has(`public/figures/${figure}${end}.svg`, words);
// The website has no README of Days.
if (read("../README.md")?.startsWith("# Days"))
  for (const words of README) has("../README.md", words);

expect(
  Math.max(
    ...V.of("HPCC simulator", (r) => r.finish !== undefined).map(
      (r) => -r.finish,
    ),
  ) < 0.03 &&
    Math.max(...V.rows.map((r) => -(r.finish ?? 0))) ===
      Math.max(
        ...V.rows
          .filter((r) => /^TCP/.test(r.traffic))
          .map((r) => -(r.finish ?? 0)),
      ),
  "How we measured: the ends differ most with TCP, and by at most 0.03 % from the HPCC simulator",
);

/* ---------- Every page gives the height of its figures, so that it does not move while they load ---------- */
for (const file of readdirSync(`${root}content/docs`, { recursive: true }))
  if (file.endsWith(".mdx"))
    for (const [, src, height] of read(`content/docs/${file}`).matchAll(
      /<Figure\s+src="([^"]+)"\s+height=\{(\d+)\}/g,
    )) {
      const [, w, h] =
        read(`public${src}`)?.match(
          /<svg [^>]*width="?'?([\d.]+)[^>]*height="?'?([\d.]+)/,
        ) ?? [];
      expect(
        Math.abs((700 * h) / w - height) < 1,
        `${file}: ${src} has the height ${Math.round((700 * h) / w)}, not ${height}`,
      );
    }

/* ---------- Every number has a source note ---------- */
for (const r of data.comparisons)
  expect(data.sources[r.source], `source of ${r.sim}, ${r.traffic}`);
const WORDS = [
  "dates",
  "daysThreads",
  "machines",
  "clocks",
  "sources",
  "comparisons",
];
for (const [name, value] of Object.entries(data))
  if (typeof value === "object" && !WORDS.includes(name))
    expect(data.sources[name], `source of ${name}`);

/* ---------- The files ---------- */
const files = {
  "content/docs/speed/results.mdx": results,
  "content/docs/speed/method.mdx": method,
};
// The tables from which figures/plots.R draws. The website does not have them.
const drawn = Object.fromEntries(
  Object.entries(tables).map(([name, text]) => [
    `figures/data/${name}.csv`,
    text,
  ]),
);
const inDays = existsSync(`${root}figures/data`);
if (process.argv.includes("--check")) {
  for (const [path, text] of Object.entries(
    inDays ? { ...files, ...drawn } : files,
  ))
    expect(
      read(path) === text,
      `${path} differs: bun run numbers in docs of Days`,
    );
  // A plot has the hash of its table in a comment. So R is not needed to see whether it is up to date.
  const hash = (text) => createHash("sha256").update(text).digest("hex");
  const all = { ...tables };
  if (inDays)
    for (const file of readdirSync(`${root}public/figures`)) {
      const name = read(`public/figures/${file}`).match(
        /<!-- (\S+)\.csv sha256/,
      )?.[1];
      if (name) all[name] ??= read(`figures/data/${name}.csv`) ?? "";
    }
  for (const [name, text] of Object.entries(all))
    for (const end of ["", "-dark"])
      expect(
        read(`public/figures/${name}${end}.svg`)?.includes(
          `<!-- ${name}.csv sha256 ${hash(text)} -->`,
        ),
        `public/figures/${name}${end}.svg is not drawn from its table: Rscript docs/figures/plots.R ${name}`,
      );
} else {
  expect(
    inDays,
    "These files are written in Days, and the website copies them: bun run sync:docs",
  );
  if (inDays)
    for (const [path, text] of Object.entries({ ...files, ...drawn })) {
      writeFileSync(root + path, text);
      console.log(path);
    }
}
if (problems.length) {
  console.error(`Does not agree with the numbers:\n- ${problems.join("\n- ")}`);
  process.exit(1);
}
