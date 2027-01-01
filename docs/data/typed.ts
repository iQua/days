// The measured numbers that stand in a sentence or a table of a page that is written by hand. Each line names the page
// and has the words around the number, with the number computed from numbers.json. generate.mjs fails when a page does
// not have exactly these words, so a changed number and a changed sentence are both noticed.
// Numbers that a reader gets by running the example of a page are not here, and neither are recommended sizes of memory.
import * as V from "./numbers";

const { n0 } = V;
const X = V.exactness;
const row = (sim: string, part: string) =>
  V.rows.find((r) => r.sim === sim && r.traffic.includes(part)) as V.Row;
const s = (x: number | null) => `${V.three(x as number)} s`;
/** With one decimal, as in the tables of run/engine and speed/why. */
const s1 = (x: number | null) => `${(x as number).toFixed(1)} s`;
const threads = (n: number) =>
  (V.threads.find((t) => t.threads === n) as { seconds: number }).seconds;
const delay = (us: number) =>
  V.delay.find((d) => d.us === us) as (typeof V.delay)[0];
const machine = (computer: string, engine: string) =>
  V.iteration.runs.find(
    (r) => r.machine.includes(computer) && r.engine.startsWith(engine),
  ) as (typeof V.iteration.runs)[0];

const comparisons = V.rows.length;
const simulators = V.everyBar.length;
const WORDS = [
  "",
  "one",
  "two",
  "three",
  "four",
  "five",
  "six",
  "seven",
  "eight",
  "nine",
  "ten",
  "eleven",
  "twelve",
];
const planted = V.proofs.planted;
const [udp10, tcp] = [
  row("ns-3, parallel", "10% load"),
  row("ns-3, parallel", "TCP Reno"),
];
const ring = row("htsim", "one ring");
const gedes = (load: number) => V.factor(row("GeDES", `${load}% load`));
const sixty = X.delivered.find((d) => d.load === 60) as (typeof X.delivered)[0];
const cpu = machine("A4500", "Multicore");
const gpus = machine("A4500", "CUDA");
const five = delay(5);
// The two numbers of the formula as the pages give them. What they cost is computed from the unrounded ones.
const perRound = Number(V.cost.perRoundMs.toFixed(3));
const perEvent = Number(V.cost.perEventNs.toFixed(2));
const round = (events: number) =>
  V.cost.perRoundMs * 1000 + (V.cost.perEventNs * events) / 1000;
const ofRounds = (V.cost.perRoundMs * five.rounds) / 1000;
const ofEvents = (V.cost.perEventNs * (five.events as number)) / 1e9;
const tlc = V.leanguard.tlc
  .map((t) => t.tlcMs / t.leanguardMs)
  .sort((a, b) => a - b);

export const README: string[] = [
  `In ${comparisons} comparisons with ${simulators} other simulators`,
  `Days has ${V.proofs.protocols} protocols`,
];

export const typed: [page: string, words: string][] = [
  ["index", `Days has ${V.proofs.protocols} protocols`],
  [
    "trust/specifications",
    `each of the ${V.proofs.protocols} protocols in Days`,
  ],

  ["speed/index", `of ${WORDS[simulators]} other simulators`],
  ["speed/index", `for ${WORDS[simulators]} other simulators`],
  ["speed/index", `In each of the ${comparisons} comparisons`],
  [
    "speed/index",
    `A mark for each of the ${comparisons} comparisons, in ${WORDS[simulators]} rows`,
  ],

  [
    "speed/why",
    `${V.idle.burstSlots} empty slots of 1 µs became ${V.idle.burstRounds} rounds`,
  ],
  ...V.delay.map((d): [string, string] => [
    "speed/why",
    `| ${d.us} µs | ${n0(d.slots)} | ${s1(d.gedes)} | ${n0(d.rounds)} | ${s1(d.days)} |`,
  ]),
  [
    "speed/why",
    `needs ${s1(five.gedes)} at every delay. The CUDA engine of Days needs ${s1(delay(1).days)} at 1 µs, ${s1(delay(2.5).days)} at 2.5 µs, ${s1(five.days)} at 5 µs and ${s1(delay(10).days)} at 10 µs`,
  ],
  [
    "speed/why",
    `${s1(threads(1))} with one thread, ${s1(threads(4))} with 4, ${s1(threads(24))} with 24 and ${s1(threads(48))} with 48`,
  ],
  [
    "speed/why",
    `At 60 % load, Days is ${gedes(60).toFixed(1)} times as fast as GeDES, and at 1 % load ${gedes(1).toFixed(1)} times`,
  ],
  [
    "speed/why",
    `takes ${s1(threads(1))} with one thread and ${s1(threads(24))} with 24 threads on a processor with 24 cores, which is ${Math.round(threads(1) / threads(24))} times as fast`,
  ],
  [
    "speed/why",
    `computed ${Math.round(V.iteration.events / 1e9)} billion events in ${n0(Math.round(cpu.run))} s with 20 threads. This is ${Math.round(V.iteration.events / cpu.run / 1e6)} million events in each second`,
  ],
  ["speed/why", `time = ${perRound} ms × rounds + ${perEvent} ns × events`],
  [
    "speed/why",
    `has ${n0(five.rounds)} rounds and ${((five.events as number) / 1e9).toFixed(3)} billion events`,
  ],
  [
    "speed/why",
    `The rounds cost ${ofRounds.toFixed(2)} s and the events ${ofEvents.toFixed(2)} s. Together this is ${(ofRounds + ofEvents).toFixed(2)} s, and we measured ${five.days.toFixed(2)} s`,
  ],
  [
    "speed/why",
    `wrong by ${V.cost.median.toFixed(1)} % in the median and by ${V.cost.worst.toFixed(1)} % at most`,
  ],

  [
    "run/engine",
    `about ${perRound * 1000} µs for each round, and ${perEvent} ns for each event`,
  ],
  [
    "run/engine",
    `It is ${perRound * 1000} µs without any event and rises in a straight line to ${Math.round(round(200_000))} µs for 200,000 events`,
  ],
  [
    "run/engine",
    `| 8,192 hosts, UDP at 10 % load, simulation alone | ${s(udp10.cpu)} | ${s1(udp10.gpu)} |`,
  ],
  [
    "run/engine",
    `| 8,192 hosts, one TCP flow each, simulation alone | ${s(tcp.cpu)} | ${s(tcp.gpu)} |`,
  ],
  [
    "run/engine",
    `| One reduce-scatter in a ring of 16 GPUs, whole program | ${s1(ring.cpu)} | ${s1(ring.gpu)} |`,
  ],
  ...[1, 4, 12, 24, 48].map((n): [string, string] => [
    "run/engine",
    `| ${n} | ${s1(threads(n))} |`,
  ]),
  [
    "run/several-gpus",
    `| \`multicore\`, 20 threads | ${n0(Math.round(cpu.run))} s |`,
  ],
  [
    "run/several-gpus",
    `| \`cuda\`, three GPUs | ${n0(Math.round(gpus.run))} s |`,
  ],

  [
    "run/results",
    `about ${Math.round(V.iteration.bytes / 1e9)} GB for ${n0(V.iteration.gpus)} GPUs`,
  ],

  ["trust/tests", `| ns-3, one thread | ${n0(sixty.ns3)} |`],
  ["trust/tests", `| ns-3, parallel | ${n0(sixty.mpi)}, but`],
  ["trust/tests", `| Unison | ${n0(sixty.unison)} |`],
  [
    "trust/tests",
    `| Days, every engine and number of threads | ${n0(sixty.days)} |`,
  ],
  [
    "trust/tests",
    `Days delivers ${((1 - sixty.days / sixty.ns3) * 100).toFixed(2)} % fewer packets`,
  ],
  [
    "trust/tests",
    `takes ${X.packetNs.days} ns instead of ${X.packetNs.exact} ns at 100 Gbit/s`,
  ],
  [
    "trust/tests",
    `For ${X.equal.inputs} scenarios, ${n0(X.equal.metal)} comparisons with Metal and ${n0(X.equal.cuda)} with CUDA ran`,
  ],
  [
    "trust/tests",
    `to Metal with ${n0(X.equal.metal)} comparisons, to CUDA with ${n0(X.equal.cuda)} comparisons, and to ns.py with ${V.nspy.scenarios} scenarios`,
  ],
  [
    "trust/tests",
    `all ${V.nspy.sharedProtocols} protocols, from version ${V.nspy.version} of ns.py on`,
  ],
  ["trust/tests", `those of Days for ${V.nspy.scenarios} scenarios`],
  [
    "trust/overview",
    `For ${X.equal.inputs} scenarios, there were more than ${n0(Math.floor(Math.min(X.equal.metal, X.equal.cuda) / 100) * 100)} such comparisons`,
  ],
  ["trust/check-proofs", `the check takes ${V.proofs.check.minutes} minutes`],
  ["trust/check-proofs", `they have ${V.planted} such errors`],
  [
    "trust/how-proofs-work",
    `There are ${V.planted} such changes, ${planted.rust} in the Rust code and ${planted.lean} in the code of the LeanGuard checkers`,
  ],
  [
    "trust/leanguard",
    `with ${n0(V.leanguard.big.rows)} rows took ${(V.leanguard.big.ms / 1000).toFixed(1)} s`,
  ],
  [
    "trust/leanguard",
    `For the ${tlc.length} certificates that both finished, LeanGuard was ${Math.round(tlc[0])} to ${Math.round(tlc[tlc.length - 1])} times as fast, with a median of ${Math.round(tlc[(tlc.length - 1) / 2])}`,
  ],
];

/** Numbers in drawings, which figures/figures.py reads from numbers.json. */
export const drawings: [figure: string, words: string][] = [
  ["compare-engines", `${n0(X.equal.metal)} comparisons`],
  ["compare-engines", `${n0(X.equal.cuda)} comparisons`],
  ["compare-engines", `${V.nspy.scenarios} scenarios`],
];
