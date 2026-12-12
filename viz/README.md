# Days round explorer

The browser viewer reads DVIZ v1 recordings and binary WebSocket feeds. It is independent of Cargo. The viewer, tools and npm lockfile live in `viz/viewer/`. Both JavaScript and Rust tests can read the same `viz/golden/` files without running a producer.

## Run locally

Use Node **26.3.0**, npm **12.2.3** and desktop Google Chrome with WebGL 2. The lockfile pins three.js **0.186.0**, Playwright Core **1.66.0** and ws **8.23.2**. The browser checks and benchmark launch an installed Chrome through Playwright's `chrome` channel. Tested with Chrome **156.0.8078.80** on macOS.

```sh
cd viz/viewer
npm ci
npm start
```

Open [the loopback viewer](http://127.0.0.1:8079/). Set `PORT` to change the port. The server serves the viewer and local dependencies, including three.js. It needs no CDN.

- The initial view pauses on round 3 of **ECN & PFC pulse**. The other examples show a single packet across two partitions, lost history, an invalidated capacity retry and a one-nanosecond interval ending at 2⁶⁴. Select any example to rewind.
- **File** opens a local binary recording. **URL** accepts an HTTP(S) recording or a ws(s) feed. A cross-origin recording needs CORS permission. For a direct link use `/?source=/golden/recovery.bin` or `/?source=ws%3A%2F%2F127.0.0.1%3A8080`. Encode the source as one URL parameter.
- Delivery defaults to committed rounds. To follow tentative work, check **Show tentative rounds** in the URL dialog or append `&provisional=1`. A successful END confirms only the surviving attempt. A retry removes the old scene, history and totals. An incomplete feed cannot show an endpoint. Reopening a source starts a fresh decoder.
- Pause or step, drag the event histogram, or select a speed. At 1× the cursor advances one entry every 700 ms. Space toggles playback and the arrow keys step when the page has focus. **Follow** returns to the newest available entry. Only the cursor moves during replay. The committed position and tentative head come from the producer.

## Reading a round

Round numbers and IDs start at the values on the wire. The interval includes the frontier F and excludes H. A frontier gap between consecutive rounds appears as a break. An orange histogram entry marks a missing range. Playback stops there. A SNAPSHOT restores cumulative counters, gauges and the digest anchor without filling the missing intervals.

Drag to orbit, scroll to zoom, or reset the camera. Select a row to isolate it, then select it again to clear. Link color represents busy time divided by H − F. The arrow is the direction of the link. ECN diamonds count marks at the outgoing queue. Orange and green dots indicate XOFF and XON commands on the controlled incoming link. Pink bars and the mask show the transmitter's received pause state at the end of the interval. A command pair can leave a zero mask. Wait counts queued bytes excluding in-service packets.

**Tier groups** reduces full directional data by fixed sender and receiver tiers. **Wire groups** use the producer's fixed memberships. Each G label uses the first member's LinkId. Color shows the busiest member's fraction. Wait is an independent maximum, masks use bitwise OR, and decision counts are summed. Gray branches represent connectivity. A mixed group uses a separate peak meter because the active member is unknown. Use another recording for more detail than the producer supplied.

The endpoint panel displays the supplied image and Summary lengths and FNV-1a fingerprints, cut E and display digest. The decoder verifies the projection digest through the observed history, restarting verification from each recovery anchor. Fingerprints alone cannot establish byte equality. Synthetic streams are labeled.

## Test and measure

Run from `viz/viewer/`.

```sh
npm test
npm run check
npm run check -- /tmp/days-screenshots
npm run generate -- /tmp/small.bin --gap --retry --provisional
npm run generate -- /tmp/scale.bin --gpus 2048 --rounds 6000
mkdir -p /tmp/days-bench
npm run bench -- /tmp/days-bench
```

- `npm test` checks every golden binary against its JSON record by record, malformed inputs, recovery, attempts, sources, playback, generator and timing calculations. The JSON files use decimal strings for wide integers and hexadecimal strings for hashes. Only the binaries travel on the wire.
- `npm run check` runs Chrome headlessly, checks rendered values and ownership, exercises controls and a loopback feed, and saves PNGs under `screenshots/` or the supplied directory.
- `test/generate.js` is a test-only producer. The defaults are 8 GPUs and 20 rounds. Above 32 GPUs it emits fixed groups. The 2,048-GPU case has 16 leaves, 8 spines, 4,352 directions and 64 groups. The options above exercise missing intervals, a discarded attempt, and tentative updates.
- `npm run bench` presents a 6,000-round synthetic 2,048-GPU WebSocket feed at 1 kHz in headless and foreground Chrome. Keep the foreground window focused. A supplied output directory receives `headless.json` and `foreground.json`. Per-round observations join a submission mark to Chromium compositor presentation feedback. Coalesced rounds and submissions without confirmed presentation are counted separately. The latency clock starts in the message callback. This measures the browser portion only.

## Reader boundaries

`wire.js` defines field layouts. `decoder.js` validates records, identity, times, counters and digests with exact wide integers. `source.js` feeds arbitrary file chunks or complete binary WebSocket messages into the same decoder. Each message must contain one or more whole consecutive records. Text, trailing data and premature EOF fail the stream. `store.js` controls visibility and seeking. `scene.js` and `main.js` render the fabric and controls.

The decoder reports malformed data as `WireError` with a specific `code`. Local limits raise `ResourceError` at more than 16 MiB per record, 262,144 total dictionary table entries or 1,048,576 route hops. Display history holds up to 16,384 entries, further limited to 1,048,576 slots counting one per entry plus its sample and partition rows. Each gap occupies one entry. Older entries roll out with a visible notice. This local retention limit applies to files and sockets. It does not reset digest verification or create a wire GAP.
