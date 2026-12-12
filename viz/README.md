# Days network flight

Explore a network at full screen in Chrome. The viewer reads binary DVIZ v1 WebSocket feeds and recordings. This slice opens on a live synthetic 2,048-GPU Clos. It also includes a tour of the Abilene backbone, a geographic overlay and six wire examples. The simulator and its build have no viewer dependency.

## Start

Use Node 26.3, npm 12.2 and Chrome with WebGL 2. The lockfile pins Three.js 0.186.0. The server binds to loopback and serves the modules, fonts and vector maps locally.

```sh
cd viz/viewer
npm ci
npm start
```

Open [the Clos](http://127.0.0.1:8079/) or [Abilene](http://127.0.0.1:8079/?demo=abilene). Set `PORT` to change the port. The **Days** button opens the source, site search, routes, playback and link measurements. Every built-in live connection starts a fresh five-minute, 50 Hz synthetic run. Reload to restart. The URL fragment saves the camera position, target and mode. Reopening a local file still requires selecting it.

| Control | Action |
|---|---|
| T | Tour the whole network. The Clos flight returns from a busy port. Abilene visits every router and descends into Houston. |
| Space · N · Esc | Pause or resume the tour, skip a site, or leave the tour. Drag or scroll to take over. Outside a tour, Space controls playback. |
| 1 · 2 · 3 | Dive to the nearest site or first measured uplink, frame the region or pod, or trace the first route. The route list offers either direction. |
| V | Toggle orbit and free flight. In flight, use WASD or arrows, Q/E for height, Shift to boost and drag to look. |
| Drag · right drag | Orbit or look, and pan. Touch uses one finger to rotate and two to pan and pinch. Scroll zooms toward the pointer. |
| Click | Fly to a node, link, label or measured router port. Esc clears the selection. |
| R · F · H · ? | Recenter, toggle fullscreen, hide or show the HUD, or open help. |

## Sources and meaning

- `/?demo=globe` loads the 512-site reference with a co-located host and router at each site. `/?demo=globe2000` uses a separate 2,000-router scale extension. The first 512 coordinates agree. `/?demo=geo` replays the Pacific wire golden.
- **File** reads a local recording. **URL** opens an HTTP(S) recording or ws(s) feed. For a direct link use `/?source=/golden/recovery.bin` or `/?source=ws%3A%2F%2F127.0.0.1%3A8080`. Cross-origin HTTP needs CORS.
- Live defaults to **Tentative**. INVALIDATE clears the discarded attempt and its counters. Only a validated END confirms the winner. A premature disconnect clears tentative data. Uncheck tentative display or append `&provisional=0` to wait for END. File and HTTP playback retain only the winner of a provisional trace. A paced recording sent over a socket is **Buffered**.
- The HUD gives the exact safe interval `[F, H)` and lookahead in nanoseconds. Pausing a live feed separates the buffered cursor from its head. **Follow** returns to the latest entry. A gap has unknown measurements. A snapshot restores the digest anchor and cumulative counters without filling the hole.
- Moving light represents utilisation, the fraction of the safe interval spent serializing. It carries no packet identity. Amber bars indicate waiting bytes at the egress, excluding in-service traffic. On the Clos close-up, the receiving meter shows busy percentage. The outgoing meter shows bytes relative to the known byte capacity. At a router, select a labeled link to read its values.
- ECN marks belong to the outgoing queue. XOFF and XON count emissions at the controlled ingress. The mask shows paused priorities at the transmitter. A command pair can leave a zero mask.
- Gray branches convey connectivity. A separate group strip shows peak utilisation. Group wait is an independent maximum, masks combine with bitwise OR and counts sum. A group cannot reveal which member was busy. Only singletons support individual measurements. When the stream supplies full directions, **Tier groups** provides an optional local reduction.
- **End state** gives the supplied image and Summary lengths and FNV-1a fingerprints, display digest and cut E. Fingerprints alone cannot establish byte equality.

The scene uses a camera-relative perspective view, logarithmic depth, instanced procedural equipment, screen-space lines, path tubes, analytic light and bloom, and SDF lettering. The models are enlarged for legibility. Geographic sites retain their latitudes and longitudes. The globe uses a geographic sun direction independent of the camera. The terrain and hardware are schematic. Local IBM Plex Sans covers Latin and Latin Extended. SDF panels spell unsupported glyphs as Unicode code points. Search and site callouts retain the supplied names.

## Checks and evidence

Run from `viz/viewer/` with installed Chrome. The recorder uses Playwright's FFmpeg binary.

```sh
npm test
npm run check -- /tmp/days-check
npm run generate -- /tmp/clos.bin --topology clos --slice --rounds 120
node node_modules/playwright-core/cli.js install ffmpeg
npm run record -- /tmp/days-flight
mkdir -p /tmp/days-bench
npm run bench -- /tmp/days-bench
```

The unit suite compares every golden against its JSON and exercises placement mutations, recovery, attempts, sources, timing and navigation. Chrome checks cover rendered measurements, invalidation, search, route following, camera bookmarks and the 512-site reference. The recorder captures both public tours over live WebSockets. Supply `clos` or `abilene` after the output directory for a single flight. Screenshots use 3456 × 2234 at DPR 2. Videos use 1920 × 1200 at 30 fps.

The benchmark sends 6,000 rounds at 1 kHz for each workload in headless and foreground Chrome. Keep the foreground window focused. `FOREGROUND_ONLY=1` selects the on-screen trials. `WORKLOAD=globe2000` or `WORKLOAD=clos` selects one network. Each JSON includes the writer log, clock probes, browser receipts, draws, confirmed compositor presentations and asynchronous WebGL GPU timings. A refresh receives credit only for its latest fresh winner. Coalesced rounds, unconfirmed draws and END are separate. The viewer reports receipt-to-presentation on the browser clock. Writer intervals include the measured clock uncertainty. Executor completion, productive coverage, launch overhead and contention need a same-trial simulator log.

## Data credits

The Earth uses public-domain [Natural Earth](https://www.naturalearthdata.com/about/terms-of-use/) v4.1.0 coastlines and country boundaries from [world-atlas 2.0.2](https://github.com/topojson/world-atlas/tree/v2.0.2) at 1:110m and 1:10m. A worker triangulates the land, with detail fading in as the camera approaches.

The February 2005 [Abilene network](https://github.com/mroughan/InternetTopologyZoo/blob/51118849b99534f01010d885d66321433a7eef9e/graphml/Abilene.graphml) comes from [S. Knight, H. X. Nguyen, N. Falkner, R. Bowden and M. Roughan, Internet Topology Zoo](https://doi.org/10.1109/JSAC.2011.111002), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Days OV converted GraphML to TOML. The viewer packs that topology and the seeded globe scenario into [a compact fixture](viewer/test/geo-ov.json.gz). [The importer](viewer/test/geo-import.py) checks names and coordinates against the OV site table and rebuilds the scale extension. It requires Python 3.11+ only for regeneration. Rates, propagation and topology come from OV. The displayed queue dynamics and traffic are synthetic.

## Reader boundaries

`wire.js` defines field layouts. `decoder.js` validates records, identity, times, counters and digests with exact wide integers. `source.js` feeds arbitrary file chunks or complete binary WebSocket messages into the same decoder. Each message must contain one or more whole consecutive records. Text, trailing data and premature EOF fail the stream. `store.js` controls visibility and seeking. `scene.js` and `main.js` render the fabric and controls.

The decoder and store each use `prefix.js` to track totals across history eviction. Sending ranks and the sum of XOFF and XON must each fit the round's message count. After a gap, the increase in cumulative commands must fit the increase in messages. Waiting bytes must fit any known byte capacity. A group uses its largest member limit only when every member has a byte limit.

The decoder reports malformed data as `WireError` with a specific `code`. Local limits raise `ResourceError` at more than 16 MiB per record, 262,144 total dictionary table entries or 1,048,576 route hops. Display history holds up to 16,384 entries, further limited to 1,048,576 slots counting one per entry plus its sample and partition rows. Each gap occupies one entry. Older entries roll out with a visible notice. This local retention limit applies to files and sockets. It does not reset digest verification or create a wire GAP.
