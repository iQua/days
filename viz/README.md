# Days network flight

Explore a network at full screen in Chrome. The viewer reads binary DVIZ v1 WebSocket feeds and recordings. Start on the synthetic 2,048-GPU Clos, fly across the real Abilene recording, or choose a different topology from **Days**. The simulator and its build have no viewer dependency.

## Start

Use Node 26.3, npm 12.2 and Chrome with WebGL 2. The lockfile pins Three.js 0.186.0. The server binds to loopback and serves the modules, fonts and vector maps locally.

```sh
cd viz/viewer
npm ci
npm start
```

Open [the Clos](http://127.0.0.1:8079/) or [Abilene](http://127.0.0.1:8079/?demo=abilene). Set `PORT` to change the port. The **Days** button opens the source, site search, routes, playback and link measurements. Each synthetic feed starts a fresh five-minute run at 50 Hz. Reload to restart. The URL fragment saves the camera position, target and mode. It also saves roll during a globe flight so a bookmark restores the same view near vertical. Reopening a local file still requires selecting it.

The viewer uses the reviewed [Blender package](assets/README.md). It finds `viz/assets/out` in the merged tree or the sibling `viz-orch` worktree. Set `DAYS_VIZ_ASSETS` to the absolute path of another reviewed `out` directory if needed. The Abilene shortcut reads `plans/briefs/viz/reports/real/abilene-scalar.dvz` from the adjacent `days-gpu` evidence repository. Set `DAYS_VIZ_ABILENE` to select another path before starting the server. If that file is absent the shortcut reports an error. The file picker and URL input work independently.

### Lighting and quality

Run `node fetch-hall.js` in `viz/viewer/` to install the optional [CC0 HDR and floor maps](viewer/hall-credits.md). The script verifies SHA-256 and writes only to the ignored `hall-cache/`. Without those files the viewer uses a generated studio environment and procedural tiles. The browser loads the maps locally.

Append `&quality=high`, `&quality=medium` or `&quality=low` to a demo URL, for example [the medium Clos](http://127.0.0.1:8079/?demo=clos&quality=medium). High is the default. High and medium render the hall and globe through WebGL 2 with MSAA, screen-space ambient occlusion and bloom. Medium reduces sample counts and hall shadow resolution. Low skips those effects and real-time shadows. Schematic layouts retain their own wire glow.

In the Clos, the ceiling and walls fade as the camera rises. Green lamps show power. Cyan activity lenses require an individual measurement. Yellow, aqua and copper jackets are fixed cabling. Light moving over them follows the feed.

### Worlds

| Query | Network | Placement |
|---|---|---|
| `?demo=clos` | 2,048 GPUs across 16 half-rows | Rack aisles, overhead trays and a central spine row |
| `?demo=fat-tree` | 4-ary fat tree | Four levels inferred from adjacency |
| `?demo=torus` | 5 × 5 × 5 torus | Cycle product |
| `?demo=dragonfly` | Nine groups of four switches and 36 endpoints | Clique and bridge structure |
| `?demo=xyz` | Twelve named routers | XYZ coordinates |
| `?demo=overlay` | 2,000 routers | Seeded force layout in a worker |
| `?demo=wan` | 40-site synthetic WAN | Globe |
| `?demo=abilene` | Recorded Scalar run, 11 sites | Globe |
| `?demo=globe` | 512 sites, each with a host and router | Globe |
| `?demo=globe2000` | 2,000 routers | Globe |

The HUD reads the backend from the dictionary. **Synthetic** applies to all built-in worlds above except Abilene. The Abilene shortcut opens at round 62. Use the playback controls to seek. File and URL sources open at the beginning. To stream an existing recording, run the recorder from a build that includes `days-viz`.

```sh
target/release/days-viz serve /path/to/abilene-scalar.dvz --port 8080 --pace 6
```

Choose **days-viz serve** or open [the recorder socket](http://127.0.0.1:8079/?demo=recorder). Any other address works through **URL** or `?source=`. The player shows **Buffered** during paced replay and confirms the endpoint at END. To watch a CPU run in progress, reserve memory for ordinary execution and the recorder first. With a separate 16 MiB available for the tap, run the command below and open the same socket. Each connection starts a new simulation.

```sh
target/release/days-viz serve --live configs/viz/abilene.toml --port 8080 --tap-headroom-bytes 16777216 --tap-pages 16
```

`record --live` streams tentative binary records to stdout. Add `--out FILE` to publish a committed recording after END, and `--trace TRACE` alongside `--out` (or `--out FILE` on `serve --live`) to capture both the tentative live stream and the confirmed `.dvz` from the same run. On Apple Silicon, run `bash viz/recorder/demo-retry.sh --open` to watch a live Metal run on `viz/recorder/retry.toml` visibly erase Attempt 0 on a stock capacity retry (`INVALIDATE`) before Attempt 1 confirms at `END`; verify live equals replay headlessly with `node viz/viewer/test/live-replay.js`. See the [recorder guide](../docs/content/docs/visualization/recorder.mdx).

### Controls

| Control | Action |
|---|---|
| T | Tour every globe site, ending at a router. In a Clos, visit the first measured uplink or an exposed group strip and return. Other layouts fly to a foreground device and back. |
| Space · N · Esc | Pause or resume the tour, skip a site, or leave the tour. Drag or scroll to take over. Outside a tour, Space controls playback. |
| 1 · 2 · 3 | Dive to the nearest site or first measured uplink, frame the region or sending leaf, or trace the first route with a forward path. If all forward paths are empty, 3 leaves the selection unchanged. The route list offers either direction. |
| V | Toggle orbit and free flight. In flight, use WASD or arrows, Q/E for height, Shift to boost and drag to look. |
| Drag · right drag | Orbit or look, and pan. Touch uses one finger to rotate and two to pan and pinch. Scroll zooms toward the pointer. |
| Click | Fly to a node, link, label or measured router port. Esc clears the selection. |
| R · F · H · ? | Recenter, toggle fullscreen, hide or show the HUD, or open help. |

## Sources and meaning

- `/?demo=globe` loads the 512-site reference with a co-located host and router at each site. `/?demo=globe2000` uses a separate 2,000-router scale extension. The first 512 coordinates agree. `/?demo=geo` replays the Pacific wire golden.
- **File** reads a local recording. **URL** opens an HTTP(S) recording or ws(s) feed. For a direct link use `/?source=/golden/recovery.bin` or `/?source=ws%3A%2F%2F127.0.0.1%3A8080`. Cross-origin HTTP needs CORS.
- Live defaults to **Tentative**. INVALIDATE clears the discarded attempt and its counters. Only a validated END confirms the winner. A premature disconnect clears tentative data. Uncheck tentative display or append `&provisional=0` to wait for END. File and HTTP playback retain only the winner of a provisional trace. A paced recording sent over a socket is **Buffered**.
- The HUD gives the exact safe interval `[F, H)` and lookahead in nanoseconds. Pausing a live feed separates the buffered cursor from its head. **Follow** returns to the latest entry. A gap has unknown measurements. A snapshot restores the digest anchor and cumulative counters without filling the hole.
- Moving light represents utilisation, the fraction of the safe interval spent serializing. It carries no packet identity. Amber bars indicate waiting bytes at the egress, excluding in-service traffic. On the Clos close-up, the receiving meter shows busy percentage. The outgoing meter shows bytes relative to the known byte capacity. Each column on a leaf meter has its own directional LinkId, hover target and click target. At a site, the readout separates router queues from co-located host queues. Selecting the host shows its own outgoing bytes.
- ECN marks belong to the outgoing queue. XOFF and XON count emissions at the controlled ingress. The mask shows paused priorities at the transmitter. A command pair can leave a zero mask.
- In a Clos hall, leaf 01 starts at a corner. The leaf switches sit in end racks, and the central network row holds the spines. Blue and amber markings distinguish cold and hot aisles. A single cross-tray connects the row trays. Link markers appear where the cable rises from the corresponding port.
- Gray branches convey connectivity. The Clos hall reserves group strips along the overhead trays. Each strip shows peak utilisation for one group with a shared fan. Its five bars indicate wait, ECN, XOFF, XON and received pause, in that order. The inspector repeats these bars beside each aggregate group ID. Groups without a unique clear strip, including all aggregates in XYZ, torus, geographic and force layouts, keep their glyphs in the inspector. Select the row to highlight the members. Group wait is an independent maximum, masks combine with bitwise OR and counts sum. A group cannot reveal which member was busy. Only singletons support individual measurements. When the stream supplies full directions, **Tier groups** reduces only the inspector rows. The scene retains exact link measurements and signal owners.
- **End state** gives the supplied image and Summary lengths and FNV-1a fingerprints, display digest and cut E. Fingerprints alone cannot establish byte equality.

The scene uses a camera-relative perspective view, logarithmic depth, instanced geometry-only glTF equipment, screen-space lines, path tubes, analytic light and bloom, and SDF lettering. The models are enlarged for legibility. Each LOD shares the same pivot and directional port anchors. Complementary coverage masks transition between fleet, nearby and inspection meshes. The cyan activity emission follows the highest individually measured outgoing utilisation at that device. Grouped ports contribute no inferred activity. Logical fan-out is shown on selection where multiple links share a socket. A leaf breakout serves up to eight GPUs from one server. The network supplies logical identities. Chassis geometry, adapter choices and rack fittings are schematic. Geographic sites retain their latitudes and longitudes. The globe uses a geographic sun direction independent of the camera. Long-haul arcs rise at most 14% of Earth’s radius above their attachment height. Lines fade at the horizon. An arc with both endpoints hidden stays visible only along the near span of the hop being followed. Automatic flights leave the current position, travel above the intervening hardware and approach the destination along its viewing direction. Geographic flights follow the globe. Near a chassis, the camera first moves away from the nearest surface or along the gap between faces. If the viewer cannot find a clear way out, it leaves the camera in place. Hover and click read a single physical pixel from an offscreen GPU ID buffer. The `PICKING` variant runs the display shader on the same instances with the same camera, depth, stencil, fades and detail masks. Both outputs discard fragments below 1/255 final alpha. Site panels and standalone device markers fade by pixel coverage so the objects underneath can show through. At crossings, cables and geographic markers compete on the brightest channel they can add before the backdrop saturates. Opaque surfaces without an owner still block hits. Text labels have no pick target. Local IBM Plex Sans covers Latin and Latin Extended. SDF panels spell unsupported glyphs as Unicode code points. Search and site callouts retain the supplied names.

## Checks and evidence

Run from `viz/viewer/` with installed Chrome. The recorder uses Playwright's FFmpeg binary.

```sh
npm test
npm run check -- /tmp/days-check
npm run generate -- /tmp/clos.bin --topology clos --slice --rounds 120
node node_modules/playwright-core/cli.js install ffmpeg
npm run record -- /tmp/days-flight
npm run zoom -- /tmp/days-flight
npm run real -- /tmp/days-flight /path/to/abilene-scalar.dvz /path/to/days-viz
mkdir -p /tmp/days-bench
npm run bench -- /tmp/days-bench
npm run bench:pick
PICK_HOVER=1 FOREGROUND_ONLY=1 WORKLOAD=clos,overlay,globe2000 npm run bench -- /tmp/days-hover
```

The unit suite compares every golden against its JSON and exercises placement mutations, recovery, attempts, sources, timing and navigation. Camera tests raycast from each final camera to every device, cable, group strip and port meter in the built-in layouts. They also check sightlines at 60 Hz through tours, including Clos halls spanning 4–64 spines and 8–64 leaves. The 60 Hz flight sweep tests all ordered pairs up to 1,000 selectable objects and 2,048 reproducible pairs per larger layout, including every meter as both a start and an end. It checks clearance against padded model bounds and uses a test-only CPU raycast at screen centre after landing. Repeated arrivals reuse the raycast only when the camera position, aim and rotation match exactly with the same scene and round. With the Scalar file present the tests also follow every Abilene route in both directions and run all 858 meter-to-device departures at round 62. For each built-in layout, the free-flight sweep checks another 5,000 seeded starts near hardware and 250 between neighbouring devices or racks. It checks the segments between 60 Hz samples and verifies arrivals for every applicable camera command. Chrome checks compare the actual browser layouts against an independent Node solve, check every position, cable vertex and hardware transform for finite numbers, and save a full-screen capture per class. The Chrome pixel test in **check** samples 500 positions per view at each of DPR 1 and 2. It removes individual owners from the colour render, checks the isolated owner and then compares the GPU pick. It covers the stacked H0/R0 and Pulse23 placements and, when available, the Scalar recording, its port view and Houston. A second sweep checks 200 distinct seeded camera poses per topology at each density, including geographic close-ups. The tests select samples by visible colour changes before asking the picker and save the coordinates and results as JSON. **bench:pick** uses foreground Chrome on a high-refresh display to check continuous hover at DPR 2, one 1×1 read per moving frame, zero reads at rest and at least 60 FPS. Set `PICK_HOVER=1` to move the pointer on each frame of the full-screen streaming benchmark. **record** captures a live synthetic Clos flight. **real** uses the exact reviewed 721,656-byte Scalar recording, checks its SHA-256, captures file playback, starts the supplied recorder binary on a temporary loopback port, records the 11-site tour and compares the WebSocket bytes and END with the file. **zoom** holds the same optical socket at screen centre while reducing camera distance in four powers of ten. Screenshots use 3456 × 2234 at DPR 2. The two WebM recordings use 30 fps.

The benchmark paces each synthetic workload at 1 kHz for 6,000 rounds in headless and foreground Chrome. With the Scalar file present the Abilene trial paces its 421 original rounds once through the same instrumented writer. Keep the foreground window focused. `FOREGROUND_ONLY=1` or `HEADLESS_ONLY=1` selects one mode. `WORKLOAD=clos,globe2000` selects a subset. Each JSON includes the writer log, clock probes, browser receipts, draws, confirmed compositor presentations and asynchronous WebGL GPU timings. A refresh receives credit only for its latest fresh winner. Coalesced rounds, unconfirmed draws and END are separate. The viewer reports receipt-to-presentation on the browser clock. Writer intervals include the measured clock uncertainty. Startup records navigation to connection and DICT to first presentation. The first second and remaining rounds are also reported separately. All budget checks use the full run. Executor completion, productive coverage, launch overhead and contention need a same-trial simulator log.

## Data credits

The Earth uses public-domain [Natural Earth](https://www.naturalearthdata.com/about/terms-of-use/) v4.1.0 coastlines and country boundaries from [world-atlas 2.0.2](https://github.com/topojson/world-atlas/tree/v2.0.2) at 1:110m and 1:10m. A worker triangulates the land, with detail fading in as the camera approaches.

The February 2005 [Abilene network](https://github.com/mroughan/InternetTopologyZoo/blob/51118849b99534f01010d885d66321433a7eef9e/graphml/Abilene.graphml) comes from [S. Knight, H. X. Nguyen, N. Falkner, R. Bowden and M. Roughan, Internet Topology Zoo](https://doi.org/10.1109/JSAC.2011.111002), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Days OV converted GraphML to TOML. The viewer packs that topology and the seeded globe scenario into [a compact fixture](viewer/test/geo-ov.json.gz). [The importer](viewer/test/geo-import.py) checks names and coordinates against the OV site table and rebuilds the scale extension. It requires Python 3.11+ only for regeneration. Rates, propagation and topology come from OV. The generator retains a synthetic Abilene fixture for protocol tests. The Abilene shortcut uses the separate Scalar recording for all counters and routes. The 512-site globe and the 2,000-router scale extension use synthetic traffic and share the first 512 positions.

## Reader boundaries

`wire.js` defines field layouts. `decoder.js` validates records, identity, times, counters and digests with exact wide integers. `source.js` feeds arbitrary file chunks or complete binary WebSocket messages into the same decoder. Each message must contain one or more whole consecutive records. Text, trailing data and premature EOF fail the stream. `store.js` controls visibility and seeking. `scene.js` and `main.js` render the fabric and controls.

The decoder and store each use `prefix.js` to track totals across history eviction. Sending ranks and the sum of XOFF and XON must each fit the round's message count. After a gap, the increase in cumulative commands must fit the increase in messages. Waiting bytes must fit any known byte capacity. A group uses its largest member limit only when every member has a byte limit.

The decoder reports malformed data as `WireError` with a specific `code`. Local limits raise `ResourceError` at more than 16 MiB per record, 262,144 total dictionary table entries or 1,048,576 route hops. Display history holds up to 16,384 entries, further limited to 1,048,576 slots counting one per entry plus its sample and partition rows. Each gap occupies one entry. Older entries roll out with a visible notice. This local retention limit applies to files and sockets. It does not reset digest verification or create a wire GAP.
