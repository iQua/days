"""Regenerate geo-ov.json.gz from viz/viewer using Python 3.11+.

python3 test/geo-import.py /path/to/viz-ov/configs/viz /path/to/reports/ov/nodes.tsv

Days OV revision 9e5f959a1de8d87bef42a1ce091c8a9e3bf0af29. The source TOMLs
model propagation, rates and access links. Retain those and the geographic
metadata. The viewer supplies separate synthetic queue and traffic samples.

Abilene, February 2005, Internet Topology Zoo. S. Knight, H. X. Nguyen,
N. Falkner, R. Bowden and M. Roughan, https://doi.org/10.1109/JSAC.2011.111002
https://github.com/mroughan/InternetTopologyZoo/blob/51118849b99534f01010d885d66321433a7eef9e/graphml/Abilene.graphml
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
GraphML adapted to TOML by days-gpu/tools/viz-ov/generate.py, packed here
as [name, lat, lon] sites and [a, b, propagation_ns, rate_bps] edges.
"""

import csv
import gzip
import json
import math
from pathlib import Path
import random
import sys
import tomllib


def load(directory, rows, name):
    with (directory / f"{name}.toml").open("rb") as stream:
        data = tomllib.load(stream)
    sites = [[n["name"], n["lat"], n["lon"]] for n in data["nodes"]]
    ids = list(range(len(sites)))
    if data["hosts"] != ids or [n["id"] for n in data["nodes"]] != ids:
        raise ValueError("Expected dense site IDs with one host per router")
    for kind in ("host", "switch"):
        for i, site in enumerate(sites):
            if rows[name, kind, i] != site:
                raise ValueError(f"Placement mismatch at {name} {kind} {i}")
    links = data["link"]
    edges = [[a, b, attr["propagation_ns"], attr["rate_bps"]]
             for (a, b), attr in zip(data["edges"], links["edge_attributes"], strict=True)]
    access = [links["propagation_ns"], data["switch"]["port_rate"]]
    return dict(sites=sites, edges=edges, access=access)


def benchmark(count):
    # Same method as days-gpu/tools/viz-ov/synthetic.py, scaled to 2,000
    # routers. Keep the reference's 1 long-haul pair per 4 sites.
    rng = random.Random(584)
    sites, points = [], []
    spacing = 2 * math.sin(250 / (2 * 6371))
    while len(sites) < count:
        lat = round(math.degrees(math.asin(rng.uniform(-1, 1))), 6)
        lon = round(rng.uniform(-180, 180), 6)
        phi, theta = math.radians(lat), math.radians(lon)
        p = (math.cos(phi) * math.cos(theta), math.cos(phi) * math.sin(theta), math.sin(phi))
        if all(math.dist(p, q) >= spacing for q in points):
            sites.append([f"Site {len(sites):03d}", lat, lon])
            points.append(p)

    edges = {}
    for a, p in enumerate(points):
        nearest = sorted(range(count), key=lambda b: math.dist(p, points[b]))
        for b in nearest[1:5]:
            edges[min(a, b), max(a, b)] = 100_000_000
    target = len(edges) + count // 4
    minimum = 2 * math.sin(5000 / (2 * 6371))
    while len(edges) < target:
        a, b = sorted(rng.sample(range(count), 2))
        if (a, b) not in edges and math.dist(points[a], points[b]) >= minimum:
            edges[a, b] = 50_000_000

    def delay(a, b):
        arc = 2 * math.asin(math.dist(points[a], points[b]) / 2)
        return math.ceil(1e9 * 6_371_000 * arc / (299_792_458 * 2 / 3))

    return dict(sites=sites, edges=[[a, b, delay(a, b), edges[a, b]] for a, b in sorted(edges)])


directory, tsv = map(Path, sys.argv[1:])
with tsv.open(encoding="utf-8") as stream:
    rows = {(r["scenario"], r["kind"], int(r["id"])): [r["name"], float(r["lat"]), float(r["lon"])]
            for r in csv.DictReader(stream, delimiter="\t")}
data = {name: load(directory, rows, name) for name in ("abilene", "globe")}
data["globe2000"] = benchmark(2000)
if data["globe2000"]["sites"][:512] != data["globe"]["sites"]:
    raise ValueError("Benchmark no longer reproduces the reference site sequence")
payload = json.dumps(data, separators=(",", ":")).encode()
Path(__file__).with_name("geo-ov.json.gz").write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))
