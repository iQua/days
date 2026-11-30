# Chakra jsonizer fixture

`mini_b4.0.et` is the unchanged rank-0 trace from
`days-gpu/evidence/P16/speed/astrasim/inputs/et/mini_b4.tar.gz`. Its hash
matches the archive's `mini_b4.SHA256SUMS`.

`mini_b4.0.json` is the byte-for-byte output of Chakra's jsonizer at
`0e3cd40c569f0a4cacb6d961bb56be53407abd2f`, using Python 3.12.13,
`protoc` 36.2, and Python protobuf 7.36.2. The jsonizer writes consecutive
JSON objects, starting with global metadata and followed by 182 nodes.
Proto3 default scalar fields may be omitted. Compare the stream with the
decoder's records in file order. `SHA256SUMS` pins both files.

To reproduce the JSON, put the pinned checkout at `$scratch/chakra`
and run these commands with Python protobuf 7.36.2 in the environment.

```sh
schema="$scratch/chakra/schema/protobuf"
protoc --proto_path="$schema" --python_out="$schema" "$schema/et_def.proto"
PYTHONPATH="$scratch" python -m chakra.src.jsonizer.jsonizer \
  --input_filename tests/fixtures/chakra/mini_b4.0.et \
  --output_filename "$scratch/mini_b4.0.json"
cmp tests/fixtures/chakra/mini_b4.0.json "$scratch/mini_b4.0.json"
```

## Independent Text converter fixture

`dp_3layer/` contains all eight unchanged ETs from
`days-gpu/evidence/dc-baselines/b1-astrasim/raw/chakra/text/conv1/`.
Chakra's Text converter produced them from `dp_3layer.txt` using eight
NPUs and two passes. The same pinned jsonizer invocation above produced
the corresponding streams. Each has metadata and 22 nodes. The ranks
have disjoint node IDs and the graphs include forks and joins, so the
set also exercises decoder behavior beyond the P16 exporter convention.

Run `shasum -a 256 -c SHA256SUMS` from `dp_3layer/` to check all 16 files.
