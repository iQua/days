#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_BUILD_DIR
if [[ -e .lake/build || -e ../lean/.lake/build ]]; then
  # shellcheck source=snapshot.sh
  source ./snapshot.sh
  echo "Rebuilding project proofs in a fresh checkout"
  ./proofs/check.sh
  exit 0
fi
export CI=true
python3 -I groups.py generate
./extract.sh
(cd .. && python3 -I proofs/plant.py)
bash ../lean/scripts/scan-proof-sources.sh Proof ./*.lean ../tests ../lean/KernelAudit.lean
lake --no-cache build +Proof.Result +KernelAudit

# These three only read the finished build. Each has its own process group, so that nothing
# outlives this script, and its own log, printed below in a fixed order.
logs=$(mktemp -d "$PWD/target/check.XXXXXXXX")
names=(audit "witness checks" "fresh kernel replay of Proof.Result")
commands=("lake env lean Audit.lean" "python3 -I groups.py check"
  "lake env leanchecker --fresh --verbose Proof.Result")
jobs=()
trap 'for job in ${jobs[@]+"${jobs[@]}"}; do kill -- "-$job" 2> /dev/null || true; done; rm -rf "$logs"' EXIT
set -m
for i in "${!names[@]}"; do
  # shellcheck disable=SC2086
  (SECONDS=0; status=0; ${commands[i]} || status=$?; echo "$SECONDS" > "$logs/$i.time"; exit "$status") \
    < /dev/null > "$logs/$i.log" 2>&1 &
  jobs[i]=$!
done
set +m
failed=()
for i in "${!names[@]}"; do
  status=0
  wait "${jobs[i]}" || status=$?
  unset "jobs[i]"
  cat "$logs/$i.log"
  if [[ $status == 0 ]]; then
    echo "PASS ${names[i]} ($(< "$logs/$i.time") s)"
  else
    echo "FAIL ${names[i]} (exit $status)" >&2
    failed+=("${names[i]}")
  fi
done
if [[ ${#failed[@]} != 0 ]]; then
  printf 'Failed: %s\n' "${failed[@]}" >&2
  exit 1
fi
