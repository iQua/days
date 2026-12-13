#!/usr/bin/env bash
# Live Metal retry demonstration for Days visualization.
# Starts the viewer HTTP server and `days-viz serve --live --backend metal`
# on `viz/recorder/retry.toml`, whose 10 MB flow exceeds Metal's stock
# 2,048-packet host queue near 6.15 ms, visibly erasing Attempt 0 via
# INVALIDATE (capacity restart) before Attempt 1 completes and confirms at END.
#
# Usage:
#   bash viz/recorder/demo-retry.sh [--open] [--exact] [--port PORT] \
#       [--viewer-port PORT] [--out FILE]
set -euo pipefail

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$script_dir/../.." && pwd)

days_viz="${DAYS_VIZ:-$root/target/release/days-viz}"
config="$root/viz/recorder/retry.toml"
recorder_port="${RECORDER_PORT:-8080}"
viewer_port="${VIEWER_PORT:-8079}"
headroom="${TAP_HEADROOM_BYTES:-16777216}"
out=""
open_browser=0
exact=0

usage() {
    cat <<'EOF'
Usage: bash viz/recorder/demo-retry.sh [OPTIONS]

Start a live Metal run that triggers one stock capacity retry visibly in the
Days browser viewer, while saving the confirmed-only winning recording (.dvz).

Options:
  --open               Open the viewer URL in the default browser (macOS)
  --exact              Stream exact per-round DVIZ v1 instead of sampled v2
  --port PORT          WebSocket port for days-viz serve (default: 8080)
  --viewer-port PORT   HTTP port for the browser viewer (default: 8079)
  --out FILE           Path for the confirmed-only .dvz (default: temp file)
  -h, --help           Show this help
EOF
}

while [ $# -gt 0 ]; do
    case "$1" in
        --open) open_browser=1; shift ;;
        --exact) exact=1; shift ;;
        --port) recorder_port=${2:?missing value for --port}; shift 2 ;;
        --viewer-port) viewer_port=${2:?missing value for --viewer-port}; shift 2 ;;
        --out) out=${2:?missing value for --out}; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "demo-retry.sh: unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
done

if [ ! -x "$days_viz" ]; then
    echo "demo-retry.sh: missing $days_viz" >&2
    echo "Build it first with:" >&2
    echo "  cargo build --locked --release --features viz,metal --bin days-viz" >&2
    exit 1
fi
if ! command -v node >/dev/null 2>&1; then
    echo "demo-retry.sh: node is required for the Days viewer" >&2
    exit 1
fi
if [ ! -d "$root/viz/viewer/node_modules" ]; then
    echo "demo-retry.sh: viewer dependencies not installed" >&2
    echo "Install them first with:" >&2
    echo "  (cd viz/viewer && npm ci)" >&2
    exit 1
fi

work_dir=$(mktemp -d "${TMPDIR:-/tmp}/days-demo-retry.XXXXXX")
if [ -z "$out" ]; then
    out="$work_dir/retry-winner.dvz"
fi
viewer_log="$work_dir/viewer.log"
recorder_log="$work_dir/recorder.log"
: >"$viewer_log"
: >"$recorder_log"
viewer_pid=""
recorder_pid=""

cleanup() {
    if [ -n "$recorder_pid" ]; then
        kill "$recorder_pid" 2>/dev/null || true
        wait "$recorder_pid" 2>/dev/null || true
    fi
    if [ -n "$viewer_pid" ]; then
        kill "$viewer_pid" 2>/dev/null || true
        wait "$viewer_pid" 2>/dev/null || true
    fi
    rm -f "$viewer_log" "$recorder_log"
    rmdir "$work_dir" 2>/dev/null || true
}
trap cleanup EXIT INT TERM

(
    cd "$root/viz/viewer"
    PORT="$viewer_port" exec node server.js
) >"$viewer_log" 2>&1 &
viewer_pid=$!

serve_args=(
    serve --live "$config"
    --backend metal
    --port "$recorder_port"
    --tap-headroom-bytes "$headroom"
    --out "$out"
)
if [ "$exact" -eq 1 ]; then
    serve_args+=(--exact)
fi

"$days_viz" "${serve_args[@]}" >/dev/null 2>"$recorder_log" &
recorder_pid=$!

wait_for_line() {
    local file=$1 prefix=$2 pid=$3 name=$4
    local deadline=$((SECONDS + 15))
    while [ "$SECONDS" -lt "$deadline" ]; do
        if grep -q "^$prefix" "$file" 2>/dev/null; then
            grep -m1 "^$prefix" "$file"
            return 0
        fi
        if ! kill -0 "$pid" 2>/dev/null; then
            echo "demo-retry.sh: $name exited early:" >&2
            cat "$file" >&2
            return 1
        fi
        sleep 0.05
    done
    echo "demo-retry.sh: timed out waiting for $name:" >&2
    cat "$file" >&2
    return 1
}

viewer_line=$(wait_for_line "$viewer_log" "Days viewer at " "$viewer_pid" "viewer")
recorder_line=$(wait_for_line "$recorder_log" "Serving " "$recorder_pid" "days-viz")

viewer_url=${viewer_line#"Days viewer at "}
ws_url=${recorder_line#"Serving "}
encoded_ws=$(node -e 'console.log(encodeURIComponent(process.argv[1]))' "$ws_url")
demo_url="${viewer_url}/?source=${encoded_ws}"

cat <<EOF
Days live Metal retry demo is ready.

  Open in Chrome:  $demo_url
  WebSocket feed:  $ws_url
  Confirmed .dvz:  $out

What happens when the browser connects (reload the tab to run again):
  1. Attempt 0 runs live on Metal (Tentative, ~32 windows over ~1.2 s) as
     Host 0's queue climbs toward Metal's stock 2,048-packet capacity.
  2. Near 6.15 ms simulated time, Host 0 needs slot 2,049. Metal discards
     Attempt 0 and sends INVALIDATE (capacity restart), erasing Attempt 0's
     tentative scene and counters in the browser.
  3. Attempt 1 restarts from round 0 with grown capacity (~52 windows over
     ~1.8 s) and switches to Confirmed at END (25,000 rounds, Scalar FNV
     0xf43af1fd310a3a6a).
  4. After END, the confirmed-only winning recording (never containing
     Attempt 0 or INVALIDATE) is atomically saved to:
       $out

To prove live equals replay on the saved file:
  node viz/viewer/test/live-replay.js --live "$ws_url" --replay "$out" --expect-retry 1
  # Or replay the saved file in Chrome via File, or:
  $days_viz serve "$out" --port 8081 --pace 10

Press Ctrl-C to stop both servers.
EOF

if [ "$open_browser" -eq 1 ] && command -v open >/dev/null 2>&1; then
    open "$demo_url"
fi

wait "$recorder_pid"
