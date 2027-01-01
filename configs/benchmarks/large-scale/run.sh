#!/usr/bin/env bash
# Runs the large-scale experiments of this directory. README.md explains every step.
# usage: ./run.sh check | build | test | calibrate | main | reference | status | pack
#
# Variables, with their defaults:
#   CARDS="0,1,2,3"     the cards to use, numbered as in nvidia-smi
#   WORKERS=<cores>     processor threads of the multicore engine in `reference`
#   SIZES="2048 4096"   the runs of `calibrate`
#   DIGEST=parallel     `both` adds the slow hash of the text form of the result
#   MIN_FREE_GB=20      a run is stopped when less host memory than this is free
#   REPEAT=1            repeats a failed step; only after we asked for it
set -u -o pipefail
export LC_ALL=C CUDA_DEVICE_ORDER=PCI_BUS_ID
unset CUDA_VISIBLE_DEVICES
cd "$(dirname "${BASH_SOURCE[0]}")" || exit 1
HERE=$PWD
REPO=$(cd ../../.. && pwd)
CARDS=${CARDS:-0,1,2,3}
SIZES=${SIZES:-2048 4096}
DIGEST=${DIGEST:-parallel}
MIN_FREE_GB=${MIN_FREE_GB:-20}
WORKERS=${WORKERS:-$(lscpu -p=core,socket | grep -v '^#' | sort -u | wc -l)}
REVISION=$(git -C "$REPO" rev-parse --short=12 HEAD) || exit 1
ROOT=$REPO/results/large-scale
OUT=$ROOT/$REVISION
DAYS=$REPO/target/release/days
# A network of 128 GPUs, stopped after 20 ms of simulated time, with packets under way.
SMOKE=(--exclusive-horizon-ns 20000000 --digest both "$REPO/tests/fixtures/aicb/smoke-simai.toml")
mkdir -p "$OUT" || exit 1

command -v cargo >/dev/null || PATH=$HOME/.cargo/bin:$PATH
if ! command -v nvcc >/dev/null; then
    for dir in "${CUDA_HOME:-}" "$HOME"/cuda* /usr/local/cuda /usr/local/cuda-13*; do
        [ -x "$dir/bin/nvcc" ] && PATH=$dir/bin:$PATH && break
    done
fi

# Results that are already known: result_fnv1a64, state_digest, rounds and events.
known() {
    case $1 in
        smoke) echo "269b758406d66123 9ea8524058972f34 31350 61454752" ;;
        2048) echo "85c4bc93a37cb5f1 e3a1f1d696907cdb 1513057 127824048560" ;;
        *) echo "- - - -" ;;
    esac
}

# Host memory in GB that must be free before a run: on the cards, and with the multicore engine.
host_need() {
    case $1 in
        cards-2048) echo 100 ;; cards-4096) echo 250 ;; cards-7168) echo 650 ;;
        cpu-7168) echo 300 ;; *) echo 8 ;;
    esac
}

now() { date '+%Y-%m-%d %H:%M:%S'; }
say() { echo "[$(now)] $*"; }
free_gb() { awk '/^MemAvailable/ {print int($2 * 1024 / 1000000000)}' /proc/meminfo; }
card_list() { echo "${CARDS//,/ }"; }
# The last value of `key=` in a log.
value() { grep -o "[ ^]$1=[^ ]*" "$2" | tail -1 | cut -d= -f2; }

# Stops the step before its next run, without calling it failed: the same command starts it again.
blocked() { say "NOT STARTED: $*"; echo blocked >"$OUT/$STEP.state"; exit 3; }

# nvidia-smi leaves out a card that does not exist, so the answers are counted.
cards_exist() {
    [ "$(nvidia-smi -i "$CARDS" --query-gpu=index --format=csv,noheader | grep -c '^[0-9]')" = "$(card_list | wc -w)" ]
}

cards_are_free() {
    local busy
    cards_exist || blocked "nvidia-smi does not find all of the cards $CARDS"
    busy=$(nvidia-smi -i "$CARDS" --query-compute-apps=gpu_bus_id,pid,process_name,used_memory --format=csv,noheader)
    [ -z "$busy" ] || blocked "another program uses a card (it was not touched): $busy"
}

inputs_are_ours() {
    (cd "$HERE" && sha256sum --quiet -c inputs.sha256) ||
        { say "FAILED: an input file differs from the repository"; return 1; }
}

machine_state() {
    now; uptime; grep -E '^(MemTotal|MemAvailable|SwapFree)' /proc/meminfo
    nvidia-smi --query-gpu=index,name,memory.used,memory.free,utilization.gpu,temperature.gpu,clocks.sm,power.draw --format=csv
    echo "programs on the cards:"
    nvidia-smi --query-compute-apps=gpu_bus_id,process_name,used_memory --format=csv,noheader
    echo "busiest programs (processor %, resident kB, name):"
    ps -eo pcpu,rss,comm --sort=-pcpu | head -12
}

# run_days NAME HOST_GB ARGUMENTS...: one run of the simulator in its own directory.
run_days() {
    local name=$1 need=$2 dir=$OUT/$1 pid gpu_pid code free stopped=
    shift 2
    if [ -f "$dir/exit-code" ]; then
        [ "$(cat "$dir/exit-code")" = 0 ] && { say "$name: already done"; return 0; }
        say "FAILED: $name failed before and is not repeated"; return 1
    fi
    [ -d "$dir" ] && { say "FAILED: $name was interrupted before and is not repeated"; return 1; }
    free=$(free_gb)
    [ "$free" -ge "$need" ] || blocked "$name needs $need GB of free host memory, and $free GB are free"
    mkdir -p "$dir"
    { echo "revision $(git -C "$REPO" rev-parse HEAD)"; git -C "$REPO" status --porcelain
      sha256sum "$DAYS" "$HERE"/{*.toml,*.txt,SimAI.conf}
      echo "command: days $*"; } >"$dir/what-ran.txt"
    machine_state >"$dir/machine-before.txt" 2>&1
    say "$name: started"
    (cd "$REPO" && exec "$DAYS" "$@") >"$dir/log" 2>&1 </dev/null &
    pid=$!
    nvidia-smi --query-gpu=timestamp,index,memory.used,utilization.gpu,clocks.sm,power.draw,temperature.gpu \
        --format=csv,nounits -l 1 >"$dir/gpu.csv" 2>&1 &
    gpu_pid=$!
    echo "time,available_gb,resident_kb,load" >"$dir/host.csv"
    while kill -0 "$pid" 2>/dev/null; do
        free=$(free_gb)
        echo "$(now),$free,$(awk '/^VmRSS/ {print $2}' "/proc/$pid/status" 2>/dev/null),$(cut -d' ' -f1 /proc/loadavg)" >>"$dir/host.csv"
        if [ "$free" -lt "$MIN_FREE_GB" ] && [ -z "$stopped" ]; then
            stopped="only $free GB of host memory were free (limit $MIN_FREE_GB GB)"
            kill -KILL "$pid" # our own run and nothing else
        fi
        sleep 1
    done
    wait "$pid" 2>/dev/null; code=$?
    kill "$gpu_pid" 2>/dev/null; wait "$gpu_pid" 2>/dev/null
    machine_state >"$dir/machine-after.txt" 2>&1
    [ -z "$stopped" ] || echo "stopped by run.sh: $stopped" >>"$dir/log"
    echo "$code" >"$dir/exit-code"
    grep -E '^(record=days_(plan|card|cards|result)|stopped by)' "$dir/log"
    if [ "$code" != 0 ]; then
        say "FAILED: $name ended with exit code $code. The last lines of its output:"; tail -5 "$dir/log"
        if grep -q "started again with larger arenas" "$dir/log"; then
            say "An arena on a card was too small, and the larger plan does not fit on the card." \
                "Starting the run again gives the same result. The log is kept in $dir"
        fi
        return 1
    fi
    say "$name: finished"
}

# correct NAME CASE: compares a finished run with the known result.
correct() {
    local log=$OUT/$1/log key want got bad=0
    # The three engines print the number of events under two names.
    set -- "$1" $(known "$2")
    [ "$3" != - ] || { say "$1: finished. There is no known result to compare it with"; return 0; }
    for key in result_fnv1a64:$2 state_digest:$3 rounds:$4 "events\|transitions":$5; do
        want=${key##*:} key=${key%:*}
        got=$(grep -o " \($key\)=[^ ]*" "$log" | tail -1 | cut -d= -f2)
        # The hash of the text form is printed with DIGEST=both only.
        [ "$key" = result_fnv1a64 ] && [ -z "$got" ] && continue
        [ "$want" = - ] || [ "$got" = "$want" ] ||
            { say "FAILED: $1 gives ${key%%\\*}=$got, and $want is correct"; bad=1; }
    done
    [ $bad = 0 ] && say "$1: the result is correct"
}

plan() { # SIZE: do the plans fit on the cards?
    cards_are_free
    run_days "plan-$1" "$(host_need "cards-$1")" --engine cuda --cuda-devices "$CARDS" --plan-only -q "$HERE/w$1.toml"
}

cards() { # SIZE: the run on the cards
    plan "$1" || return 1
    cards_are_free
    run_days "cards-$1" "$(host_need "cards-$1")" --engine cuda --cuda-devices "$CARDS" --digest "$DIGEST" "$HERE/w$1.toml"
}

step_check() {
    local bad=0 item gb smallest n fit=
    test_that() { if eval "$2"; then echo "ok       $1"; else echo "MISSING  $1"; bad=1; fi; }
    host_report >"$OUT/host-check.txt" 2>&1
    test_that "Linux on x86-64" '[ "$(uname -sm)" = "Linux x86_64" ]'
    for item in git gcc curl cargo nvcc nvidia-smi sha256sum; do
        test_that "$item" "command -v $item >/dev/null"
    done
    test_that "Rust 1.100 or newer" '[ "$(rustc --version 2>/dev/null | cut -d. -f2)" -ge 100 ] 2>/dev/null'
    test_that "nvcc 13 or newer" '[ "$(nvcc --version 2>/dev/null | grep -o "release [0-9]*" | cut -d" " -f2)" -ge 13 ] 2>/dev/null'
    test_that "NVIDIA driver 580 or newer" '[ "$(nvidia-smi --query-gpu=driver_version --format=csv,noheader | head -1 | cut -d. -f1)" -ge 580 ] 2>/dev/null'
    test_that "the cards $CARDS" cards_exist
    test_that "no other program on these cards" '[ -z "$(nvidia-smi -i "$CARDS" --query-compute-apps=pid --format=csv,noheader 2>&1)" ]'
    test_that "50 GB of free disk space" '[ "$(df -Pk "$REPO" | awk "NR == 2 {print int(\$4 * 1024 / 1000000000)}")" -ge 50 ]'
    n=$(card_list | wc -w)
    smallest=$(nvidia-smi -i "$CARDS" --query-gpu=memory.free --format=csv,noheader,nounits | sort -n | head -1)
    echo "free: $((${smallest:-0} * 1048576 / 1000000000)) GB on the fullest card, $(free_gb) GB of host memory"
    # Host memory, and the size of the plans of all cards together in GB, which the cards share.
    for item in 2048:57 4096:142 7168:295; do
        gb=${item#*:} item=${item%:*}
        [ "$(free_gb)" -ge "$(host_need "cards-$item")" ] &&
            [ $((${smallest:-0} * 1048576 / 1000000 * n)) -ge $((gb * 1000)) ] && fit="$fit $item"
    done
    echo "simulated GPUs that this machine can probably hold:${fit:- none}"
    [ -n "$fit" ] || { echo "MISSING  free memory for the smallest run"; bad=1; }
    [ $bad = 0 ]
}

step_build() {
    { rustc --version; cargo --version; nvcc --version; gcc --version | head -1; } >"$OUT/tools.txt" 2>&1
    (cd "$REPO" && cargo build --release --locked --features cuda --bin days) || return 1
    sha256sum "$DAYS"
}

step_test() {
    local card
    [ -x "$DAYS" ] || blocked "run ./run.sh build first"
    cards_are_free
    run_days test-cpu 8 --engine multicore --workers 8 "${SMOKE[@]}" && correct test-cpu smoke || return 1
    for card in $(card_list); do
        run_days "test-card-$card" 8 --engine cuda --cuda-devices "$card" "${SMOKE[@]}" &&
            correct "test-card-$card" smoke || return 1
    done
    run_days test-all-cards 8 --engine cuda --cuda-devices "$CARDS" "${SMOKE[@]}" && correct test-all-cards smoke
}

step_calibrate() {
    local size
    [ "$(cat "$OUT/test.state" 2>/dev/null)" = "done" ] || blocked "run ./run.sh test first"
    for size in $SIZES; do cards "$size" && correct "cards-$size" "$size" || return 1; done
}

step_main() {
    [ "$(cat "$OUT/test.state" 2>/dev/null)" = "done" ] || blocked "run ./run.sh test first"
    cards 7168 && correct cards-7168 7168
}

step_reference() {
    local a b
    [ -x "$DAYS" ] || blocked "run ./run.sh build first"
    run_days cpu-7168 "$(host_need cpu-7168)" --engine multicore --workers "$WORKERS" --digest "$DIGEST" "$HERE/w7168.toml" || return 1
    a=$(value state_digest "$OUT/cpu-7168/log") b=$(value state_digest "$OUT/cards-7168/log" 2>/dev/null)
    [ -n "$b" ] || { say "there is no finished run on the cards to compare with"; return 0; }
    [ "$a" = "$b" ] && say "the processors and the cards give the same result" ||
        { say "FAILED: the processors give $a and the cards $b"; return 1; }
}

# The step itself, detached from the terminal.
work() {
    local run
    echo "running $$ $(date +%s)" >"$OUT/$STEP.state"
    inputs_are_ours && "step_$STEP"
    if [ $? = 0 ]; then
        say "STEP $STEP: DONE"; echo "done" >"$OUT/$STEP.state"
    elif [ "$STEP" = check ]; then
        say "STEP check: FAILED. When the parts above that say MISSING are there, run it again."
        echo failed >"$OUT/$STEP.state"
    else
        say "STEP $STEP: FAILED. Please change nothing, run ./run.sh pack and send us the archive."
        echo failed >"$OUT/$STEP.state"
    fi
}

state() { # STEP: done, failed, blocked, running, interrupted or not started
    local word pid since
    read -r word pid since 2>/dev/null <"$OUT/$1.state" || { echo "not started"; return; }
    if [ "$word" = running ] && ! grep -qa "run.sh" "/proc/$pid/cmdline" 2>/dev/null; then word=interrupted; fi
    [ "$word" = running ] && word="running for $((($(date +%s) - since) / 60)) minutes"
    echo "$word"
}

start() {
    local other run pid
    for other in check build test calibrate main reference; do
        case $(state "$other") in running*) echo "The step $other is still running. See ./run.sh status"; exit 1 ;; esac
    done
    case $(state "$STEP") in
        done) [ "$STEP" = check ] || { echo "STEP $STEP: DONE (it was finished before)"; exit 0; } ;;
        failed | interrupted)
            [ "$STEP" = check ] || [ -n "${REPEAT:-}" ] ||
                { echo "The step $STEP failed or was interrupted. Please run ./run.sh pack and send us the archive."; exit 1; }
            for run in "$OUT"/*/; do
                [ "$(cat "$run/exit-code" 2>/dev/null)" = 0 ] || [ ! -d "$run" ] ||
                    case $run in *.old-*) ;; *) mv "$run" "${run%/}.old-$(date +%s)" ;; esac
            done ;;
    esac
    : >>"$OUT/$STEP.log"
    local from=$(($(wc -l <"$OUT/$STEP.log") + 1))
    setsid nohup "$HERE/run.sh" --work "$STEP" </dev/null >>"$OUT/$STEP.log" 2>&1 &
    pid=$!
    echo "The step continues when this terminal is closed or Ctrl-C is pressed; ./run.sh status shows it."
    tail -n "+$from" -f --pid="$pid" -s 1 "$OUT/$STEP.log"
    [ "$(cat "$OUT/$STEP.state")" = "done" ]
}

show_status() {
    local other run last
    echo "revision $REVISION, cards $CARDS"
    for other in check build test calibrate main reference; do printf '%-10s %s\n' "$other" "$(state "$other")"; done
    for run in "$OUT"/*/; do
        [ -d "$run" ] || continue
        last=$(tail -1 "$run/host.csv" 2>/dev/null)
        printf '  %-16s %s\n' "$(basename "$run")" "exit code $(cat "$run/exit-code" 2>/dev/null || echo "none yet, last sample $last")"
    done
    echo "free host memory: $(free_gb) GB"
    nvidia-smi -i "$CARDS" --query-gpu=index,memory.used,utilization.gpu --format=csv
}

pack() {
    local archive
    archive=$REPO/results/days-large-scale-$(date +%Y%m%d-%H%M%S).tar.gz
    show_status >"$OUT/status.txt" 2>&1
    # 1 says that a file grew while it was read, which happens during a run.
    tar -czf "$archive" -C "$REPO/results" large-scale || [ $? = 1 ] || exit 1
    echo "Please send us this file ($(du -h "$archive" | cut -f1)):"
    echo "$archive"
}

# What the machine is. Reads only.
host_report() {
    section() { echo; echo "== $1"; }
    section system;    date; uname -srm; grep PRETTY_NAME /etc/os-release; ldd --version | head -1; uptime
    section cpu;       lscpu | grep -E '^(Architecture|CPU\(s\)|Model name|Thread|Core|Socket|NUMA|CPU max|L3)'
    section memory;    free -g; grep -i -E 'huge' /proc/meminfo | head -4
    section limits;    ulimit -a | grep -E 'locked|virtual|open files|processes'; nproc; cat /sys/fs/cgroup/memory.max 2>/dev/null
    section disk;      df -h "$HOME" /tmp 2>/dev/null
    section gpu;       nvidia-smi
    section gpu-list;  nvidia-smi --query-gpu=index,name,memory.total,memory.free,ecc.mode.current,persistence_mode,mig.mode.current,compute_mode,power.limit,clocks.max.sm,driver_version --format=csv
    section gpu-links; nvidia-smi topo -m
    section gpu-jobs;  nvidia-smi --query-compute-apps=gpu_uuid,process_name,used_memory --format=csv
    section tools;     for t in nvcc gcc g++ clang rustc cargo git python3 numactl tmux docker srun; do printf '%-9s %s\n' "$t" "$(command -v $t || echo missing)"; done
    nvcc --version 2>/dev/null | tail -2; gcc --version 2>/dev/null | head -1; rustc --version 2>/dev/null
    ls -d /usr/local/cuda* /opt/cuda* 2>/dev/null
    section network;   for u in https://github.com https://static.rust-lang.org https://index.crates.io/config.json https://developer.download.nvidia.com; do printf '%s ' "$u"; curl -sS -m 10 -o /dev/null -w '%{http_code}\n' "$u" || echo "no access"; done
}

STEP=${1:-}
case $STEP in
    check | build | test | calibrate | main | reference) start ;;
    --work) STEP=$2; work ;;
    status) show_status ;;
    pack) pack ;;
    *) sed -n 's/^# usage: /usage: /p' "$HERE/run.sh"; exit 2 ;;
esac
