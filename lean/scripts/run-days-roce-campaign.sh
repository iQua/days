#!/usr/bin/env bash
# RoCE queue-pair LeanGuard campaign. ACKs and NACKs echo ECN marks instead of sending
# a separate CNP. The checker joins Mellanox-form controller rows to the sender rows
# that produce them. Each accept fixture, reject fixture and awk mutation has an exact
# expected verdict. tests/leanguard_fixture_regeneration.rs writes the executor traces.
#
# Optional: ROCE_TRACE_DIR=<dir> also checks every executor trace triple
# <name>.roce_sender.csv / <name>.roce_receiver.csv / <name>.dcqcn.csv found there
# (with <name>.horizon_ns as --horizon-ns, and <name>.stop_time_ns holding the image's stop time,
# when present). These traces must pass the same strict sender format checks as the committed
# fixtures.
# Optional: ADE_TRACE_DIR=<dir> does the same with <name>.stop_time_ns required; sender logs above
# ADE_TRACE_MAX_BYTES (default 64 MiB) are skipped.
#
# Receiver CSV columns in roce_receiver_transitions_csv
#   1 time_ns  2 event_phase  3 event_origin_node  4 event_origin_sequence  5 node_id  6 flow_id
#   7 total_bytes  8 ack_every_packets  9 nack_interval_ns  10 duplicate_ack  11 ack_size_bytes
#   12 packet_psn  13 packet_bytes  14 packet_sent_time_ns  15 packet_retransmission
#   16 packet_ce  17 action  18 feedback_acknowledgment  19 feedback_payload  20 feedback_ce_echo
#   21 before_expected_psn  22 before_packets_since_ack  23 before_last_nack_psn
#   24 before_last_nack_time_ns
#   25 after_expected_psn  26 after_packets_since_ack  27 after_last_nack_psn
#   28 after_last_nack_time_ns
#
# The mutations of a trace name their columns instead (roce_sender_transitions_csv).
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_roce_check

checker="$lean_dir/.lake/build/bin/days_roce_check"
fixture_dir="$lean_dir/fixtures/days/protocols"
failures=0
checked=0
mutations=0
mutations_caught=0

check_case() {
  local label="$1"
  local expected_exit="$2"
  local expected_output="$3"
  shift 3
  checked=$((checked + 1))

  set +e
  actual_output="$("$checker" "$@" 2>&1)"
  actual_exit=$?
  set -e

  if [[ "$actual_exit" != "$expected_exit" || "$actual_output" != "$expected_output" ]]; then
    echo "fixture failed: $label" >&2
    echo "expected exit: $expected_exit" >&2
    echo "actual exit:   $actual_exit" >&2
    echo "expected output: $expected_output" >&2
    echo "actual output:   $actual_output" >&2
    failures=$((failures + 1))
    return 1
  fi
  echo "ok: $label"
}

expected_case() {
  local label="$1"
  local expected="$2"
  shift 2
  local expected_exit
  local expected_output
  expected_exit="$(sed -n '1s/^exit=//p' "$expected")"
  expected_output="$(sed '1d' "$expected")"
  check_case "$label" "$expected_exit" "$expected_output" "$@" || true
}

campaign_tmp="$(mktemp -d)"
trap 'rm -rf "$campaign_tmp"' EXIT

# External executor traces use the same strict checks. ROCE_TRACE_DIR:
# every <name>.roce_sender.csv with <name>.roce_receiver.csv and <name>.dcqcn.csv, and, when
# present, <name>.horizon_ns (--horizon-ns) and <name>.stop_time_ns.
# ADE_TRACE_DIR: the same with <name>.stop_time_ns required, and sender logs
# above ADE_TRACE_MAX_BYTES (default 64 MiB) skipped and named, so a multi-GB log is run on purpose.
run_external_traces() {
  local sender_csv
  local base
  local options
  if [[ -n "${ROCE_TRACE_DIR:-}" ]]; then
    for sender_csv in "$ROCE_TRACE_DIR"/*.roce_sender.csv; do
      [[ -e "$sender_csv" ]] || continue
      base="${sender_csv%.roce_sender.csv}"
      options=()
      if [[ -e "$base.horizon_ns" ]]; then options+=(--horizon-ns "$(cat "$base.horizon_ns")"); fi
      if [[ -e "$base.stop_time_ns" ]]; then options+=("$(cat "$base.stop_time_ns")"); fi
      check_case "external/$(basename "$base")" 0 "ACCEPT" \
        trace "$sender_csv" "$base.roce_receiver.csv" "$base.dcqcn.csv" \
        ${options[@]+"${options[@]}"} || true
    done
  fi
  if [[ -n "${ADE_TRACE_DIR:-}" ]]; then
    for sender_csv in "$ADE_TRACE_DIR"/*.roce_sender.csv; do
      [[ -e "$sender_csv" ]] || continue
      base="${sender_csv%.roce_sender.csv}"
      if (( $(wc -c < "$sender_csv") > ${ADE_TRACE_MAX_BYTES:-67108864} )); then
        echo "skipped (size): external/$(basename "$base")"
        continue
      fi
      options=()
      if [[ -e "$base.horizon_ns" ]]; then options+=(--horizon-ns "$(cat "$base.horizon_ns")"); fi
      check_case "external/$(basename "$base")" 0 "ACCEPT" \
        trace "$sender_csv" "$base.roce_receiver.csv" "$base.dcqcn.csv" \
        ${options[@]+"${options[@]}"} "$(cat "$base.stop_time_ns")" || true
    done
  fi
  return 0
}
if [[ -n "${DAYS_ROCE_CAMPAIGN_NESTED:-}" ]]; then
  run_external_traces
  echo "Days RoCE campaign checks (external traces only): $checked"
  exit "$failures"
fi

# mutate_receiver <label> <source.csv> <awk program> <expected output> [expected exit]
mutate_receiver() {
  local label="$1"
  local source="$2"
  local program="$3"
  local expected_output="$4"
  local expected_exit="${5:-1}"
  local mutated="$campaign_tmp/receiver.csv"
  awk -F, -v OFS=, "$program" "$source" > "$mutated"
  mutations=$((mutations + 1))
  if check_case "receiver/$label" "$expected_exit" "$expected_output" receiver "$mutated"; then
    mutations_caught=$((mutations_caught + 1))
  fi
}

# --- Receiver: accept and committed reject fixtures -------------------------------------------
for csv in "$fixture_dir"/roce_receiver_*_accept.csv "$fixture_dir"/roce_receiver_*_reject.csv; do
  [[ -e "$csv" ]] || continue
  expected_case "$(basename "$csv")" "${csv%.csv}.expected" receiver "$csv"
done

# --- Receiver: mutations of roce_receiver_rules_accept.csv ------------------------------------
# Rows (NR): 2 t100 f3 in-order below cadence; 3 t150 f5 first NACK; 4 t200 f3 CE, cadence ACK
# echoing it; 5 t250 f5 NACK at the interval edge; 6 t260 f5 in-order; 7 t270 f5 NACK for a new
# frontier; 8 t280 f5 silent duplicate; 9 t300 f3 first NACK, echoing CE; 10 t350 f5 in-order;
# 11 t360 f5 CE, ACK at the end echoing it; 12 t400 f3 NACK suppressed; 13 t600 f3 in-order;
# 14 t700 f3 CE, cadence ACK echoing it; 15 t800 f3 duplicate ACK; 16 t900 f3 last ACK.
rules="$fixture_dir/roce_receiver_rules_accept.csv"

mutate_receiver "nack-inside-suppression-interval" "$rules" \
  'NR == 12 { $17 = "nack"; $18 = 2000; $19 = 100; $28 = 400 } { print }' \
  'REJECT: line 12: RoCE receiver action mismatch'
mutate_receiver "nack-suppressed-at-interval-edge" "$rules" \
  'NR == 5 { $17 = "nack_suppressed"; $18 = ""; $19 = ""; $28 = 150 } { print }' \
  'REJECT: line 5: RoCE receiver action mismatch'
mutate_receiver "nack-suppressed-for-new-frontier" "$rules" \
  'NR == 7 { $17 = "nack_suppressed"; $18 = ""; $19 = ""; $26 = 1; $27 = 0; $28 = 250 } { print }' \
  'REJECT: line 7: RoCE receiver action mismatch'
mutate_receiver "missing-ack-at-end" "$rules" \
  'NR == 16 { $17 = "none"; $18 = ""; $19 = ""; $26 = 1 } { print }' \
  'REJECT: line 16: RoCE receiver action mismatch'
mutate_receiver "ack-before-cadence" "$rules" \
  'NR == 2 { $17 = "ack"; $18 = 1000; $19 = 4; $26 = 0 } { print }' \
  'REJECT: line 2: RoCE receiver action mismatch'
mutate_receiver "missing-cadence-ack" "$rules" \
  'NR == 14 { $17 = "none"; $18 = ""; $19 = "" } { print }' \
  'REJECT: line 14: RoCE receiver action mismatch'
mutate_receiver "duplicate-acked-when-disabled" "$rules" \
  'NR == 8 { $17 = "duplicate_ack"; $18 = 1000; $19 = 40 } { print }' \
  'REJECT: line 8: RoCE receiver action mismatch'
mutate_receiver "duplicate-dropped-when-enabled" "$rules" \
  'NR == 15 { $17 = "none"; $18 = ""; $19 = "" } { print }' \
  'REJECT: line 15: RoCE receiver action mismatch'
mutate_receiver "ack-above-frontier" "$rules" \
  'NR == 4 { $18 = 3000 } { print }' \
  'REJECT: line 4: RoCE feedback acknowledgment mismatch'
mutate_receiver "nack-not-at-frontier" "$rules" \
  'NR == 9 { $18 = 3000 } { print }' \
  'REJECT: line 9: RoCE feedback acknowledgment mismatch'
mutate_receiver "frontier-not-advanced" "$rules" \
  'NR == 13 { $25 = 2000 } { print }' \
  'REJECT: line 13: RoCE receiver after-state mismatch'
mutate_receiver "frontier-advanced-on-out-of-order" "$rules" \
  'NR == 9 { $25 = 4000 } { print }' \
  'REJECT: line 9: RoCE receiver after-state mismatch'
mutate_receiver "cadence-not-reset-by-nack" "$rules" \
  'NR == 7 { $26 = 2 } { print }' \
  'REJECT: line 7: RoCE receiver after-state mismatch'
mutate_receiver "suppressed-nack-moves-mark" "$rules" \
  'NR == 12 { $28 = 400 } { print }' \
  'REJECT: line 12: RoCE receiver after-state mismatch'
# An ACK or NACK echoes the CE mark of the packet that triggered it.
echo_mismatch="RoCE feedback CE echo is not the arriving packet's CE mark (or is present without feedback)"
mutate_receiver "echo-without-ce" "$rules" \
  'NR == 4 { $16 = 0 } { print }' \
  "REJECT: line 4: $echo_mismatch"
mutate_receiver "ce-not-echoed" "$rules" \
  'NR == 14 { $20 = 0 } { print }' \
  "REJECT: line 14: $echo_mismatch"
mutate_receiver "nack-echo-missing" "$rules" \
  'NR == 9 { $20 = "" } { print }' \
  "REJECT: line 9: $echo_mismatch"
mutate_receiver "echo-without-feedback" "$rules" \
  'NR == 2 { $20 = 0 } { print }' \
  "REJECT: line 2: $echo_mismatch"
mutate_receiver "echo-on-suppressed-nack" "$rules" \
  'NR == 12 { $20 = 1 } { print }' \
  "REJECT: line 12: $echo_mismatch"
mutate_receiver "ack-allocated-out-of-order" "$rules" \
  'NR == 4 { $19 = 1 } { print }' \
  'REJECT: line 4: RoCE receiver payloads out of allocation order (node_id=4)'
mutate_receiver "state-splice" "$rules" \
  'NR == 10 { $21 = 1500 } { print }' \
  'REJECT: line 10: RoCE receiver state discontinuity (node_id=4, flow_id=5)'
mutate_receiver "config-splice" "$rules" \
  'NR == 14 { $9 = 999 } { print }' \
  'REJECT: line 14: RoCE receiver config discontinuity (node_id=4, flow_id=3)'
mutate_receiver "initial-state-splice" "$rules" \
  'NR == 2 { $22 = 1; $26 = 2 } { print }' \
  'REJECT: line 2: RoCE receiver first state is not initial (node_id=4, flow_id=3)'
mutate_receiver "packet-beyond-total" "$rules" \
  'NR == 16 { $13 = 2000 } { print }' \
  'REJECT: line 16: RoCE data packet extends beyond the queue pair'"'"'s total bytes'
mutate_receiver "arrival-before-send" "$rules" \
  'NR == 2 { $14 = 101 } { print }' \
  'REJECT: line 2: RoCE data packet arrives before it was sent'
mutate_receiver "typed-arrival-phase" "$rules" \
  'NR == 2 { $2 = 1 } { print }' \
  'REJECT: line 2: RoCE data arrival must have phase 0'
mutate_receiver "zero-ack-cadence" "$rules" \
  'NR == 2 { $8 = 0 } { print }' \
  'REJECT: line 2: invalid RoCE receiver configuration'
mutate_receiver "duplicate-key" "$rules" \
  'NR == 4 { $1 = 150; $2 = 0; $3 = 2; $4 = 0 } { print }' \
  'REJECT: line 4: duplicate or backward canonical event key'
mutate_receiver "u64-parser-bound" "$rules" \
  'NR == 2 { $14 = "18446744073709551616" } { print }' \
  "line 2: value exceeds u64: '18446744073709551616'" 2
mutate_receiver "half-blank-nack-mark" "$rules" \
  'NR == 4 { $27 = 7 } { print }' \
  'line 4: after_last_nack_psn and after_last_nack_time_ns must be both present or both blank' 2

# --- Traces of the executor --------------------------------------------------------------------
# Each trace has sender, receiver and controller logs and a .stop_time_ns file. A prefix also has a
# .horizon_ns file and includes only events strictly before that time. RoCE collective traces also
# supply a progress log (.collective.csv).
# witness: tests/roce_witness.toml, one pair with two packets. stopped: the same run, cut before the
# next turn of its sender. window and window_timeout: closed windows, also ones that a rate cut
# shrinks, and timeouts. hostpfc: host-link PFC. nocc: pairs without congestion control.
trace_base() {
  echo "$fixture_dir/roce_trace_$1_executor_accept"
}

# check_trace <label> <expected exit> <expected output> <trace> <sender> <receiver> <dcqcn>
#   <collective or "">
check_trace() {
  local base
  base="$(trace_base "$4")"
  local options=()
  [[ -e "$base.horizon_ns" ]] && options+=(--horizon-ns "$(cat "$base.horizon_ns")")
  [[ -n "$8" ]] && options+=(--collective "$8")
  check_case "$1" "$2" "$3" trace "$5" "$6" "$7" ${options[@]+"${options[@]}"} \
    "$(cat "$base.stop_time_ns")"
}

for sender_csv in "$fixture_dir"/roce_trace_*_executor_accept.sender.csv; do
  base="${sender_csv%.sender.csv}"
  name="$(basename "$base")"
  name="${name#roce_trace_}"
  name="${name%_executor_accept}"
  collective=""
  [[ -e "$base.collective.csv" ]] && collective="$base.collective.csv"
  check_trace "$name" 0 "ACCEPT" "$name" "$sender_csv" "$base.receiver.csv" "$base.dcqcn.csv" \
    "$collective" || true
done

# The awk programs below name their columns: `$c["rate_bps"]`.
named='NR == 1 { for (i = 1; i <= NF; i++) c[$i] = i; print; next }'
columns='NR == 1 { for (i = 1; i <= NF; i++) c[$i] = i; next }'
# row <trace> <role> <condition>: the first line that meets the condition.
row() {
  local line
  line="$(awk -F, "$columns $3 { print NR; exit }" "$(trace_base "$1").$2.csv")"
  if [[ -z "$line" ]]; then
    echo "no $2 row of $1 meets: $3" >&2
    exit 1
  fi
  echo "$line"
}
# mutate <label> <trace> <sender|receiver|dcqcn|collective> <awk program> <expected output>
#   [<expected exit>]
mutate() {
  local base
  base="$(trace_base "$2")"
  local role="$3"
  local sender="$base.sender.csv"
  local receiver="$base.receiver.csv"
  local dcqcn="$base.dcqcn.csv"
  local collective=""
  local mutated="$campaign_tmp/$role.csv"
  awk -F, -v OFS=, "$named $4 { print }" "$base.$role.csv" > "$mutated"
  case "$role" in
    sender) sender="$mutated" ;;
    receiver) receiver="$mutated" ;;
    dcqcn) dcqcn="$mutated" ;;
    collective) collective="$mutated" ;;
  esac
  mutations=$((mutations + 1))
  if cmp -s "$mutated" "$base.$role.csv"; then
    echo "fixture failed: $2/$1 (the mutation changes nothing)" >&2
    failures=$((failures + 1))
  elif check_trace "$2/$1" "${6:-1}" "$5" "$2" "$sender" "$receiver" "$dcqcn" "$collective"; then
    mutations_caught=$((mutations_caught + 1))
  fi
}

# --- Sender: the pair of tests/roce_witness.toml ------------------------------------------------
# Rows (NR): 2 t0 first tick, waits at the card; 3 t0 frame, PSN 0, closes the window; 4 t30000
# timeout, waits; 5 t30000 the frame again; 6 t34048 ACK 1000 with an echo opens the window: tick at
# 38000, a packet time after the last frame; 7 t38000 tick: the rate was cut to 0.75 Gb/s, so the
# turn is at 40667; 8 t40667 tick, waits; 9 t40667 last frame; 10 t64048 ACK 1000 again; 11 t68048
# ACK 1500, finished. DCQCN rows: 2 the feedback at 34048; 3 the cut at 38000; 4 an increase at
# 40667; 5 the feedback at 64048; 6 the freeze at 68048.
after='REJECT: sender: line %s: RoCE sender after-state mismatch'
mismatch() {
  # shellcheck disable=SC2059
  printf "$after" "$1"
}
# Go-back-N.
mutate "timeout-does-not-rewind" witness sender 'NR == 4 { $c["after_next_psn"] = 1000 }' "$(mismatch 4)"
mutate "timeout-not-rearmed" witness sender 'NR == 4 { $c["after_rto_deadline_ns"] = 30000 }' "$(mismatch 4)"
mutate "timeout-before-deadline" witness sender 'NR == 4 { $c["time_ns"] = 29999 }' \
  'REJECT: sender: line 4: RoCE timeout fires without an armed deadline at this time'
mutate "ack-not-applied" witness sender 'NR == 6 { $c["input_acknowledgment"] = 0 }' "$(mismatch 6)"
mutate "ack-above-frontier" witness sender 'NR == 6 { $c["input_acknowledgment"] = 1500 }' \
  "REJECT: sender: line 6: RoCE acknowledgment above the sender's high-water mark"
mutate "rto-not-disarmed-at-completion" witness sender 'NR == 11 { $c["after_rto_deadline_ns"] = 98048 }' \
  'REJECT: sender: line 11: invalid RoCE sender after-state'
mutate "completion-not-finished" witness sender 'NR == 11 { $c["after_status"] = "blocked" }' \
  'REJECT: sender: line 11: RoCE sender after-status disagrees with its state'
mutate "retransmission-counted-as-fresh" witness sender \
  'NR == 5 { $c["after_bytes_emitted"] = 1500; $c["after_packets_emitted"] = 2 }' "$(mismatch 5)"
mutate "retransmission-bit-cleared" witness sender 'NR == 5 { $c["emitted_retransmission"] = 0 }' \
  'REJECT: sender: line 5: RoCE emission mismatch'
mutate "retransmission-from-wrong-psn" witness sender 'NR == 9 { $c["emitted_psn"] = 0 }' \
  'REJECT: sender: line 9: RoCE emission mismatch'
mutate "emission-not-packet-size" witness sender 'NR == 9 { $c["emitted_bytes"] = 1000 }' \
  'REJECT: sender: line 9: RoCE emission mismatch'
# The turn: the last frame plus a packet time at the present rate.
mutate "waits-before-its-turn" witness sender \
  'NR == 7 { $c["after_pacer"] = "waiting"; $c["after_next_tick_ns"] = "" }' "$(mismatch 7)"
mutate "turn-at-the-old-rate" witness sender 'NR == 7 { $c["after_next_tick_ns"] = 38001 }' "$(mismatch 7)"
mutate "rests-with-an-open-window" witness sender \
  'NR == 6 { $c["after_pacer"] = "parked"; $c["after_next_tick_ns"] = ""; $c["after_status"] = "blocked" }' \
  "$(mismatch 6)"
mutate "tick-with-a-closed-window" witness sender \
  'NR == 3 { $c["after_pacer"] = "armed"; $c["after_next_tick_ns"] = 8000; $c["after_status"] = "scheduled" }' \
  "$(mismatch 3)"
mutate "frame-does-not-move-the-turn" witness sender 'NR == 5 { $c["after_last_frame_ns"] = 0 }' "$(mismatch 5)"
mutate "frame-without-duration" witness sender 'NR == 3 { $c["end_ns"] = 0 }' \
  'REJECT: sender: line 3: RoCE frame ends no later than it starts'
mutate "tick-emits" witness sender \
  'NR == 7 { $c["emitted"] = 1; $c["emitted_psn"] = 1000; $c["emitted_bytes"] = 500; $c["emitted_retransmission"] = 0; $c["emitted_payload"] = 20; $c["end_ns"] = 42000 }' \
  'REJECT: sender: line 7: RoCE emission present iff the row is a frame'
mutate "tick-at-another-time" witness sender 'NR == 7 { $c["time_ns"] = 37000 }' \
  'REJECT: sender: line 7: RoCE tick of a pacer not armed for this time'
mutate "tick-with-the-phase-of-an-arrival" witness sender 'NR == 7 { $c["event_phase"] = 0 }' \
  'REJECT: sender: line 7: RoCE pacing tick must have phase 1'
mutate "frame-with-the-phase-of-a-timer" witness sender 'NR == 9 { $c["event_phase"] = 1 }' \
  'REJECT: sender: line 9: RoCE frame must have phase 2'
mutate "waiting-sender-names-a-tick" witness sender 'NR == 2 { $c["after_next_tick_ns"] = 5 }' \
  "sender: line 2: RoCE pacer 'waiting' names a tick" 2
# Continuity.
mutate "state-splice" witness sender 'NR == 10 { $c["before_snd_una"] = 0 }' \
  'REJECT: sender: line 10: RoCE sender state discontinuity (node_id=0, flow_id=0)'
mutate "config-splice" witness sender 'NR == 8 { $c["rto_ns"] = 30001 }' \
  'REJECT: sender: line 8: RoCE sender config discontinuity (node_id=0, flow_id=0)'
mutate "class-splice" witness sender 'NR == 8 { $c["data_class"] = 4 }' \
  'REJECT: sender: line 8: RoCE data_class discontinuity (node_id=0, flow_id=0)'
mutate "class-out-of-range" witness sender 'NR == 2 { $c["data_class"] = 8 }' \
  "sender: line 2: data_class exceeds 7: '8'" 2
mutate "initial-state-splice" witness sender 'NR == 2 { $c["before_last_frame_ns"] = 1 }' \
  'REJECT: sender: line 2: RoCE sender first state is not initial (node_id=0, flow_id=0)'
mutate "first-tick-lost" witness sender 'NR == 2 { next }' \
  'REJECT: sender: line 2: RoCE sender first state is not initial (node_id=0, flow_id=0)'
mutate "duplicate-key" witness sender 'NR == 3 { $c["event_phase"] = 1; $c["event_origin_sequence"] = 0 }' \
  'REJECT: sender: line 3: duplicate or backward canonical event key'
mutate "payload-allocation-order" witness sender 'NR == 5 { $c["emitted_payload"] = 8 }' \
  'REJECT: sender: line 5: RoCE sender payloads out of allocation order (node_id=0)'
mutate "u64-parser-bound" witness sender 'NR == 2 { $c["rate_bps"] = "18446744073709551616" }' \
  "sender: line 2: value exceeds u64: '18446744073709551616'" 2
# Each sender transition against the controller's rows.
line="$(row window_prefix sender '$c["input_ce_echo"] == "0" && $c["after_snd_una"] + 0 < $c["total_bytes"] + 0')"
read -r node flow <<<"$(awk -F, "$columns NR == $line"' { print $c["node_id"], $c["flow_id"] }' "$(trace_base window_prefix).sender.csv")"
mutate "echo-without-feedback-row" window_prefix sender "NR == $line"' { $c["input_ce_echo"] = 1 }' \
  "REJECT: sender: line $line: RoCE ACK or NACK echoes CE on an incomplete queue pair but has no DCQCN feedback row (node_id=$node, flow_id=$flow)"
mutate "rate-not-the-controllers" witness sender 'NR == 7 { $c["rate_bps"] = 1000000000 }' \
  "REJECT: sender: line 7: RoCE rate differs from the DCQCN controller's current rate"
mutate "feedback-row-without-echo" witness sender 'NR == 6 { $c["input_ce_echo"] = 0 }' \
  'REJECT: dcqcn: line 2: DCQCN row at a RoCE transition that brings no ECN echo, completion or due rate instant (node_id=0, flow_id=0)'
mutate "echo-on-a-tick" witness sender 'NR == 7 { $c["input_ce_echo"] = 0 }' \
  'REJECT: sender: line 7: RoCE input_ce_echo present iff the row is an ACK or NACK'
mutate "ack-without-echo-column-value" witness sender 'NR == 6 { $c["input_ce_echo"] = "" }' \
  'REJECT: sender: line 6: RoCE input_ce_echo present iff the row is an ACK or NACK'
mutate "initial-rate-not-the-controllers" witness sender \
  '{ $c["initial_rate_bps"] = 900000000 } NR <= 6 { $c["rate_bps"] = 900000000 }' \
  "REJECT: dcqcn: line 2: DCQCN initial rate differs from the queue pair's initial_rate_bps (node_id=0, flow_id=0)"
mutate "maximum-rate-not-the-controllers" witness sender '{ $c["maximum_rate_bps"] = 1000000001 }' \
  "REJECT: dcqcn: line 2: DCQCN maximum rate differs from the queue pair's maximum_rate_bps (node_id=0, flow_id=0)"
# The cut at 38000 folded into the next row: the controller log stays consistent on its own terms,
# but the tick at 38000 reads a rate that the controller had not cut.
mutate "due-cut-without-row" witness dcqcn \
  'NR == 3 { for (n in c) if (n ~ /^before_/ || n ~ /^(alpha_ticks|increase_fires|decrease_cuts)$/) held[n] = $c[n]; next }
   NR == 4 { for (n in held) if (n ~ /^before_/) $c[n] = held[n]; else $c[n] += held[n] }' \
  'REJECT: sender: line 7: RoCE transition has no DCQCN row although a controller rate instant is due before 38001 (node_id=0, flow_id=0)'
mutate "completion-without-freeze-row" witness dcqcn 'NR == 6 { next }' \
  'REJECT: sender: line 11: RoCE ACK completes the queue pair but has no DCQCN row freezing its controller (node_id=0, flow_id=0)'
mutate "controller-row-at-no-sender-row" witness dcqcn 'NR == 3 { $c["event_origin_sequence"] = 8 }' \
  'REJECT: dcqcn: line 3: DCQCN row of a queue pair at no sender row of the pair at its event key (node_id=0, flow_id=0)'

# --- The stop time ------------------------------------------------------------------------------
# Row 7: the tick at 38000 finds that the turn, 40667, is after the stop time, 40000.
mutate "tick-set-after-the-stop" stopped sender \
  'NR == 7 { $c["after_pacer"] = "armed"; $c["after_status"] = "scheduled" }' "$(mismatch 7)"
mutate "stopped-before-the-stop" stopped sender 'NR == 7 { $c["after_next_tick_ns"] = 39000 }' "$(mismatch 7)"
stopped="$(trace_base stopped)"
stopped_args=(sender "$stopped.sender.csv" "$stopped.dcqcn.csv")
check_case "stopped/stop inferred" 0 "ACCEPT" "${stopped_args[@]}" || true
# expect_reject <label> <expected REJECT line> <checker args...>
expect_reject() {
  local label="$1"
  local expected_output="$2"
  shift 2
  mutations=$((mutations + 1))
  if check_case "$label" 1 "$expected_output" "$@"; then
    mutations_caught=$((mutations_caught + 1))
  fi
}
expect_reject "stopped/event-after-stop" \
  'REJECT: sender: line 7: event after stop_time_ns=37000' "${stopped_args[@]}" 37000
expect_reject "stopped/stopped-within-the-run" "$(mismatch 7)" "${stopped_args[@]}" 50000

# --- Pending events must fire -------------------------------------------------------------------
# A full run executes exactly the events with time <= stop_time_ns, so a pair's tick or timeout must
# appear as a row before any later row of the pair, and, at the end, if it lies at or before the stop
# time. A prefix executes the events before its horizon.
mutate "lost-timeout" witness sender 'NR == 4 || NR == 5 { next } NR == 6 { $c["before_rto_deadline_ns"] = 30000; $c["before_last_frame_ns"] = 0 }' \
  'REJECT: sender: line 4: pending RoCE timeout at 30000 did not fire before this row (node_id=0, flow_id=0)'
line="$(row window_prefix sender '$c["kind"] == "tick" && $c["before_packets_emitted"] > 0 && $c["rate_bps"] == $c["initial_rate_bps"]')"
read -r tick next_line node flow <<<"$(awk -F, "$columns"' NR == '"$line"' { t = $c["time_ns"]; f = $c["flow_id"] } NR > '"$line"' && $c["flow_id"] == f { print t, NR, $c["node_id"], f; exit }' "$(trace_base window_prefix).sender.csv")"
mutate "lost-tick" window_prefix sender \
  "NR == $line { next } NR == $next_line"' { $c["before_pacer"] = "armed"; $c["before_next_tick_ns"] = '"$tick"' }' \
  "REJECT: sender: line $((next_line - 1)): pending RoCE pacing tick at $tick did not fire before this row (node_id=$node, flow_id=$flow)"
# cut_at <time>: the logs of the witness cut before <time>.
witness="$(trace_base witness)"
cut_at() {
  local role
  for role in sender receiver dcqcn; do
    awk -F, -v cut="$1" 'NR == 1 || $1 < cut' "$witness.$role.csv" > "$campaign_tmp/cut.$role.csv"
  done
}
cut_args=(trace "$campaign_tmp/cut.sender.csv" "$campaign_tmp/cut.receiver.csv" "$campaign_tmp/cut.dcqcn.csv")
cut_at 30000
expect_reject "witness/timeout lost at the tail" \
  'REJECT: sender: pending RoCE timeout at 30000 never fired by stop_time_ns=200000 (node_id=0, flow_id=0)' \
  sender "$campaign_tmp/cut.sender.csv" "$campaign_tmp/cut.dcqcn.csv" 200000
cut_at 38000
expect_reject "witness/tick lost at the tail" \
  'REJECT: sender: pending RoCE pacing tick at 38000 never fired by stop_time_ns=200000 (node_id=0, flow_id=0)' \
  "${cut_args[@]}" 200000
expect_reject "witness/tick lost at the tail, stop inferred" \
  'REJECT: sender: pending RoCE pacing tick at 38000 never fired although the log implies stop_time_ns >= 38000 (node_id=0, flow_id=0)' \
  "${cut_args[@]}"
check_case "witness/prefix with --horizon-ns" 0 "ACCEPT" "${cut_args[@]}" --horizon-ns 38000 200000 || true
expect_reject "witness/row at the horizon" \
  'REJECT: sender: line 6: event at or after horizon_ns=34048' "${cut_args[@]}" --horizon-ns 34048 200000

# --- The card of a host -------------------------------------------------------------------------
# The logs show that a host sends one frame of its queue pairs at a time. days_run_check replays
# which sender the card chooses.
read -r busy_line next_line next_time busy_node <<<"$(awk -F, "$columns"' $c["kind"] == "frame" { n = $c["node_id"]; if (line[n]) { print line[n], NR, $c["time_ns"], n; exit } line[n] = $c["after_pacer"] == "parked" ? NR : 0 }' "$(trace_base window_prefix).sender.csv")"
mutate "two-frames-at-once" window_prefix sender "NR == $busy_line"' { $c["end_ns"] = '"$((next_time + 1))"' }' \
  "REJECT: sender: line $next_line: RoCE frame leaves while the card still sends another one (node_id=$busy_node)"

# --- Losses -------------------------------------------------------------------------------------
line="$(row timeout sender '$c["kind"] == "nack" && $c["before_next_psn"] != $c["input_acknowledgment"]')"
mutate "nack-without-rewind" timeout sender "NR == $line"' { $c["after_next_psn"] = $c["before_next_psn"] }' "$(mismatch "$line")"
line="$(row timeout receiver '$c["action"] == "nack_suppressed"')"
mutate "nack-inside-suppression-interval" timeout receiver "NR == $line"' { $c["action"] = "nack" }' \
  "REJECT: receiver: line $line: RoCE receiver action mismatch"
line="$(row timeout receiver '$c["action"] == "ack" && $c["after_expected_psn"] == $c["total_bytes"]')"
mutate "missing-ack-at-end" timeout receiver \
  "NR == $line"' { $c["action"] = "none"; $c["feedback_acknowledgment"] = ""; $c["feedback_payload"] = "" }' \
  "REJECT: receiver: line $line: RoCE receiver action mismatch"
line="$(row nack_only sender '$c["kind"] == "nack"')"
mutate "rto-config-spliced-mid-trace" nack_only sender "NR == $line"' { $c["rto_ns"] = 1000000 }' \
  "REJECT: sender: line $line: RoCE sender config discontinuity (node_id=2, flow_id=1)"
line="$(row nack_only receiver '$c["action"] == "nack_suppressed"')"
mutate "suppressed-nack-sent" nack_only receiver "NR == $line"' { $c["action"] = "nack" }' \
  "REJECT: receiver: line $line: RoCE receiver action mismatch"

# --- The window ---------------------------------------------------------------------------------
# A variable window that a rate cut has closed. Read as a fixed one, it is open.
line="$(row window_prefix sender '$c["variable_window"] == 1 && $c["after_pacer"] == "parked" && $c["after_next_psn"] + 0 < $c["total_bytes"] + 0 && $c["after_next_psn"] - $c["after_snd_una"] < $c["window_bytes"] + 0')"
flow="$(awk -F, "$columns NR == $line"' { print $c["flow_id"] }' "$(trace_base window_prefix).sender.csv")"
mutate "variable-window-read-as-fixed" window_prefix sender '$c["flow_id"] == '"$flow"' { $c["variable_window"] = 0 }' \
  "$(mismatch "$line")"
line="$(row window_prefix sender '$c["variable_window"] == 0 && $c["kind"] == "frame" && $c["after_pacer"] == "parked" && $c["after_next_psn"] + 0 < $c["total_bytes"] + 0')"
mutate "closed-window-waits" window_prefix sender \
  "NR == $line"' { $c["after_pacer"] = "waiting"; $c["after_status"] = "scheduled" }' "$(mismatch "$line")"

# --- Cross-role invariants ----------------------------------------------------------------------
# Receiver rows of the witness: 2 t32000 PSN 0 (CE) -> ACK 1000 echoing it; 3 t62000 PSN 0 again ->
# ACK 1000; 4 t66000 PSN 1000 -> ACK 1500. Each mutation keeps every log consistent on its own terms.
mutate "ack-consumed-before-receiver-sent-it" witness receiver 'NR == 2 { $c["time_ns"] = 35000 }' \
  'REJECT: sender: line 6: RoCE ACK carries a value and ECN echo no receiver sent before it (flow_id=0, acknowledgment=1000, ce_echo=1)'
mutate "echo-the-receiver-never-sent" witness receiver 'NR == 2 { $c["packet_ce"] = 0; $c["feedback_ce_echo"] = 0 }' \
  'REJECT: sender: line 6: RoCE ACK carries a value and ECN echo no receiver sent before it (flow_id=0, acknowledgment=1000, ce_echo=1)'
mutate "data-never-sent" witness receiver 'NR == 4 { $c["packet_sent_time_ns"] = 40000 }' \
  'REJECT: receiver: line 4: RoCE data arrival matches no sender emission (flow_id=0, sent_time_ns=40000)'
mutate "data-differs-from-emission" witness receiver 'NR == 4 { $c["packet_retransmission"] = 1 }' \
  "REJECT: receiver: line 4: RoCE data arrival differs from the sender's emission (flow_id=0, sent_time_ns=40667)"
mutate "emission-delivered-twice" witness receiver \
  'NR == 3 { $c["packet_sent_time_ns"] = 0; $c["packet_retransmission"] = 0 }' \
  'REJECT: receiver: line 3: RoCE emission delivered twice (flow_id=0, sent_time_ns=0)'
mutate "receiver-total-differs" witness receiver '{ $c["total_bytes"] = 2000 }' \
  "REJECT: receiver: line 2: RoCE receiver total_bytes differs from the sender's (flow_id=0)"
mutate "silent-duplicates-with-timeout-on" witness receiver \
  '{ $c["duplicate_ack"] = 0 } NR == 3 { $c["action"] = "none"; $c["feedback_acknowledgment"] = ""; $c["feedback_payload"] = ""; $c["feedback_ce_echo"] = "" }' \
  "REJECT: receiver: line 2: RoCE receiver drops duplicates silently while the sender's timeout is on (flow_id=0)"
mutate "receiver-without-sender" witness receiver '{ $c["flow_id"] = 4 }' \
  'REJECT: receiver: line 2: RoCE receiver of a flow with no sender rows (flow_id=4)'

# --- Queue pairs without congestion control ----------------------------------------------------
# The marked, mixed and lossy traces use configs/roce_fixed_rate/ at 40,000 bytes with a
# 4 to 12 KB ECN ramp. In nocc_echo all four fixed-rate pairs echo CE under PFC and complete. In
# nocc_mixed, flows 1 and 3 cut their rates under DCQCN while flows 0 and 2 keep their configured
# rates. nocc_lossy has drops, NACKs and timeouts without PFC. A fixed-rate pair never produces a
# DCQCN row.
for name in nocc_echo nocc_lossy; do
  line="$(row $name sender '$c["input_ce_echo"] == 1')"
  read -r node flow <<<"$(awk -F, "$columns NR == $line"' { print $c["node_id"], $c["flow_id"] }' "$(trace_base $name).sender.csv")"
  mutate "pairs-relabelled-dcqcn" $name sender '{ $c["congestion_control"] = "dcqcn" }' \
    "REJECT: sender: line $line: RoCE ACK or NACK echoes CE on an incomplete queue pair but has no DCQCN feedback row (node_id=$node, flow_id=$flow)"
done
read -r node flow <<<"$(awk -F, "$columns"' { print $c["node_id"], $c["flow_id"]; exit }' "$(trace_base nocc_mixed).dcqcn.csv")"
mutate "dcqcn-pair-relabelled-none" nocc_mixed sender '$c["flow_id"] == '"$flow"' { $c["congestion_control"] = "none" }' \
  "REJECT: dcqcn: line 2: DCQCN row of a queue pair without congestion control (node_id=$node, flow_id=$flow)"
mutate "rate-not-the-configured-rate" nocc_echo sender \
  '$c["flow_id"] == 0 { $c["maximum_rate_bps"] = 999999998; $c["initial_rate_bps"] = 999999998 }' \
  "REJECT: sender: line 2: RoCE rate differs from the DCQCN controller's current rate"
line="$(row nocc_echo sender '$c["flow_id"] == 0 && $c["kind"] == "frame"')"
mutate "rate-moves-mid-trace" nocc_echo sender "NR == $line"' { $c["rate_bps"] = 999999998 }' \
  "REJECT: sender: line $line: RoCE rate differs from the DCQCN controller's current rate"
line="$(row nocc_echo sender '$c["flow_id"] == 1')"
mutate "two-rates" nocc_echo sender '$c["flow_id"] == 1 { $c["maximum_rate_bps"] = 2000000000 }' \
  "REJECT: sender: line $line: invalid RoCE sender configuration"
read -r node flow <<<"$(awk -F, "$columns"' NR == 40 { print $c["node_id"], $c["flow_id"] }' "$(trace_base nocc_echo).sender.csv")"
mutate "mode-spliced-mid-trace" nocc_echo sender 'NR == 40 { $c["congestion_control"] = "dcqcn" }' \
  "REJECT: sender: line 40: RoCE sender config discontinuity (node_id=$node, flow_id=$flow)"
mutate "unknown-mode" nocc_echo sender 'NR == 2 { $c["congestion_control"] = "hpcc" }' \
  "sender: line 2: invalid RoCE congestion_control: 'hpcc'" 2

# --- The format of the sender log ---------------------------------------------------------------
# The checker requires the header written by roce_sender_transitions_csv. Deleting or
# renaming a column produces a schema error listing every missing column.
lacks() {
  echo "sender: line 1: sender log lacks required column(s): $1"
}
# drop_column <name>: an awk program printing every row without the named column.
drop_column() {
  printf '%s' 'NR == 1 { for (i = 1; i <= NF; i++) if ($i == "'"$1"'") drop = i }
    { out = ""; sep = ""; for (i = 1; i <= NF; i++) if (i != drop) { out = out sep $i; sep = OFS }; print out }'
}
# drop_columns <name>...: the log on stdin without the named columns.
drop_columns() {
  local name
  local input
  input="$(cat)"
  for name in "$@"; do
    input="$(printf '%s\n' "$input" | awk -F, -v OFS=, "$(drop_column "$name")")"
  done
  printf '%s\n' "$input"
}
# format_case <label> <expected output> <sender log>
format_case() {
  mutations=$((mutations + 1))
  if check_case "format/$1" 2 "$2" sender "$3" "$witness.dcqcn.csv" 200000; then
    mutations_caught=$((mutations_caught + 1))
  fi
}
for column in initial_rate_bps data_class congestion_control end_ns after_last_frame_ns; do
  drop_columns "$column" < "$witness.sender.csv" > "$campaign_tmp/format.csv"
  format_case "$column deleted" "$(lacks "$column")" "$campaign_tmp/format.csv"
done
drop_columns window_bytes variable_window maximum_rate_bps < "$witness.sender.csv" > "$campaign_tmp/format.csv"
format_case "three columns deleted" "$(lacks "window_bytes, variable_window, maximum_rate_bps")" "$campaign_tmp/format.csv"
sed '1s/maximum_rate_bps/maximum_rate/' "$witness.sender.csv" > "$campaign_tmp/format.csv"
format_case "maximum_rate_bps renamed" "$(lacks maximum_rate_bps)" "$campaign_tmp/format.csv"

# --- Collective stages over RoCE and their --collective joins ----------------------------------
# The DAG prefix: rows 2-5 release the four compute-gated roots at 5,000 ns. `line` releases a stage
# by the ACK that completes its predecessor at the same node.
dag="$(trace_base roce_dag_prefix)"
line="$(row roce_dag_prefix collective '$c["cause_kind"] == "roce" && $c["cause"] == "local_completion" && $c["activated"] == 1')"
read -r node flow cause time <<<"$(awk -F, "$columns NR == $line"' { print $c["node_id"], $c["flow_id"], $c["cause_flow_id"], $c["time_ns"] }' "$dag.collective.csv")"
ack_line="$(row roce_dag_prefix sender '$c["flow_id"] == '"$cause"' && $c["after_status"] == "finished"')"
read -r early_line early_time early_origin early_sequence <<<"$(awk -F, "$columns"' $c["flow_id"] == '"$cause"' && $c["kind"] == "ack" && NR < '"$ack_line"' { l = NR; t = $c["time_ns"]; o = $c["event_origin_node"]; s = $c["event_origin_sequence"] } END { print l, t, o, s }' "$dag.sender.csv")"
mutate "release-before-first-tick" roce_dag_prefix collective \
  'NR == 2 { $c["time_ns"] = 4999; $c["after_next_time_ns"] = 4999 }' \
  "REJECT: collective: line 2: RoCE stage queue pair's first pacing tick is not at its release instant (node_id=0, flow_id=0)"
first="$(row roce_dag_prefix collective '$c["flow_id"] == '"$flow")"
mutate "unreleased-stage-with-queue-pair-rows" roce_dag_prefix collective "NR == $line { next }" \
  "REJECT: collective: line $first: unreleased RoCE stage has queue-pair rows (node_id=$node, flow_id=$flow)"
mutate "completion-by-an-earlier-ack" roce_dag_prefix collective \
  "NR == $line"' { $c["time_ns"] = '"$early_time"'; $c["event_origin_node"] = '"$early_origin"'; $c["event_origin_sequence"] = '"$early_sequence"'; $c["after_next_time_ns"] = '"$early_time"' }' \
  "REJECT: collective: line $line: RoCE local completion is not the ACK that completes its predecessor queue pair (node_id=$node, flow_id=$cause, sender line $early_line)"
mutate "completion-without-a-sender-row" roce_dag_prefix collective "NR == $line"' { $c["event_origin_sequence"] = 99 }' \
  "REJECT: collective: line $line: RoCE local completion without a sender row of its predecessor queue pair at its event key (node_id=$node, flow_id=$cause)"
last="$(wc -l < "$dag.collective.csv" | tr -d ' ')"
mutate "collective-row-at-horizon" roce_dag_prefix collective "NR == $last"' { print; $c["time_ns"] = 150000 }' \
  "REJECT: collective: line $((last + 1)): event at or after horizon_ns=150000"

timeout="$(trace_base timeout)"
# --- Strict validation of external executor traces -----------------------------------------------
# Run a nested campaign on the external loops alone (DAYS_ROCE_CAMPAIGN_NESTED).
# The full roce_trace_timeout_executor_accept trace in ROCE_TRACE_DIR or ADE_TRACE_DIR
# must pass intact and fail with both rate columns deleted.
# nested_external <label> <ROCE_TRACE_DIR|ADE_TRACE_DIR> <dir> <pass|fail>
nested_external() {
  local label="$1"
  local variable="$2"
  local dir="$3"
  local expected="$4"
  local output
  local status
  checked=$((checked + 1))
  [[ "$expected" == fail ]] && mutations=$((mutations + 1))
  set +e
  output="$(env DAYS_ROCE_CAMPAIGN_NESTED=1 ROCE_TRACE_DIR= ADE_TRACE_DIR= "$variable=$dir" \
    bash "$script_dir/run-days-roce-campaign.sh" 2>&1)"
  status=$?
  set -e
  local verdict=pass
  if [[ "$status" != 0 ]]; then
    verdict=fail
  fi
  if [[ "$verdict" != "$expected" ]] \
      || { [[ "$expected" == fail ]] && ! grep -qF "actual output:   $(lacks "maximum_rate_bps, initial_rate_bps")" <<<"$output"; } \
      || ! grep -qE "^(ok|fixture failed): external/roce_timeout" <<<"$output"; then
    echo "fixture failed: external-format/$label (nested campaign exit $status, expected $expected)" >&2
    printf '%s\n' "$output" | grep -E "external/|actual output" >&2 || true
    failures=$((failures + 1))
    return 0
  fi
  echo "ok: external-format/$label"
  [[ "$expected" == fail ]] && mutations_caught=$((mutations_caught + 1))
  return 0
}
# external_dir <name> <sender filter>: the timeout trace laid out as an external trace directory.
external_dir() {
  local dir="$campaign_tmp/external-$1"
  rm -rf "$dir"
  mkdir -p "$dir"
  eval "$2" < "$timeout.sender.csv" > "$dir/roce_timeout.roce_sender.csv"
  cp "$timeout.receiver.csv" "$dir/roce_timeout.roce_receiver.csv"
  local suffix
  for suffix in dcqcn.csv stop_time_ns; do
    cp "$timeout.$suffix" "$dir/roce_timeout.$suffix"
  done
  echo "$dir"
}
if [[ -z "${DAYS_ROCE_CAMPAIGN_NESTED:-}" ]]; then
  intact="$(external_dir intact cat)"
  downgraded="$(external_dir downgraded "drop_columns maximum_rate_bps initial_rate_bps")"
  for variable in ROCE_TRACE_DIR ADE_TRACE_DIR; do
    nested_external "$variable intact current trace passes" "$variable" "$intact" pass
    nested_external "$variable trace with both rate columns deleted fails" "$variable" "$downgraded" fail
  done
fi

run_external_traces

echo "Days RoCE campaign checks: $checked; mutations caught: $mutations_caught/$mutations"
exit "$failures"
