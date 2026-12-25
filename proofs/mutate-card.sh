#!/usr/bin/env bash
# What a sender does after its frame, its tick, a reply or a timeout. The choice of the card is in mutate-dispatch.sh.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Card
card=executor/src/scalar/card.rs
# A turn at the end of the transmission still waits at the card.
mutate turn-at-end "$card" Decide.decide_looks '    if turn_ns <= by_ns {' '    if turn_ns < by_ns {' ''
# The tick comes at the latest time if the turn is later.
mutate tick-latest "$card" Decide.decide_looks \
  '    let tick_ns = turn_ns.min(latest_ns);' '    let tick_ns = turn_ns;' ''
# A tick at the end of the run still counts.
mutate tick-stop "$card" Decide.decide_looks '    if tick_ns > stop_ns {' '    if tick_ns >= stop_ns {' ''
# A sender with a tick keeps its status if it has nothing to send.
mutate rest-armed "$card" Decide.decide_rest \
  '            if !*armed && next.status != GeneratorStatus::Stopped {' \
  '            if next.status != GeneratorStatus::Stopped {' ''
# A tick that is over does not leave the sender at the card.
mutate tick-over "$card" Decide.release_spec \
  '    *armed = false;
    next.status = GeneratorStatus::Blocked;' \
  '    *armed = false;
    next.status = GeneratorStatus::Scheduled;' ''
