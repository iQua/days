#!/usr/bin/env bash
# Closing on equality moves a marked ACK into a different observation. The second error lets an ACK with ECE grow the window.
set -euo pipefail
[[ $# == 0 ]] || { echo "usage: $0" >&2; exit 2; }
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Tcp
mutate dctcp-window-end executor/src/tcp.rs DctcpStep.dctcp_observe \
  'if ack <= self.window_end {' 'if ack < self.window_end {' "Tactic \`rfl\` failed"
mutate dctcp-ece-growth executor/src/tcp.rs DctcpStep.dctcp_on_ack \
  'ece && reno.recovery_high_sequence == 0' 'ece && reno.recovery_high_sequence != 0' 'Tactic `assumption` failed'
