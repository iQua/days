#!/usr/bin/env bash
# Run one edit or the entire suite. Each snapshot must fail at the named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in opening frontier nack deadline feedback timers first frame_end; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:opening) group=Endpoints ;;
  1:frontier|1:nack|1:deadline|1:feedback|1:timers|1:first|1:frame_end) group=Time ;;
  *) echo "usage: $0 [opening|frontier|nack|deadline|feedback|timers|first|frame_end]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" "$group" Roce
host=executor/src/scalar/qp.rs
validator=executor/src/validate/qp.rs

case "$1" in
  # The Go-back-N sender. The one of HPCC has the same first line.
  opening)
    mutate opening src/scenario/compile.rs Opening.opening_refines \
      'pacer_armed: !gated,
            window_bytes: key.window_bytes,' \
      'pacer_armed: gated,
            window_bytes: key.window_bytes,' 'unsolved goals' ;;
  frontier)
    mutate frontier "$validator" Peer.packet_refines \
      '|| header.acknowledgment > expected' '|| header.acknowledgment >= expected' '`grind` failed' ;;
  nack)
    mutate nack "$host" Feedback.acknowledge_spec \
      'nack && acknowledgment == roce.snd_una' 'nack && acknowledgment < roce.snd_una' \
      'Tactic `rewrite` failed' ;;
  deadline)
    mutate deadline "$host" Timeout.live_timeout_spec \
      'sender.rto_deadline_ns == parent.key.time_ns' 'sender.rto_deadline_ns <= parent.key.time_ns' \
      'Tactic `rewrite` failed' ;;
  feedback)
    mutate feedback executor/src/roce.rs Receiver.sends_feedback_refines \
      'Self::Ack | Self::DuplicateAck | Self::Nack)' 'Self::Ack | Self::DuplicateAck)' \
      'Tactic `rfl` failed' ;;
  timers)
    mutate timers "$host" Timers.timers_refines \
      'kind: EventKind::RetransmissionTimeout,' 'kind: EventKind::PacingTimer,' \
      'Type mismatch' ;;
  first)
    mutate first "$host" Send.emit_spec \
      'if sender.rto_ns != 0 && !outstanding_before {' \
      'if sender.rto_ns != 0 && outstanding_before {' 'unsolved goals' ;;
  # The next turn is judged at the end of the frame, when the card is free again, not at its start.
  frame_end)
    mutate frame_end executor/src/scalar/host/pair.rs Frame.frame_spec \
      'qp::settle(generator, sender, end, context.stop_time_ns)' \
      'qp::settle(generator, sender, parent.key.time_ns, context.stop_time_ns)' 'unsolved goals' ;;
esac
