#!/usr/bin/env bash
# Print roots after the package line, followed by sorted fragments, once each.
set -euo pipefail
export LC_ALL=C
dir=$1
{
  tail -n +2 "$dir/roots"
  if [[ -d $dir/roots.d ]]; then
    for fragment in "$dir"/roots.d/*; do
      if [[ -f $fragment ]]; then cat "$fragment"; fi
    done
  fi
} | awk '!seen[$0]++'
