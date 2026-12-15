#!/usr/bin/env bash
# Run after generating or downloading the figures from this repository.
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797321600
for name in paper paper-zh time time-zh limit limit-zh even even-zh sparse sparse-zh mesh mesh-zh; do
    tectonic -Z deterministic-mode --keep-logs "$name.tex"
    if grep -E 'Overfull \\[hv]box|Missing character|undefined references|undefined citations|multiply defined|undefined on input' "$name.log"; then
        printf 'Check %s.log\n' "$name" >&2
        exit 1
    fi
done
