#!/bin/sh
# Run from anywhere after fetching Mathlib's cache.
set -eu
cd "$(dirname "$0")/.."
lake build LinearCycles CycleGap.Solution CycleGap.Challenge
python3 scripts/audit.py
if [ "${1:-}" = "--fresh" ]; then
    # The solution imports LinearCycles, so this also replays the whole library.
    lake env leanchecker --fresh --verbose CycleGap.Solution
    echo 'Fresh kernel replay passed.'
fi
