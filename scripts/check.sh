#!/bin/sh
# Run from anywhere after fetching Mathlib's cache.
set -eu
cd "$(dirname "$0")/.."
lake build LinearCycles CycleGap.Solution CycleGap.Challenge
python3 scripts/audit.py
if [ "${1:-}" = "--fresh" ]; then
    lake env leanchecker --fresh --verbose CycleGap.Solution
    lake env leanchecker --fresh --verbose LinearCycles
fi
