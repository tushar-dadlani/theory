#!/usr/bin/env bash
# Nightly full build of main and a status report.
#
#   scripts/nightly.sh [OUTDIR]        (default OUTDIR: /var/tmp/td-nightly)
#
# Builds the whole library under the shared build lock with a 20 GB memory cap and two Lean
# threads (three threads was OOM-killed on the heaviest modules), then writes
#   OUTDIR/<date>.log   the lake build log
#   OUTDIR/<date>.md    scripts/status_report.py over that log
#   OUTDIR/latest.md    a copy of the newest report
#   OUTDIR/history.tsv  one line per night (core-clean count, guards, choice guards)
# It never edits sources, commits or pushes. Keeping main fully built each night means merges
# only rebuild what changed.
set -uo pipefail
LEAN_DIR="$(cd "$(dirname "$0")/.." && pwd)"
OUT="${1:-/var/tmp/td-nightly}"
mkdir -p "$OUT"
D="$(date -u +%Y-%m-%d)"
LOG="$OUT/$D.log"
START=$(date +%s)

flock /var/tmp/td-build.lock systemd-run --user --unit="td-nightly-$D" --collect --wait \
  -p MemoryMax=20G -p MemorySwapMax=0 --working-directory="$LEAN_DIR" \
  bash -c "export PATH=/var/lib/devbox/home/.elan/bin:\$PATH; export LEAN_NUM_THREADS=2; \
           lake build > '$LOG' 2>&1; echo EXIT \$? >> '$LOG'"

END=$(date +%s)
{
  python3 "$LEAN_DIR/scripts/status_report.py" "$LOG" --tsv "$OUT/history.tsv"
  echo
  echo "Wall time of the build (including waiting for the lock): $(( (END - START) / 60 )) min"
} > "$OUT/$D.md"
cp "$OUT/$D.md" "$OUT/latest.md"
