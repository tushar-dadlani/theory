#!/usr/bin/env bash
# Compile the matmul harness (TDLean/Inference/*.lean, or the files given as arguments)
# WITHOUT a local .lake.
#
# Disk is the binding constraint on this machine (see lean/README.md): a fresh mathlib is
# ~7 GB. So we borrow an existing build of the SAME pinned mathlib (v4.29.0-rc6, rev
# 5c8398df) via `lake env`. Override the borrowed project with MATHLIB_ENV.
#
# Never run `lake build` in this worktree -- it would fetch a second mathlib.
set -euo pipefail
LEAN_DIR="$(cd "$(dirname "$0")/.." && pwd)"
ENV_DIR="${MATHLIB_ENV:-$HOME/workspace/millenium-problems/GHS}"

if [ "$#" -eq 0 ]; then
  set -- "$LEAN_DIR"/TDLean/Inference/*.lean
fi

status=0
for f in "$@"; do
  abs="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
  echo "== ${abs#$LEAN_DIR/}"
  start=$(date +%s)
  if (cd "$ENV_DIR" && lake env lean "$abs"); then
    echo "   ok ($(( $(date +%s) - start ))s)"
  else
    echo "   FAILED"; status=1
  fi
done

"$LEAN_DIR/scripts/check_sorry.sh" | tail -2
exit $status
