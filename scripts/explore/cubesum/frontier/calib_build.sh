#!/bin/bash
# One capped calibration build of a generated certificate module (docs/bsd_cube_frontier_model.md §4).
#   calib_build.sh <worktree> <Module> <genfile> <log>
# Copies <genfile> to lean/TDLean/Millennium/<Module>.lean and runs `lake build` under /usr/bin/time -v in a
# transient systemd unit (MemoryMax 8G, no swap), so an OOM cannot take the session down.
set -u
WT=$1; MOD=$2; SRC=$3; LOG=$4
cp "$SRC" "$WT/lean/TDLean/Millennium/$MOD.lean"
systemd-run --user --unit="td-model-$MOD" --collect -p MemoryMax=8G -p MemorySwapMax=0 \
  --working-directory="$WT/lean" bash -c "export PATH=/var/lib/devbox/home/.elan/bin:\$PATH; \
  /usr/bin/time -v lake build TDLean.Millennium.$MOD > $LOG 2>&1; echo EXIT \$? >> $LOG"
