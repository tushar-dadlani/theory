#!/usr/bin/env bash
# Check the matmul harness (TDLean/Inference/*.lean) and any candidate files given as
# arguments, then run the sorry gate.
#
# Disk is the binding constraint on this machine (see lean/README.md): a fresh mathlib is
# ~7 GB. Two ways to get one without downloading:
#
#   1. Preferred: lean/.lake/packages is a symlink to an existing build of the SAME pinned
#      mathlib (v4.29.0-rc6, rev 5c8398df), e.g.
#        ln -s ~/workspace/td-theory-lean/lean/.lake/packages lean/.lake/packages
#      Harness modules are then built with `lake build` (only our files compile, ~4 MB)
#      and can import each other; candidates are checked with `lake env lean`.
#      A `--no-build` probe refuses to continue if mathlib itself would need building.
#   2. Fallback: borrow a project's environment via MATHLIB_ENV (default
#      ~/workspace/millenium-problems/GHS) and compile each file standalone. Files that
#      import other harness modules cannot be checked this way.
set -uo pipefail
LEAN_DIR="$(cd "$(dirname "$0")/.." && pwd)"
ENV_DIR="${MATHLIB_ENV:-$HOME/workspace/millenium-problems/GHS}"
status=0

timed() {  # timed LABEL CMD...
  local label="$1"; shift
  echo "== $label"
  local start; start=$(date +%s)
  if "$@"; then echo "   ok ($(( $(date +%s) - start ))s)"; else echo "   FAILED"; status=1; fi
}

if [ -e "$LEAN_DIR/.lake/packages/mathlib" ]; then
  cd "$LEAN_DIR"
  if ! lake build --no-build Mathlib.Data.Matrix.Mul >/dev/null 2>&1; then
    echo "mathlib behind .lake/packages is not up to date -- refusing to rebuild it." >&2
    exit 2
  fi
  modules=()
  for f in TDLean/Inference/*.lean TDLean/Omega/*.lean TDLean/IO/*.lean TDLean/Float/*.lean TDLean/Fourier/*.lean; do
    m="${f%.lean}"; modules+=("${m//\//.}")
  done
  timed "lake build ${modules[*]}" lake build -q "${modules[@]}"
  for f in "$@"; do
    abs="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
    timed "$abs" lake env lean "$abs"
  done
else
  [ "$#" -eq 0 ] && set -- "$LEAN_DIR"/TDLean/Inference/*.lean
  for f in "$@"; do
    abs="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
    timed "${abs#$LEAN_DIR/}" bash -c 'cd "$1" && lake env lean "$2"' _ "$ENV_DIR" "$abs"
  done
fi

"$LEAN_DIR/scripts/check_sorry.sh" | tail -2
exit $status
