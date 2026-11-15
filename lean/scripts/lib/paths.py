"""Paths of the repository, computed from the location of this file (lean/scripts/lib/paths.py).

SCRIPTS   lean/scripts
LEAN_DIR  lean            (the Lake project: `lake env lean` runs here)
REPO_ROOT the repository  (two levels above lean/scripts)
TDLEAN    lean/TDLean

scratch(family): the default output directory of a generator, lean/.lake/gen/<family> (ignored by git, never the
source tree). Every generator also takes its output directory as an argument.

Build orchestration (only for the generators that run Lean: gentile, genband*, genlogd). All three are optional and
machine-local; nothing in the repository provides them:
  THEORY_LOCK      a file to flock around every Lean process (default lean/.lake/compile.lock)
  THEORY_FULLBUILD a flag file; while it exists, no Lean process is started (default: unset, no wait)
  THEORY_WATCH     an executable memory watchdog started next to every Lean process (default: unset, none)
"""
import os

SCRIPTS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.dirname(SCRIPTS)
REPO_ROOT = os.path.dirname(LEAN_DIR)
TDLEAN = os.path.join(LEAN_DIR, 'TDLean')


def scratch(family):
    return os.path.join(LEAN_DIR, '.lake', 'gen', family)


LOCK = os.environ.get('THEORY_LOCK') or os.path.join(LEAN_DIR, '.lake', 'compile.lock')
FULL = os.environ.get('THEORY_FULLBUILD') or ''
WATCH = os.environ.get('THEORY_WATCH') or ''
