#!/usr/bin/env python3
"""leanrun.py FILE : compile FILE with `lake env lean` in the Lake project lean/ and print the errors, the wall time
and the peak resident memory; the full output goes to FILE.log.

The in-repository replacement of the machine-local pc.sh used by gentile.py. Same output: the error lines (at most
40), then one summary line `exit R errors E T s peakRSS G GB` (gentile.py reads the last line). The compile lock,
the full-build wait and the memory watchdog are taken from THEORY_LOCK / THEORY_FULLBUILD / THEORY_WATCH (see
lib/paths.py); without them the file is compiled under a lock in lean/.lake and without a watchdog.
"""
import os, sys, time, subprocess, resource, fcntl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import LEAN_DIR, LOCK, FULL, WATCH


def main():
    f = os.path.abspath(sys.argv[1])
    while FULL and os.path.exists(FULL): time.sleep(30)
    env = dict(os.environ); env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env.get('PATH', '')
    os.makedirs(os.path.dirname(LOCK), exist_ok=True)
    with open(LOCK, 'a') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        w = subprocess.Popen([WATCH]) if WATCH and os.path.exists(WATCH) else None
        t = time.time()
        r = subprocess.run(['lake', 'env', 'lean', f], capture_output=True, text=True, timeout=3000, cwd=LEAN_DIR, env=env)
        if w: w.kill()
        fcntl.flock(lk, fcntl.LOCK_UN)
    u = resource.getrusage(resource.RUSAGE_CHILDREN)
    out = r.stdout + r.stderr
    open(f + '.log', 'w').write(out)
    errs = [l for l in out.split('\n') if 'error' in l]
    print('\n'.join(errs[:40]))
    print('exit', r.returncode, 'errors', len([l for l in out.split('\n') if ': error' in l]), round(time.time() - t), 's peakRSS',
          round(u.ru_maxrss / 1048576, 2), 'GB')


if __name__ == '__main__':
    main()
