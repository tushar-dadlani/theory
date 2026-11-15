#!/usr/bin/env python3
"""extract_all.py: run Extract.lean over the import closure of the roots in batches. Run from lean/:

    python3 scripts/proofdb/extract_all.py ROOTSFILE OUT.tsv [BATCH_BYTES]

One `lake env lean --run Extract.lean @batch out --norec` process per batch of modules (about BATCH_BYTES of
`.olean` data, default 3 GB), each under an 8 GB address-space limit, so that the mapped files of one batch are
released before the next. The import closure is walked here, from the `M` lines the batches write.
"""
import os, subprocess, sys, tempfile

roots = [l.strip() for l in open(sys.argv[1]) if l.strip()]
out = sys.argv[2]
budget = int(sys.argv[3]) if len(sys.argv) > 3 else 3 * 10**9
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
lp = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True, env=env).stdout.strip()
sysroot = subprocess.run(['lake', 'env', 'lean', '--print-prefix'], capture_output=True, text=True, env=env).stdout.strip()
paths = [p for p in lp.split(':') if p] + [os.path.join(sysroot, 'lib', 'lean')]


def size(mod):
    rel = os.path.join(*mod.split('.')) + '.olean'
    for p in paths:
        f = os.path.join(p, rel)
        if os.path.exists(f):
            s = os.path.getsize(f)
            if os.path.exists(f + '.private'):
                s += os.path.getsize(f + '.private') + os.path.getsize(f + '.server')
            return s
    return 0


seen = set(roots)
todo = list(roots)
open(out, 'w').close()
nb = 0
tmpd = tempfile.mkdtemp(prefix='proofdb')
while todo:
    batch, tot = [], 0
    while todo and (not batch or tot + size(todo[-1]) <= budget):
        m = todo.pop(); batch.append(m); tot += size(m)
    bf = os.path.join(tmpd, 'batch.txt'); bo = os.path.join(tmpd, 'batch.tsv')
    open(bf, 'w').write('\n'.join(batch) + '\n')
    r = subprocess.run(f'ulimit -v 8000000; lake env lean --run scripts/proofdb/Extract.lean @{bf} {bo} --norec',
                       shell=True, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'batch {nb} failed ({len(batch)} modules, {tot} bytes): {r.stdout[-500:]} {r.stderr[-500:]}')
    with open(out, 'a') as fo, open(bo) as fi:
        for line in fi:
            fo.write(line)
            if line.startswith('M\t'):
                for imp in line.rstrip('\n').split('\t')[2:]:
                    if imp not in seen:
                        seen.add(imp); todo.append(imp)
    nb += 1
    print(f'batch {nb}: {len(batch)} modules, {tot / 1e9:.2f} GB; {len(seen)} modules seen, {len(todo)} to do', flush=True)
print(f'done: {len(seen)} modules in {nb} batches')
