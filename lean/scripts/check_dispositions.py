#!/usr/bin/env python3
"""Every Coq result must be named by a Lean ORACLE line or have a row in
docs/migration/dispositions/<dir>.tsv (file, line, coq_name, VERDICT, lean_decl_or_reason).
Exit 1 and list the gaps otherwise.   usage: check_dispositions.py"""
import collections, glob, os, subprocess, sys, tempfile
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
out = tempfile.mkdtemp()
subprocess.run([sys.executable, os.path.join(ROOT, 'lean/scripts/unnamed_results.py'), out],
               check=True, stdout=subprocess.DEVNULL)
disp, verdicts = set(), collections.Counter()
for f in glob.glob(os.path.join(ROOT, 'docs/migration/dispositions/*.tsv')):
    for line in open(f):
        r = line.rstrip('\n').split('\t')
        if len(r) >= 4:
            disp.add((r[0], r[2])); verdicts[r[3].split()[0]] += 1
gaps = [r for f in glob.glob(os.path.join(out, '*.tsv')) for r in
        (l.rstrip('\n').split('\t') for l in open(f)) if (r[0], r[2]) not in disp]
print('disposition rows:', dict(verdicts))
print('Coq results neither named nor dispositioned:', len(gaps))
for r in gaps: print('  ' + '\t'.join(r))
sys.exit(1 if gaps else 0)
