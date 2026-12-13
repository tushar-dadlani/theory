#!/usr/bin/env python3
"""List Coq results (Theorem/Lemma/Corollary/Proposition/Fact/Remark) that no Lean
`ORACLE:` line names, per Coq directory. Name-level approximation of
mcp/server/src/coverage.rs (which also needs the file to match).

usage: unnamed_results.py [OUTDIR]   -> summary on stdout; OUTDIR/<dir>.tsv (file, line, name, kind)
"""
import collections, os, re, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
RES = re.compile(r'^[ \t]*(Theorem|Lemma|Corollary|Proposition|Fact|Remark)[ \t]+([A-Za-z_][\w\']*)', re.M)

def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('(*', i): depth += 1; i += 2; continue
        if depth and s.startswith('*)', i): depth -= 1; i += 2; continue
        out.append(s[i] if depth == 0 or s[i] == '\n' else ' '); i += 1
    return ''.join(out)

named = set()
for dp, _, fs in os.walk(os.path.join(ROOT, 'lean', 'TDLean')):
    for f in fs:
        if f.endswith('.lean'):
            cont = False  # an ORACLE name list ending in ',' continues on the next line
            for line in open(os.path.join(dp, f), errors='ignore'):
                if cont or ('ORACLE' in line and 'NO COQ ORACLE' not in line):
                    named.update(re.findall(r"[A-Za-z_][\w']*", line))
                    cont = line.rstrip().endswith(',')

out = sys.argv[1] if len(sys.argv) > 1 else None
tot, cov, rows = collections.Counter(), collections.Counter(), collections.defaultdict(list)
for dp, dns, fs in os.walk(ROOT):
    dns[:] = [d for d in dns if d not in ('.git', '.claude', 'lean', 'node_modules', '_build')]
    for f in sorted(fs):
        if not f.endswith('.v'): continue
        p = os.path.join(dp, f); rel = os.path.relpath(p, ROOT); top = rel.split('/')[0]
        body = strip_comments(open(p, errors='ignore').read())
        for m in RES.finditer(body):
            tot[top] += 1
            if m.group(2) in named: cov[top] += 1
            else: rows[top].append((rel, body.count('\n', 0, m.start()) + 1, m.group(2), m.group(1)))
for d in sorted(tot, key=lambda d: -(tot[d] - cov[d])):
    print(f"{d:22s} named {cov[d]:6d}/{tot[d]:6d}  unnamed {tot[d]-cov[d]:5d}")
print(f"TOTAL named {sum(cov.values())}/{sum(tot.values())}")
if out:
    os.makedirs(out, exist_ok=True)
    for d, r in rows.items():
        with open(os.path.join(out, d + '.tsv'), 'w') as fh:
            fh.writelines('\t'.join(map(str, x)) + '\n' for x in r)
