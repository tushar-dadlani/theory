#!/usr/bin/env python3
"""Census of the axiom guards in TDLean/Audit: how many, per area, with which footprint.

    scripts/axiom_census.py          (run from `lean/`)

Reads the audit files only (no Lean process). A guard is a block

    /-- info: 'Name' depends on axioms: [...] -/      (or: does not depend on any axioms)
    #guard_msgs (whitespace := lax) in
    #print axioms Name

The audit files are imported from TDLean.lean, so a full build fails if a guard is wrong; this
script only counts what the guards say. The area of an audit file is its name without the
`Wave<N>` suffix (ConstructiveWave739.lean -> Constructive). `raw` counts every `#print axioms`
line; `matched` counts the blocks of the standard shape above (a few names, e.g. with a prime,
are written differently and are in `raw` only); `distinct` counts names once.
"""
import collections, glob, os, re

GUARD = re.compile(
    r"/--\s*info:\s*'([^']+)'\s*(does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])\s*-/"
    r"\s*#guard_msgs[^\n]*\n#print axioms ([^\n]+)")


def area(path):
    return re.sub(r'(Wave)?[0-9]*[A-Za-z]*\.lean$', '', os.path.basename(path))


def main():
    files = sorted(glob.glob('TDLean/Audit/*.lean'))
    raw, matched = collections.Counter(), collections.Counter()
    per_area = collections.defaultdict(dict)
    every = {}
    for f in files:
        txt = open(f).read()
        a = area(f)
        raw[a] += len(re.findall(r'^#print axioms ', txt, flags=re.M))
        for m in GUARD.finditer(txt):
            name = m.group(3).strip()
            ax = re.sub(r'\s+', ' ', m.group(2))
            ax = 'none' if ax.startswith('does not') else ax.replace('depends on axioms: ', '')
            matched[a] += 1
            per_area[a][name] = ax
            every[name] = (a, ax)
    print(f"audit files {len(files)}   #print axioms {sum(raw.values())}   "
          f"matched guards {sum(matched.values())}   distinct names {len(every)}")
    for a in sorted(per_area, key=lambda a: -len(per_area[a])):
        c = collections.Counter(per_area[a].values())
        n = sum(1 for f in files if area(f) == a)
        print(f"{a:14s} files={n:4d} raw={raw[a]:6d} matched={matched[a]:6d} "
              f"distinct={len(per_area[a]):6d}  {dict(c.most_common())}")
    print('all distinct names by footprint:',
          dict(collections.Counter(v[1] for v in every.values()).most_common()))
    print('names with Classical.choice, by area:',
          dict(collections.Counter(a for a, ax in every.values() if 'Classical.choice' in ax)))


if __name__ == '__main__':
    main()
