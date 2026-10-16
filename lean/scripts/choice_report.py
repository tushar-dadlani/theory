#!/usr/bin/env python3
"""Where does `Classical.choice` enter TDLean, and what would it take to remove it?

    scripts/choice_report.py [OUT] [--areas A,B,...]

Without OUT: collects every guarded headline from TDLean/Audit*.lean (only those of the given
TDLean areas with --areas), runs scripts/ChoiceGateways.lean over them (slow: loads all of
TDLean), and reports. With OUT (the file ChoiceGateways.lean wrote): reports only. Run from
`lean/`. The report separates STATEMENT-level choice (the theorem's type already depends on
choice: only a restatement removes it) from PROOF-level choice (a different proof can), and
tiers the latter by what avoiding it takes.

A *gateway* of a headline is a non-TDLean constant, referenced directly by TDLean code in the
headline's dependency closure, that depends on `Classical.choice` (see ChoiceGateways.lean).
A headline is *analytic* if some gateway lives in mathlib's real/complex/topological/measure
layers -- there choice is built into mathlib's ℝ itself (even `Real.instZero` uses it) and is not
removable by changing TDLean proofs. Otherwise it is *discrete*, and the report ranks the
gateways that removing choice from those headlines would require avoiding.
"""
import collections, glob, os, pathlib, re, subprocess, sys, tempfile

ANALYTIC = re.compile(
    r'^Mathlib\.(Analysis|Topology|MeasureTheory|Probability|Data\.Real|Data\.Complex|'
    r'Data\.NNReal|Data\.EReal|Data\.ENNReal|Data\.ENat|Order\.Filter|Order\.Liminf|'
    r'NumberTheory\.(LSeries|Harmonic|ArithmeticFunction\.(VonMangoldt|Zeta))|'
    r'Algebra\.Order\.(Field|Floor|Archimedean)|Algebra\.Order\.CauSeq|Data\.Rat\.Cast|'
    r'LinearAlgebra\.Matrix\.(Hermitian|Spectrum|PosDef)|InnerProduct)')


FAMILIES = [
    ('classical', r'^Init\.Classical|^Mathlib\.Logic\.(Basic|Classical)'),
    ('tactic', r'^Mathlib\.Tactic\.|^Init\.(Omega|Grind)'),
    ('polynomial', r'^Mathlib\.(Algebra|RingTheory)\.Polynomial|^Mathlib\.RingTheory\.'),
    ('rat', r'Rat'),
    ('zmod/crt', r'ZMod|ModEq|CharP|Mathlib\.Data\.Int\.GCD|Mathlib\.RingTheory\.Coprime'),
    ('primes', r'Prime|Factors|Factorization|Squarefree|PNat|Mathlib\.NumberTheory\.'),
    ('finite', r'Fintype|Finset|Multiset|Finite|Init\.Data\.List|Mathlib\.Data\.(List|Fin|Sigma|Prod|Option)|'
               r'Equiv|BigOperators|Mathlib\.Data\.Set'),
    ('order', r'^Mathlib\.(Order|Algebra\.Order)|Order|Init\.Data\.(Nat|Int)'),
]


def family(module: str, name: str) -> str:
    for fam, pat in FAMILIES:
        if re.search(pat, module):
            return fam
    return 'other'


def headlines() -> list[str]:
    txt = ''
    for f in ['TDLean/Audit.lean'] + sorted(glob.glob('TDLean/Audit/*.lean')):
        if 'CrossCheck' not in f:
            txt += pathlib.Path(f).read_text()
    return list(dict.fromkeys(re.findall(r'^#print axioms (\S+)', txt, re.M)))


def run_gateways(areas=None) -> str:
    tmp = tempfile.mkdtemp()
    hp, op = os.path.join(tmp, 'headlines.txt'), os.path.join(tmp, 'out.txt')
    names = headlines()
    if areas:
        names = [n for n in names if n.split('.')[1:2] and n.split('.')[1] in areas]
    pathlib.Path(hp).write_text('\n'.join(names) + '\n')
    subprocess.run(['lake', 'env', 'lean', 'scripts/ChoiceGateways.lean'], check=True,
                   env={**os.environ, 'HEADLINES': hp, 'OUT': op})
    return op


def parse(path):
    rows, cur = [], None
    for line in open(path):
        p = line.split()
        if not p:
            continue
        if p[0] == 'H':
            cur = {'name': p[1], 'module': p[2], 'choice': p[3] == '1', 'gw': {}, 'tg': {}}
            rows.append(cur)
        elif p[0] == 'G':
            cur['gw'][p[1]] = p[2]
        elif p[0] == 'T':
            cur['tg'][p[1]] = p[2]
        elif p[0] == 'M':
            rows.append({'name': p[1], 'module': '?', 'choice': None, 'gw': {}, 'tg': {}})
    return rows


def area(module: str) -> str:
    parts = module.split('.')
    return parts[1] if parts[0] == 'TDLean' and len(parts) > 1 else module


def report(rows):
    out = []
    found = [r for r in rows if r['choice'] is not None]
    missing = len(rows) - len(found)
    choice = [r for r in found if r['choice']]
    for r in choice:
        r['analytic'] = any(ANALYTIC.match(m) for m in r['gw'].values())
    disc = [r for r in choice if not r['analytic']]
    out.append(f'headlines: {len(rows)} ({missing} not found in the environment)')
    out.append(f'use Classical.choice: {len(choice)}; analytic: {len(choice) - len(disc)}; '
               f'discrete: {len(disc)}; choice-free already: {len(found) - len(choice)}')

    out.append('\n## By area (TDLean.<area>): choice-free / analytic / discrete')
    by = collections.defaultdict(lambda: [0, 0, 0])
    for r in found:
        k = 0 if not r['choice'] else (1 if r['analytic'] else 2)
        by[area(r['module'])][k] += 1
    for a, (f0, an, di) in sorted(by.items(), key=lambda kv: -sum(kv[1])):
        out.append(f'  {a:16} {f0:5} {an:5} {di:5}')

    gcount = collections.Counter(g for r in disc for g in r['gw'])
    gmod = {g: m for r in disc for g, m in r['gw'].items()}
    out.append(f'\n## Discrete headlines: {len(gcount)} distinct gateways')
    sizes = collections.Counter(min(len(r['gw']), 10) for r in disc)
    out.append('  gateways per headline: ' + ', '.join(
        f'{"≥10" if k == 10 else k}: {v}' for k, v in sorted(sizes.items())))

    out.append('\n## Gateway modules (discrete headlines reaching any gateway there)')
    mcount = collections.Counter()
    for r in disc:
        for m in set(r['gw'].values()):
            mcount[m] += 1
    for m, c in mcount.most_common(30):
        out.append(f'  {c:4}  {m}')

    out.append('\n## Top gateways (discrete headlines reaching each)')
    for g, c in gcount.most_common(40):
        out.append(f'  {c:4}  {g}  [{gmod[g]}]')

    out.append('\n## Families (discrete headlines reaching any gateway in the family)')
    fams = [{family(m, g) for g, m in r['gw'].items()} for r in disc]
    fcount = collections.Counter(f for fs in fams for f in fs)
    for f, c in fcount.most_common():
        out.append(f'  {c:4}  {f}')
    out.append('  greedy over families (headlines whose gateways lie only in the chosen families):')
    chosen_f = set()
    for _ in range(len(fcount)):
        best = max((f for f in fcount if f not in chosen_f),
                   key=lambda f: sum(1 for fs in fams if fs <= chosen_f | {f}))
        chosen_f.add(best)
        freed = sum(1 for fs in fams if fs <= chosen_f)
        out.append(f'    +{best:11} freed {freed}/{len(disc)}')
    out.append('  examples of gateways classed "other": ' + ', '.join(
        sorted({g for r in disc for g, m in r['gw'].items() if family(m, g) == 'other'})[:15]))

    out.append('\n## Greedy: headlines freed by avoiding k gateways')
    remaining = [set(r['gw']) for r in disc]
    chosen, freed_total = set(), 0
    for k in range(1, 41):
        best, best_gain = None, -1
        for g in gcount:
            if g in chosen:
                continue
            gain = sum(1 for s in remaining if s and s <= chosen | {g})
            if gain > best_gain:
                best, best_gain = g, gain
        if best is None:
            break
        chosen.add(best)
        freed = sum(1 for s in remaining if s <= chosen)
        if k in (1, 2, 3, 5, 10, 15, 20, 30, 40) or freed != freed_total:
            out.append(f'  k={k:2}  +{best}  freed {freed}/{len(disc)}')
        freed_total = freed
    out += statement_report(choice)
    return '\n'.join(out)


TOOLING = {'finite', 'tactic', 'classical', 'order'}


def statement_report(choice):
    """Statement-level vs proof-level choice, and tiers of the proof-level headlines."""
    stmt = [r for r in choice if r['tg']]
    proof = [r for r in choice if not r['tg']]
    out = [f'\n## Statement-level: {len(stmt)} (only a restatement removes choice); '
           f'proof-level: {len(proof)}']
    tc = collections.Counter(g for r in stmt for g in r['tg'])
    for g, c in tc.most_common(15):
        out.append(f'  {c:4}  {g}')
    tiers, extra = collections.Counter(), collections.defaultdict(set)
    for r in proof:
        fs = {family(m, g) for g, m in r['gw'].items()}
        t = ('A tooling only (decide/norm_num/classical/order)' if fs <= TOOLING else
             'B + choice-free ZMod/CRT lemmas' if fs <= TOOLING | {'zmod/crt'} else
             'C + choice-free prime lemmas' if fs <= TOOLING | {'zmod/crt', 'primes'} else
             'D other (Ω, polynomials, ...)')
        tiers[t] += 1
        extra[t] |= {g for g, m in r['gw'].items() if family(m, g) not in TOOLING}
    out.append('\n## Proof-level tiers (headlines; distinct non-tooling gateways to replace)')
    for t in sorted(tiers):
        out.append(f'  {tiers[t]:4}  {t}; {len(extra[t])}')
    return out


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--areas')]
    areas = next((a.split('=', 1)[1].split(',') for a in sys.argv[1:] if a.startswith('--areas=')),
                 None)
    path = args[0] if args else run_gateways(areas)
    print(report(parse(path)))
