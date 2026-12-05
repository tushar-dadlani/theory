#!/usr/bin/env python3
"""audit_millennium.py: stage A (trust base) of the Millennium audit, docs/audit/millennium_2026-12.md.

Adapted from scripts/audit_trust.py (the RH audit). Run from lean/:

    python3 scripts/audit_millennium.py [--mathlib PATH] > /tmp/millennium_trust.md

Reads source files only; builds nothing. Sections:
  0. compilation: every Millennium module and every Millennium*/Bridge* audit file is in the import
     closure of TDLean.lean; every expected-message block is paired with `#guard_msgs` and a
     `#print axioms` of the same name; no bare `#print axioms`;
  1. README coverage: every Lean identifier cited in TDLean/Millennium/README.md, whether it is
     declared, whether it has a kernel-pinned axiom guard, and its footprint;
  2. banned constructs in Millennium/ and in the Millennium*/Bridge* audit files;
  3. import rules: no banned mathlib module (direct, or in the transitive mathlib closure) outside
     TDLean/Audit/; classical tier inside Millennium/ listed;
  4. generators: absolute paths in scripts that write Millennium certificates.
"""
import argparse, collections, glob, os, re, subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))          # lean/
README = os.path.join(ROOT, 'TDLean', 'Millennium', 'README.md')

# The two ban lists of the repository: check_sorry.sh (direct imports, the gate) and
# trusted_base.py (transitive closure; it bans the whole LSeries tree).
BAN_GATE = re.compile(
    r'^Mathlib$'
    r'|^Mathlib\.NumberTheory\.LSeries\.(RiemannZeta|HurwitzZeta|Nonvanishing|AbstractFuncEq)'
    r'|^Mathlib\.NumberTheory\.ModularForms\.JacobiTheta'
    r'|^Mathlib\.Analysis\.SpecialFunctions\.Gaussian\.PoissonSummation$'
    r'|^Mathlib\.Analysis\.SpecialFunctions\.Gamma\.Deligne$'
    r'|^Mathlib\.NumberTheory\.(Chebyshev|PrimeCounting)$')
BAN_BASE = re.compile(
    r'^Mathlib$'
    r'|^Mathlib\.NumberTheory\.LSeries\.'
    r'|^Mathlib\.NumberTheory\.Harmonic\.ZetaAsymp$'
    r'|^Mathlib\.NumberTheory\.EulerProduct\.DirichletLSeries$'
    r'|^Mathlib\.NumberTheory\.ModularForms\.JacobiTheta'
    r'|^Mathlib\.Analysis\.SpecialFunctions\.Gaussian\.PoissonSummation$'
    r'|^Mathlib\.Analysis\.SpecialFunctions\.Gamma\.Deligne$'
    r'|^Mathlib\.NumberTheory\.(Chebyshev|PrimeCounting)$')
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)', re.M)


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif src.startswith('-/', i) and depth:
            depth -= 1; out.append('  '); i += 2
        elif depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1
        elif src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        else:
            out.append(src[i]); i += 1
    return ''.join(out)


def mod_of(path):
    rel = os.path.relpath(path, ROOT)[:-5]
    return rel.replace(os.sep, '.')


def all_files():
    fs = glob.glob(os.path.join(ROOT, 'TDLean', '**', '*.lean'), recursive=True)
    return {mod_of(f): f for f in fs}


def imports(path, cache={}):
    """Imports precede every declaration, so only the head of the file is scanned."""
    if path not in cache:
        try:
            head = open(path, encoding='utf-8').read()
            k = re.search(r'^(namespace|section|open|theorem|def|noncomputable|variable|set_option)\b', head, re.M)
            if k:
                head = head[:k.start()]
            cache[path] = IMPORT.findall(strip_comments(head))
        except OSError:
            cache[path] = []
    return cache[path]


def fast_strip(text):
    """Regex comment stripping (nested block comments are rare and only blank more text)."""
    text = re.sub(r'/-.*?-/', ' ', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def closure(start_mods, files):
    seen, q = set(), collections.deque(start_mods)
    while q:
        m = q.popleft()
        if m in seen or m not in files:
            continue
        seen.add(m)
        q.extend(d for d in imports(files[m]) if d.startswith('TDLean'))
    return seen


def scope(files):
    mill = sorted(m for m in files if m.startswith('TDLean.Millennium.'))
    aud = sorted(m for m in files if re.match(r'TDLean\.Audit\.(Millennium|Bridge|CrossCheck)', m))
    return mill, aud


GUARD = re.compile(r"/--\s*info:\s*'(\S+?)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*-/"
                   r"\s*(\S+)[^\n]*\n\s*#print axioms\s+(\S+)", re.S)


def guards(files):
    """full name -> (footprint, file). Guards anywhere in TDLean/ (audit files and in-file guards)."""
    fp, unpaired, bare = {}, [], []
    for m, f in files.items():
        if not re.match(r'TDLean\.(Millennium|Audit|Constructive\.Cx)', m):
            continue
        text = open(f, encoding='utf-8').read()
        if '#print axioms' not in text:
            continue
        for g in GUARD.finditer(text):
            name = g.group(1)
            foot = 'none' if g.group(3) is None else '[' + ', '.join(a.strip() for a in g.group(3).split(',')) + ']'
            if not g.group(4).startswith('#guard_msgs') or not (g.group(5) == name or name.endswith('.' + g.group(5))):
                unpaired.append(f'{m}: {name}')
            fp.setdefault(name, []).append((foot, m))
        infos = len(re.findall(r"/--\s*info:\s*'", text))
        prints = len(re.findall(r'^#print axioms', text, re.M))
        if prints != infos:
            bare.append(f'{m}: {infos} expected messages, {prints} `#print axioms`')
    return fp, unpaired, bare


DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)', re.M)


def declarations(files):
    out = collections.defaultdict(list)
    for m, f in files.items():
        if not re.match(r'TDLean\.(Millennium|Audit\.(Millennium|Bridge)|Constructive\.Cx)', m):
            continue
        for d in DECL.finditer(fast_strip(open(f, encoding='utf-8').read())):
            out[d.group(2).split('.')[-1]].append((m, d.group(1)))
    return out


SKIP = {'propext', 'Quot.sound', 'Classical.choice', 'sorry', 'native_decide', 'axiom', 'decide', 'True',
        'Fintype', 'Field', 'CommRing', 'LSeries', 'HasProd', 'Prop', 'Cx', 'CxQ', 'Module.rank',
        'analyticOrderAt', 'Differentiable', 'Complex.Gamma', 'Real.fourier_deriv', 'AbstractFuncEq',
        'MellinEqDirichlet', 'Gamma.Deligne', 'Nat.factorization', 'TM2ComputableInPolyTime',
        'proof_wanted', 'hasSum_mellin', 'CF.leg', 'K41.S', 'G2'}


def cited():
    seen = collections.OrderedDict()
    for i, line in enumerate(open(README, encoding='utf-8'), 1):
        for tok in re.findall(r'`([^`]+)`', line):
            t = tok.strip()
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", t) or t in SKIP or len(t) <= 2:
                continue
            if '/' in t or re.search(r'\.(lean|md|py)$', t):
                continue
            seen.setdefault(t, (i, line))
    return seen


def resolve(tok, fp, decl, files):
    short = tok.split('.')[-1]
    hits = {n: v for n, v in fp.items() if n == tok or n.endswith('.' + tok)}
    if not hits and '.' in tok:
        # module-qualified citation (`BSDTheta.L_W32_functional_equation`): namespaces differ from
        # module names, so fall back to the short name
        hits = {n: v for n, v in fp.items() if n.endswith('.' + short)}
    if hits:
        return 'guarded', hits
    if any(m.endswith('.' + tok) or m.split('.')[-1] == tok for m in files):
        return 'module', None
    if short in decl:
        kinds = {k for _, k in decl[short]}
        if kinds <= {'def', 'abbrev', 'structure', 'inductive', 'instance', 'class'}:
            return 'definition', decl[short]
        return 'declared, no guard', decl[short]
    return 'not found', None


def tier(foot):
    if foot == 'none':
        return 'axiom-free'
    if foot == '[propext, Quot.sound]' or foot in ('[propext]', '[Quot.sound]'):
        return 'choice-free'
    if 'Classical.choice' in foot:
        return 'classical'
    return 'other: ' + foot


def mathlib_closure(direct, ml):
    seen, q = set(), collections.deque(direct)
    while q:
        m = q.popleft()
        if m in seen:
            continue
        seen.add(m)
        p = os.path.join(ml, m.replace('.', '/') + '.lean')
        if os.path.exists(p):
            q.extend(d for d in imports(p) if d.startswith('Mathlib') and d not in seen)
    return seen


BANNED = [
    (r'(?<![A-Za-z_.])sorry(?![A-Za-z_])', 'sorry'), (r'native_decide', 'native_decide'),
    (r'^\s*axiom\s', 'axiom declaration'), (r'\bopaque\b', 'opaque'), (r'(?<![A-Za-z_.])unsafe\s', 'unsafe'),
    (r'implemented_by', 'implemented_by'), (r'@\[\s*extern', '@[extern]'), (r'ofReduceBool', 'ofReduceBool'),
    (r'trustCompiler', 'trustCompiler'), (r'skipKernelTC', 'debug.skipKernelTC'),
    (r'set_option\s+maxRecDepth', 'set_option maxRecDepth (benign, listed)'),
    (r'^\s*(?:syntax|macro_rules|elab)\b', 'syntax/macro_rules/elab'),
    (r'Classical\.', 'Classical.* in source'),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mathlib', default=os.environ.get('MATHLIB_SRC', os.path.join(ROOT, '.lake', 'packages', 'mathlib')))
    args = ap.parse_args()
    files = all_files()
    mill, aud = scope(files)
    out = ['# Millennium trust ledger (stage A)', '',
           'Generated by `lean/scripts/audit_millennium.py`; nothing is built.', '']
    head = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    out.append(f'Commit: `{head}`.\n')

    # 0. compilation
    root_imps = [d for d in imports(os.path.join(ROOT, 'TDLean.lean')) if d.startswith('TDLean')]
    comp = closure(root_imps, files)
    miss_m = [m for m in mill if m not in comp]
    miss_a = [m for m in aud if m not in comp]
    fp, unpaired, bare = guards(files)
    out.append('## 0. Compilation and guard pairing\n')
    out.append(f'Millennium modules: {len(mill)}, in the import closure of `TDLean.lean`: {len(mill) - len(miss_m)}. '
               f'Millennium/Bridge/CrossCheck audit files: {len(aud)}, compiled: {len(aud) - len(miss_a)}.\n')
    for m in miss_m + miss_a:
        out.append(f'- **not compiled**: `{m}`')
    out.append('')
    out.append(f'Guard blocks found: {sum(len(v) for v in fp.values())} for {len(fp)} names. '
               f'Unpaired/mismatched: {len(unpaired)}. Files whose `#print axioms` count differs from the expected '
               f'messages: {len(bare)}.\n')
    out.extend(f'- unpaired: {u}' for u in unpaired[:40])
    out.extend(f'- count mismatch: {b}' for b in bare[:40])
    uncompiled_guards = {n for n, v in fp.items() if all(m not in comp for _, m in v)}
    out.append('')

    # 1. README coverage
    decl = declarations(files)
    rows, flags = [], collections.Counter()
    for tok, (line, text) in cited().items():
        st, info = resolve(tok, fp, decl, files)
        flag = ''
        if st == 'guarded':
            foots = sorted({f for v in info.values() for f, _ in v})
            mods = sorted({m for v in info.values() for _, m in v})
            tiers = sorted({tier(f) for f in foots})
            names = sorted(info)
            in_mill = any('.Millennium.' in n for n in names)
            if 'classical' in tiers and in_mill and 'classical' not in text.lower():
                flag = 'classical in Millennium/, row does not say classical'
            elif any(t.startswith('other') for t in tiers):
                flag = 'unexpected footprint'
            if all(n in uncompiled_guards for n in names):
                flag = (flag + '; ' if flag else '') + 'guard not compiled'
            desc = '; '.join(tiers)
            rows.append(f'| `{tok}` | {line} | {desc} | {len(names)} | {flag} |')
        elif st == 'declared, no guard':
            flag = 'theorem without a guard'
            where = ', '.join(sorted({m.replace("TDLean.", "") for m, _ in info})[:2])
            rows.append(f'| `{tok}` | {line} | no guard ({where}) | 0 | {flag} |')
        elif st == 'definition':
            rows.append(f'| `{tok}` | {line} | definition | 0 | |')
        elif st == 'module':
            rows.append(f'| `{tok}` | {line} | module name | 0 | |')
        else:
            flag = 'not found'
            rows.append(f'| `{tok}` | {line} | not a declaration | 0 | {flag} |')
        if flag:
            flags[flag] += 1
    out.append('## 1. README coverage\n')
    out.append(f'Identifiers cited: {len(rows)}. Flags: ' + (', '.join(f'{k}: {v}' for k, v in flags.items()) or 'none') + '.\n')
    out.append('| identifier | README line | tier(s) of the guarded name(s) | guarded names | flag |')
    out.append('|---|---|---|---|---|')
    out.extend(rows)
    out.append('')

    # 2. banned constructs
    out.append('## 2. Banned constructs (Millennium/ and Millennium*/Bridge* audit files, comments stripped)\n')
    out.append('| construct | matches | files |')
    out.append('|---|---|---|')
    texts = {m: fast_strip(open(files[m], encoding='utf-8').read()) for m in mill + aud}
    for pat, label in BANNED:
        hits = [(m, len(re.findall(pat, t, re.M))) for m, t in texts.items()]
        hits = [(m, n) for m, n in hits if n]
        out.append(f"| {label} | {sum(n for _, n in hits)} | {', '.join(m.replace('TDLean.', '') for m, _ in hits[:6])}"
                   f"{' …' if len(hits) > 6 else ''} |")
    out.append('')

    # 3. imports
    out.append('## 3. Import rules\n')
    direct = collections.defaultdict(set)
    for m in mill:
        for d in imports(files[m]):
            if d.startswith('TDLean.Audit'):
                out.append(f'- **theorem module imports an audit file**: `{m}` imports `{d}`')
            if d.startswith('Mathlib'):
                direct[m].add(d)
    gate = [(m, d) for m in direct for d in direct[m] if BAN_GATE.match(d)]
    base = [(m, d) for m in direct for d in direct[m] if BAN_BASE.match(d)]
    out.append(f'Direct banned imports outside `Audit/` (check_sorry.sh list): {len(gate)}.')
    out.extend(f'- `{m}` imports `{d}`' for m, d in gate)
    out.append(f'Direct imports matched by the stricter trusted_base.py list (whole `LSeries` tree): {len(base)}.')
    out.extend(f'- `{m}` imports `{d}`' for m, d in sorted(base))
    if os.path.isdir(args.mathlib):
        tc = {}
        for m in mill:
            if direct[m]:
                cl = mathlib_closure(direct[m], args.mathlib)
                bad = sorted(x for x in cl if BAN_BASE.match(x))
                if bad:
                    tc[m] = bad
        out.append(f'\nTransitive mathlib closure (from `{args.mathlib}`): Millennium modules whose closure meets '
                   f'the trusted_base list: {len(tc)}.')
        for m, bad in sorted(tc.items()):
            out.append(f'- `{m}`: ' + ', '.join(f'`{b}`' for b in bad))
    else:
        out.append(f'\n(mathlib source not found at {args.mathlib}; transitive check skipped)')
    out.append('')

    # 3b. classical tier in Millennium/
    cls = sorted({m for n, v in fp.items() if '.Millennium.' in n for f, m in v if 'Classical.choice' in f})
    cls_names = sorted({n for n, v in fp.items() if n.startswith('TDLean.Millennium.') and any('Classical.choice' in f for f, _ in v)})
    mods = sorted({'.'.join(n.split('.')[:4]) for n in cls_names})
    out.append(f'Guarded Millennium/ names with `Classical.choice` (classical tier inside Millennium/): {len(cls_names)}, '
               f'namespaces: ' + ', '.join(f'`{x}`' for x in mods) + '.\n')

    # 4. generators
    out.append('## 4. Generators: absolute paths\n')
    gens = sorted(glob.glob(os.path.join(ROOT, 'scripts', 'bsdp5', '**', '*.py'), recursive=True) +
                  glob.glob(os.path.join(ROOT, 'scripts', 'gen_grhp3*.py')) +
                  glob.glob(os.path.join(ROOT, '..', 'scripts', '**', '*.py'), recursive=True))
    absrx = re.compile(r"""['"](/(?:home|shared|tmp|var|Users|root|mnt)[^'"]*)['"]""")
    n = 0
    for g in gens:
        try:
            src = open(g, encoding='utf-8').read()
        except OSError:
            continue
        for mm in absrx.finditer(src):
            n += 1
            out.append(f'- `{os.path.relpath(g, os.path.join(ROOT, ".."))}`: `{mm.group(1)}`')
    out.append(f'\nScripts scanned: {len(gens)}; absolute-path literals: {n}.\n')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
