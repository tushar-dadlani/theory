#!/usr/bin/env python3
"""audit_trust.py: stage A of docs/audit_plan.md (the trust base). Run from lean/:

    python3 scripts/audit_trust.py > ../docs/audit/trust_ledger.md

Reads source and audit files only; builds nothing. Sections:
  1. headline coverage: every Lean name cited in docs/rh_status.md, its axiom check and footprint;
  2. banned constructs in the three towers (beyond scripts/check_sorry.sh);
  3. the import graph rules;
  4. the toolchain pin.
"""
import glob, os, re, subprocess, sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # lean/
DOC = os.path.join(ROOT, '..', 'docs', 'rh_status.md')
TOWERS = ['Constructive', 'PureReal', 'Factor']


def guard_map():
    """full name -> footprint string ('none' or '[a, b]'), from the expected messages of the audit files."""
    fp = {}
    for f in sorted(glob.glob(os.path.join(ROOT, 'TDLean', 'Audit', '*.lean'))):
        text = open(f, encoding='utf-8').read()
        for m in re.finditer(r"/--\s*info:\s*'(\S+?)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                             text, re.S):
            name = m.group(1)
            if m.group(3) is None:
                fp[name] = 'none'
            else:
                fp[name] = '[' + ', '.join(a.strip() for a in m.group(3).split(',')) + ']'
    return fp


def declared_names():
    """short name -> list of (tower, file) where `theorem/def/abbrev name` is declared."""
    out = defaultdict(list)
    pat = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)', re.M)
    for tw in TOWERS:
        for f in glob.glob(os.path.join(ROOT, 'TDLean', tw, '*.lean')):
            for m in pat.finditer(open(f, encoding='utf-8').read()):
                out[m.group(2).split('.')[-1]].append((tw, os.path.basename(f), m.group(1)))
    return out


def cited_names():
    """Lean-looking identifiers in backticks in the status note, with the line of first mention."""
    seen = {}
    for i, line in enumerate(open(DOC, encoding='utf-8'), 1):
        for tok in re.findall(r'`([^`\s]+)`', line):
            t = tok.strip()
            if '/' in t or t.endswith('.lean') or t.endswith('.md') or t.endswith('.py') or t.endswith('.sh'):
                continue
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", t):
                continue
            if re.fullmatch(r'Cx[A-Z][A-Za-z0-9_]*|C[A-Z][A-Za-z0-9_]*\d*|P[A-Z]+[A-Za-z0-9]*|[A-Z]\d+', t):
                continue                        # module names, wave and row labels
            if t in ('propext', 'Quot.sound', 'Classical.choice', 'sorry', 'native_decide', 'axiom', 'decide'):
                continue
            if re.fullmatch(r'[0-9a-f]{7,40}', t) or t.startswith('__') or len(t) <= 2:
                continue                        # commit hashes, file names, one-letter variables
            if re.fullmatch(r'[A-Z][A-Za-z]*Wave\d+|TDLean(\.[A-Za-z]+)+', t):
                continue                        # audit and namespace names

            seen.setdefault(t, i)
    return seen


def resolve(tok, fp, decl):
    short = tok.split('.')[-1]
    suffix = '.' + tok
    hits = {n: f for n, f in fp.items() if n.endswith(suffix) or n == tok}
    if hits:
        return 'guarded', hits
    want = 'PureReal' if tok.startswith('PureReal.') or tok.startswith('C.') else None
    cands = [(tw, f, k) for tw, f, k in decl.get(short, []) if want is None or tw == want]
    if cands:
        if all(k in ('def', 'abbrev', 'structure', 'inductive') for _, _, k in cands):
            return 'definition', cands
        return 'declared, no guard', cands
    return 'not found', None


def section_coverage(out):
    fp = guard_map()
    decl = declared_names()
    cited = cited_names()
    rows = []
    bad = []
    counts = defaultdict(int)
    for tok, line in sorted(cited.items(), key=lambda kv: kv[1]):
        st, info = resolve(tok, fp, decl)
        counts[st] += 1
        if st == 'guarded':
            fps = sorted(set(info.values()))
            names = sorted(info)
            towers = sorted({('PureReal' if '.PureReal.' in n else 'Constructive' if '.Constructive.' in n else n.split('.')[1])
                             for n in names})
            flag = ''
            if any('Classical.choice' in f for f in fps):
                flag = 'CHOICE'
            elif 'PureReal' in towers and any(f != 'none' for n, f in info.items() if '.PureReal.' in n):
                flag = 'PureReal name with axioms'
            if flag:
                bad.append((tok, flag))
            rows.append(f"| `{tok}` | {line} | {', '.join(towers)} | {'; '.join(fps)} | {len(names)} | {flag} |")
        elif st == 'declared, no guard':
            where = ', '.join(sorted({f'{tw}/{f}' for tw, f, _ in info})[:2])
            rows.append(f"| `{tok}` | {line} | {where} | **theorem without a guard** | 0 | FIX |")
            bad.append((tok, 'theorem without a guard'))
        elif st == 'definition':
            where = ', '.join(sorted({f'{tw}/{f}' for tw, f, _ in info})[:2])
            rows.append(f"| `{tok}` | {line} | {where} | definition (stage B) | 0 | |")
        else:
            rows.append(f"| `{tok}` | {line} | — | not a declaration in the towers (module, target or other name) | 0 | |")
    out.append('## 1. Headline coverage\n')
    out.append(f'Identifiers cited in `docs/rh_status.md`: {len(cited)}. Guarded theorems: {counts["guarded"]}. '
               f'Theorems without a guard: {counts["declared, no guard"]}. Definitions: {counts["definition"]}. '
               f'Not a declaration in the towers: {counts["not found"]} (module names, future targets, other names).\n')
    out.append('| identifier | line | tower | footprint(s) | guards | flag |')
    out.append('|---|---|---|---|---|---|')
    out.extend(rows)
    out.append('')
    return bad


BANNED = [
    (r'\bsorry\b', 'sorry'), (r'native_decide', 'native_decide'), (r'^\s*axiom\s', 'axiom declaration'),
    (r'\bopaque\b', 'opaque'), (r'\bunsafe\b', 'unsafe'), (r'implemented_by', 'implemented_by'),
    (r'@\[\s*extern', '@[extern]'), (r'ofReduceBool', 'Lean.ofReduceBool'), (r'trustCompiler', 'trustCompiler'),
    (r'skipKernelTC', 'debug.skipKernelTC'), (r'Classical\.', 'Classical.* (in source)'),
    (r'^\s*(?:syntax|macro_rules|elab)\b', 'syntax/macro_rules/elab'),
]


def strip_comments(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def section_banned(out):
    out.append('## 2. Banned constructs in the towers\n')
    out.append('Comments are removed before matching. `macro` definitions that only abbreviate tactics are listed '
               'separately below, since a tactic macro cannot add an axiom by itself (the axiom checks would show '
               'it).\n')
    out.append('| construct | Constructive | PureReal | Factor | files |')
    out.append('|---|---|---|---|---|')
    texts = {}
    for tw in TOWERS:
        for f in glob.glob(os.path.join(ROOT, 'TDLean', tw, '*.lean')):
            texts[(tw, os.path.basename(f))] = strip_comments(open(f, encoding='utf-8').read())
    hits_total = 0
    for pat, label in BANNED:
        c = defaultdict(int); files = []
        for (tw, f), t in texts.items():
            n = len(re.findall(pat, t, re.M))
            if n:
                c[tw] += n; files.append(f'{tw}/{f}')
        hits_total += sum(c.values())
        out.append(f"| {label} | {c['Constructive']} | {c['PureReal']} | {c['Factor']} | "
                   f"{', '.join(files[:4])}{' …' if len(files) > 4 else ''} |")
    macros = defaultdict(list)
    for (tw, f), t in texts.items():
        for m in re.finditer(r'^\s*macro\s+"([^"]+)"', t, re.M):
            macros[m.group(1)].append(f'{tw}/{f}')
    out.append('')
    out.append(f'Tactic macros defined in the towers: {len(macros)} distinct names: '
               + ', '.join(f'`{k}`' for k in sorted(macros)) + '.\n')
    return hits_total


def section_imports(out):
    out.append('## 3. Import graph\n')
    viol = []
    mathlib = defaultdict(int)
    for tw in TOWERS:
        for f in glob.glob(os.path.join(ROOT, 'TDLean', tw, '*.lean')):
            for line in open(f, encoding='utf-8'):
                m = re.match(r'^import\s+(\S+)', line)
                if not m:
                    continue
                imp = m.group(1)
                base = os.path.basename(f)
                if imp.startswith('TDLean.Audit'):
                    viol.append(f'{tw}/{base} imports an audit file: {imp}')
                if tw == 'PureReal' and not imp.startswith('TDLean.PureReal') and not imp.startswith('TDLean.Factor.Pure'):
                    viol.append(f'PureReal/{base} imports {imp}')
                if tw == 'Constructive' and re.match(r'TDLean\.(Spectral|Core|NumberTheory|Symbols|Dual)\b', imp):
                    viol.append(f'Constructive/{base} imports {imp}')
                if imp.startswith('Mathlib'):
                    mathlib[(tw, imp)] += 1
    out.append('Rules: no theorem module imports an audit file; PureReal imports only PureReal and the axiom-free `Factor.Pure*` modules; Constructive does not '
               'import the mathlib-based areas (Spectral, Core, NumberTheory, Symbols, Dual).\n')
    if viol:
        out.append(f'**{len(viol)} exceptions:**\n')
        out.extend(f'- {v}' for v in sorted(viol)[:60])
        if len(viol) > 60:
            out.append(f'- … and {len(viol) - 60} more')
    else:
        out.append('No exceptions.')
    out.append('')
    if mathlib:
        out.append('Direct `Mathlib` imports (tactics; their use is covered by the axiom checks):\n')
        for (tw, imp), n in sorted(mathlib.items()):
            out.append(f'- {tw}: `{imp}` in {n} files')
    else:
        out.append('No direct `Mathlib` imports in the three towers.')
    out.append('')
    return viol


def section_audit_files(out):
    out.append('## 0. The axiom checks themselves\n')
    root = open(os.path.join(ROOT, 'TDLean.lean'), encoding='utf-8').read()
    imported = set(re.findall(r'^import\s+TDLean\.Audit\.(\S+)', root, re.M))
    files = sorted(os.path.basename(f)[:-5] for f in glob.glob(os.path.join(ROOT, 'TDLean', 'Audit', '*.lean')))
    not_imp = [f for f in files if f not in imported]
    unpaired = []
    nblocks = 0
    for f in files:
        text = open(os.path.join(ROOT, 'TDLean', 'Audit', f + '.lean'), encoding='utf-8').read()
        for m in re.finditer(r"/--\s*info:\s*'(\S+?)'\s+(?:does not depend|depends on)[^\]]*?(?:axioms|\])\s*-/\s*(\S+)[^\n]*\n\s*#print axioms\s+(\S+)", text, re.S):
            nblocks += 1
            if not m.group(2).startswith('#guard_msgs') or m.group(1) != m.group(3):
                unpaired.append(f'{f}: {m.group(1)}')
        infos = len(re.findall(r"/--\s*info:\s*'", text))
        prints = len(re.findall(r"^#print axioms", text, re.M))
        if infos != prints:
            unpaired.append(f'{f}: {infos} expected messages, {prints} `#print axioms`')
    out.append(f'Audit files: {len(files)}; imported by `TDLean.lean`: {len(files) - len(not_imp)}. Expected-message blocks '
               f'paired with `#guard_msgs` and a `#print axioms` of the same name: {nblocks - len(unpaired)} of {nblocks}.\n')
    if not_imp:
        out.append('**Audit files not imported by the root (never compiled):** ' + ', '.join(f'`{f}`' for f in not_imp) + '\n')
    if unpaired:
        out.append('**Unpaired or mismatched blocks:**\n')
        out.extend(f'- {u}' for u in unpaired[:40])
        out.append('')
    return not_imp, unpaired


def section_toolchain(out):
    out.append('## 4. Toolchain\n')
    tc = open(os.path.join(ROOT, 'lean-toolchain')).read().strip()
    out.append(f'- `lean-toolchain`: `{tc}`')
    man = os.path.join(ROOT, 'lake-manifest.json')
    if os.path.exists(man):
        import json
        for p in json.load(open(man)).get('packages', []):
            out.append(f"- package `{p.get('name')}` at `{p.get('rev', '?')[:12]}` ({p.get('inputRev', '')})")
    out.append('')


def main():
    out = ['# Trust ledger (stage A of the audit)', '',
           'Generated by `lean/scripts/audit_trust.py` from the source and audit files; nothing is built. '
           'See `docs/audit_plan.md`.', '']
    head = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    out.append(f'Commit: `{head}`.\n')
    not_imp, unpaired = section_audit_files(out)
    bad = section_coverage(out)
    nb = section_banned(out)
    viol = section_imports(out)
    section_toolchain(out)
    out.insert(5, f'Summary: {len(not_imp)} audit files not compiled; {len(unpaired)} unpaired check blocks; '
                  f'{len(bad)} cited theorems flagged; {nb} matches of banned constructs; '
                  f'{len(viol)} import-rule exceptions.\n')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
