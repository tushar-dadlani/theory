#!/usr/bin/env python3
"""Triage of the `Classical.choice` headlines: groups A/B/C and their classical entry points.

    python3 -I scripts/classical_triage.py collect  OUTDIR        # write HEADLINES/MODULES inputs
    python3 -I scripts/classical_triage.py classify OUTDIR [TSV]  # read OUTDIR/out*.txt, write TSV

Run from `lean/`. `collect` reads every guard in TDLean/Audit/** whose recorded axioms include
`Classical.choice` (the `/-- info: ... -/` docstring before `#print axioms <decl>`) and writes
OUTDIR/h.txt (decls), OUTDIR/m.txt (the Audit modules holding those guards) and
OUTDIR/guards.json. Then run the compiled `scripts/ClassicalTriage.lean` with
HEADLINES=OUTDIR/h.txt MODULES=OUTDIR/m.txt OUT=OUTDIR/out.txt (several out*.txt files are fine;
see docs/constructive/README.md for the capped command line). `classify` turns the out*.txt files
into the TSV (default ../docs/constructive/classical_triage.tsv) and prints the summary tables.

The classification is mechanical, from the entry points the Lean tool reports (G: whole closure,
T: statement only), plus the manual OVERRIDES below; docs/constructive/README.md records the spot
checks. First match wins:

  C  the STATEMENT reaches a choice operator or an undecidable test (LOGICAL): `Classical.choose`,
     `Exists.choose`, `limUnder`, `Real.decidableLT/LE/Eq`, `Complex.instDecidableEq`, `Set.ncard`,
     ... Subgroups: C-piecewise (an `if` on a real/complex comparison in a definition the
     statement uses, e.g. a totalised `ln`), C-choiceop, C-card, C-logical (manual: the logical
     form itself, e.g. real trichotomy). In an Audit bridge whose only such operator is the
     `limUnder` inside `toReal`/`toC`, the row is a B-bridge instead.
  B  the statement (B-stmt, B-arith) or the proof (B-proof) reaches mathlib's ℝ/ℂ/analysis
     (ANALYTIC; choice is built into mathlib's ℝ: `Real.instZero`, `Real.instLE`, ... use it).
     B-arith: ℝ/ℂ used only through their basic instances (no exp/log/norm/limits/integrals).
     B-bridge: the decl lives in a TDLean/Audit module (a bridge to a mathlib statement).
     Normed-instance paths (`Int.instNormedCommRing` & co., STRUCTURAL) do not count as analysis.
  A  neither: choice enters through library lemmas, instances or tactics (A-proof), or the
     statement mentions a choice-dependent discrete library definition (A-stmt: core `ℚ`,
     `Nat.minFac`, a derived `Fintype`, `ZMod p` as a field, ...).
"""
import collections, glob, json, os, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent  # lean/

ANALYTIC = re.compile(
    r'^Mathlib\.(Analysis|Topology|MeasureTheory|Probability|Data\.Real|Data\.Complex|'
    r'Data\.NNReal|Data\.EReal|Data\.ENNReal|Order\.Filter|Order\.Liminf|Dynamics|Geometry\.Manifold|'
    r'NumberTheory\.(LSeries|Harmonic|ZetaValues|EulerProduct|ModularForms|Padics|SumPrimeReciprocals|'
    r'Bertrand|VonMangoldt|ArithmeticFunction\.VonMangoldt|Chebyshev|Transcendental|'
    r'DirichletCharacter\.Bounds|Liouville|Rayleigh|FLT|ClassNumber|NumberField\.(Embeddings|Units|CanonicalEmbedding)|'
    r'Cyclotomic\.(Embeddings|PrimitiveRoots))|'
    r'Algebra\.Order\.CauSeq|LinearAlgebra\.Matrix\.(Hermitian|Spectrum|PosDef)|InnerProduct|'
    r'Combinatorics\.Additive|RingTheory\.(PowerSeries\.WellKnown|LaurentSeries))')

# Normed-structure instance paths: e.g. `CommRing ℤ` found through `Int.normedCommRing` drags in
# `NormedCommRing.toNormedRing`; these live in Analysis.Normed.* but are not analysis.
STRUCTURAL = re.compile(r'^Mathlib\.Analysis\.Normed\.(Ring|Field|Group)\.')


def analytic(m):
    return bool(ANALYTIC.match(m)) and not STRUCTURAL.match(m)


# Statement-level entry points that are logical principles or choice operators (C candidates).
# Classical.propDecidable is NOT in this list: in a statement it usually means an `if` on a
# decidable-in-fact predicate (a restatement with an explicit Decidable instance fixes it).
LOGICAL = re.compile(
    r'^(Classical\.(choose|choice|epsilon|indefiniteDescription|axiomOfChoice|skolem|'
    r'inhabited_of_nonempty|arbitrary|ofNonempty)|Exists\.choose|Function\.(invFun|surjInv|partialInv)|'
    r'Set\.ncard|Set\.encard|Cardinal|Real\.sSup|Real\.sInf|Real\.decidable|'
    r'Real\.instDecidable|Complex\.instDecidableEq|limUnder|lim$|Zorn|zorn|WellFounded\.min)')

FAMILIES = [
    ('classical', r'^Init\.Classical|^Mathlib\.Logic\.(Basic|Classical)|^Init\.PropLemmas|^Init\.Core|^Init\.ByCases'),
    ('tactic', r'^Mathlib\.Tactic\.|^Init\.(Omega|Grind)|^Lean\.'),
    ('polynomial', r'^Mathlib\.(Algebra|RingTheory)\.Polynomial|^Mathlib\.RingTheory\.'),
    ('rat/field', r'Rat|Mathlib\.Algebra\.(Field|Order\.Field|GroupWithZero)|DivisionRing'),
    ('zmod/crt', r'ZMod|ModEq|CharP|Mathlib\.Data\.Int\.GCD|Coprime'),
    ('primes', r'Prime|Factors|Factorization|Squarefree|PNat|Mathlib\.NumberTheory\.'),
    ('finite', r'Fintype|Finset|Multiset|Finite|Init\.Data\.List|Mathlib\.Data\.(List|Fin|Sigma|Prod|Option|Set)|'
               r'Equiv|BigOperators|Init\.Data\.(Array|Fin)|Batteries\.Data\.(List|Array)'),
    ('order/int', r'^Mathlib\.(Order|Algebra\.Order)|Order|Init\.Data\.(Nat|Int)|Mathlib\.Data\.(Nat|Int)|'
                  r'Mathlib\.Algebra\.(Ring|Group|Module|Algebra)'),
    ('linalg/matrix', r'LinearAlgebra|Matrix'),
]


def family(module):
    for fam, pat in FAMILIES:
        if re.search(pat, module):
            return fam
    return 'other'


def collect(outdir):
    rows = collections.OrderedDict()
    for f in sorted(glob.glob(str(ROOT / 'TDLean/Audit/**/*.lean'), recursive=True)):
        t = open(f).read()
        for m in re.finditer(r"/--\s*info:(.*?)-/\s*#guard_msgs[^\n]*\n\s*#print axioms (\S+)", t, re.S):
            if 'Classical.choice' in m.group(1):
                # the docstring carries the fully qualified name; `#print axioms` may use a
                # name relative to an enclosing namespace
                q = re.match(r"\s*'(.*?)'\s+depends on axioms", m.group(1), re.S)
                name = q.group(1) if q else m.group(2)
                rows.setdefault(name, []).append(os.path.relpath(f, ROOT))
    os.makedirs(outdir, exist_ok=True)
    pathlib.Path(outdir, 'h.txt').write_text('\n'.join(rows) + '\n')
    mods = sorted({g[:-5].replace('/', '.') for v in rows.values() for g in v})
    pathlib.Path(outdir, 'm.txt').write_text('\n'.join(mods) + '\n')
    pathlib.Path(outdir, 'guards.json').write_text(json.dumps(rows, indent=0))
    print(f'{sum(len(v) for v in rows.values())} guards, {len(rows)} decls, {len(mods)} guard files')


def parse(paths):
    rows, cur = {}, None
    for p in paths:
        for line in open(p):
            f = line.rstrip('\n').split('\t')
            if len(f) < 2 or (f[0] in 'GTK' and len(f) < 3) or (f[0] == 'H' and len(f) < 4):
                continue  # truncated last line of a run in progress
            if f[0] == 'H':
                cur = rows.setdefault(f[1], {'name': f[1], 'module': f[2], 'choice': f[3] == '1',
                                             'gw': {}, 'tg': {}, 'cls': {}})
            elif f[0] == 'M':
                rows.setdefault(f[1], {'name': f[1], 'module': '?', 'choice': None, 'gw': {}, 'tg': {},
                                       'cls': {}})
                cur = None
            elif f[0] == 'G':
                cur['gw'][f[1]] = f[2]
            elif f[0] == 'T':
                cur['tg'][f[1]] = f[2]
            elif f[0] == 'K':
                cur['cls'][f[1]] = f[2]
    return rows


def area(module):
    """`TDLean.<Area>.…` → Area. Declarations living in `TDLean/Audit/` modules (bridges to mathlib
    statements, BSD ledgers, the RVZ* files) are reported as '<Area> (Audit)' by topic."""
    p = module.split('.')
    if p[0] != 'TDLean' or len(p) < 2:
        return module
    if p[1] == 'Audit' and len(p) > 2:
        b = p[2]
        for key, a in [('BridgeBSD', 'Millennium'), ('BSD', 'Millennium'), ('RVZ', 'Millennium'),
                       ('BridgeMillennium', 'Millennium'), ('BridgeYM', 'Millennium'),
                       ('BridgeCx', 'Spectral'), ('BridgeZeta', 'Spectral'), ('BridgeRH', 'Spectral'),
                       ('BridgeMathlib', 'Spectral'), ('BridgeXi', 'Spectral'), ('BridgeDH', 'Spectral'),
                       ('SpectralZeros', 'Spectral'), ('BridgePNT', 'PNT')]:
            if b.startswith(key):
                return a + ' (Audit)'
        return 'Audit (other)'
    return p[1]


def source_file(module):
    return ROOT / (module.replace('.', '/') + '.lean')


_src_cache = {}


def statement(name, module):
    """The source text of the declaration header up to `:=`/`where`/`|` (best effort)."""
    f = source_file(module)
    if not f.exists():
        return ''
    if f not in _src_cache:
        _src_cache[f] = f.read_text()
    t = _src_cache[f]
    short = name.split('.')[-1]
    m = re.search(r'(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive)\s+(?:\S+\.)?' + re.escape(short) +
                  r'(?=[\s:(\[{])', t)
    if not m:
        return ''
    body = t[m.start(): m.start() + 3000]
    end = re.search(r':=|\bwhere\b|\n\s*\|', body)
    s = body[: end.start()] if end else body[:600]
    s = re.sub(r'\s+', ' ', s).strip()
    return s[:500]


def line_of(name, module):
    f = source_file(module)
    if not f.exists():
        return 0
    short = re.escape(name.split('.')[-1])
    for i, l in enumerate(f.read_text().splitlines(), 1):
        if re.search(r'\b(theorem|lemma|def|abbrev|instance)\s+(?:\S+\.)?' + short + r'(?=[\s:(\[{])', l):
            return i
    return 0


# Manual overrides from spot checks (docs/constructive/README.md, "Spot checks"):
# decl -> (group, subgroup, note).
_LOGICAL = 'C-logical'
OVERRIDES = {
    # logic over arbitrary Props (found in the spot check of A rows whose proofs use LEM/DNE)
    'TDLean.Complexity.CoqCover1.verified_iff_no_obstruction': (
        'C', _LOGICAL, 'manual: Verified φ ↔ ∀ i, ¬¬φ i i is double-negation elimination; reword '
        'with ¬¬ on the left or assume DecidablePred'),
    'TDLean.Category.CoqCover2.lawvere_diag_facts': (
        'C', _LOGICAL, 'manual: toposProved φ ↔ ∀ t, ¬¬φ t t is DNE; keep the → direction or assume decidability'),
    'TDLean.Category.CoqCover2.TOPOS_PROVER_MASTER': (
        'C', _LOGICAL, 'manual: ¬ goalProved g → ∃ t, ¬ g.chi t is ¬∀ → ∃¬ (needs LEM/Markov); '
        'assume a decidable, finite token type or drop the conjunct'),
    'TDLean.NumberTheory.CoqCover3.NatInterval.nat_pred_algebra': (
        'C', _LOGICAL, 'manual: predUnion P (predCompl P) = predFull is LEM for P; assume DecidablePred P'),
    'TDLean.Synthesis.Tower.observer_exists_unique': (
        'C', _LOGICAL, 'manual: least element of an arbitrary ℕ-predicate; add [DecidablePred S] (Nat.find)'),
    'TDLean.Spectral.CZeroFree.bounded_has_max': (
        'C', _LOGICAL, 'manual: maximum of an arbitrary bounded ℕ-predicate; add [DecidablePred P]'),
    'TDLean.Foundations.CoqCover4.SpaceFromLight.bh_zones': (
        'C', _LOGICAL, 'manual: real trichotomy (r < rs ∨ r = rs ∨ r > rs) is LPO; reword as '
        'approximate splitting (∀ ε > 0, r < rs + ε ∨ rs - ε < r) or take decidability as hypothesis'),
    'TDLean.Spectral.CIdentityPropDom.U_empty_or_univ': (
        'C', _LOGICAL, 'manual: {z | U z} = ∅ ∨ = univ for an arbitrary Prop U is LEM-strength; '
        'reword as (∃ z, U z) → ∀ z, U z (connectedness as an implication)'),
    'TDLean.Spectral.SelbergSignedExtremes.alpha_eq_max_filter': (
        'C', _LOGICAL, 'manual: Filter.limsup/liminf of a real sequence need not exist constructively; '
        'reword with the limsup values given as data (is_limsup hypotheses with moduli)'),
    'TDLean.Spectral.XiRmin.rmin_eq_sInf': (
        'C', _LOGICAL, 'manual: sInf of the moduli of all zeros; reword as an explicit first zero plus '
        'a zero-free disc of that radius (both available constructively at small height)'),
    'TDLean.Spectral.XiProdFactor.xi_hadamard_exists': (
        'C', _LOGICAL, 'manual: ∃ enumeration of ALL zeros of ξ (with ↔); constructively needs an '
        'algorithm listing the zeros (argument principle + root isolation per disc): research-level'),
    'TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_strong': (
        'C', _LOGICAL, 'manual: enumeration of all zeros via Classical.choose (grho); see xi_hadamard_exists'),
    'TDLean.Spectral.XiHadamardUncond.xi_hadamard_unconditional_FE': (
        'C', _LOGICAL, 'manual: enumeration of all zeros via Classical.choose (grho); see xi_hadamard_exists'),
    'TDLean.Spectral.XiLogDerivUncond.xi_logderiv_const': (
        'C', _LOGICAL, 'manual: sum over an enumeration of all zeros (grho, Classical.choose); see xi_hadamard_exists'),
}


COARSE = [
    ('Classical.* (explicit)', r'^Classical\.', None),
    ('mathlib ℝ (Real.* defs/instances)', None, r'^Mathlib\.(Data\.Real|Data\.NNReal|Data\.EReal|Data\.ENNReal)'),
    ('mathlib ℂ (Complex.*)', None, r'^Mathlib\.(Data\.Complex|Analysis\.Complex|Analysis\.SpecialFunctions\.Complex)'),
    ('special functions (exp/log/pow/trig/Gamma/zeta)', None, r'^Mathlib\.(Analysis\.SpecialFunctions|NumberTheory\.(LSeries|Harmonic|ZetaValues))'),
    ('calculus/integration/measure', None, r'^Mathlib\.(Analysis\.Calculus|MeasureTheory|Analysis\.Analytic)'),
    ('topology/filters/limits', None, r'^Mathlib\.(Topology|Order\.Filter|Order\.Liminf)'),
    ('normed-instance path (ℤ as NormedCommRing)', None, r'^Mathlib\.Analysis\.Normed\.(Ring|Field|Group)\.'),
    ('other analysis', None, r'^Mathlib\.(Analysis|Probability|Dynamics|Geometry)'),
    ('tactics (linarith/norm_num/omega/simp lemmas)', None, r'^Mathlib\.Tactic|^Init\.(Omega|Grind)|^Lean\.'),
    ('ℚ (core Rat, mathlib Rat)', r'^(Rat\.|NNRat|instRat|Rat$)', r'Rat'),
    ('fields/division', None, r'^Mathlib\.Algebra\.(Field|GroupWithZero|Order\.Field)'),
    ('ZMod/CharP/CRT', None, r'ZMod|CharP|ModEq|Mathlib\.Data\.Int\.GCD'),
    ('Fintype/Finset/Multiset', None, r'Fintype|Finset|Multiset|Mathlib\.Data\.Fin\b|Mathlib\.Data\.Fin\.|BigOperators|Mathlib\.Data\.Set|Mathlib\.Order\.Fin|Finite'),
    ('polynomials/ring theory', None, r'Polynomial|Mathlib\.RingTheory|Mathlib\.FieldTheory'),
    ('number theory (primes, factorization, ...)', None, r'^Mathlib\.NumberTheory|Prime|Factor|Squarefree'),
    ('elliptic curves / algebraic geometry', None, r'AlgebraicGeometry'),
    ('linear algebra / matrices', None, r'LinearAlgebra|Matrix'),
    ('order/lattice/ordered-ring instances', None, r'^Mathlib\.(Order|Algebra\.Order)'),
    ('core List/Nat/Int lemmas', None, r'^Init\.|^Std\.|^Batteries\.|^Mathlib\.Data\.(List|Nat|Int|Option|Prod|Sigma)'),
]


def coarse(e, m):
    for label, npat, mpat in COARSE:
        if (npat and re.search(npat, e)) or (mpat and re.search(mpat, m)):
            return label
    return 'other mathlib algebra/logic'


def classify(r):
    """Return (group, subgroup, note)."""
    if r['name'] in OVERRIDES:
        return OVERRIDES[r['name']]
    gw, tg = r['gw'], r['tg']
    an_g = sorted(g for g, m in gw.items() if analytic(m))
    an_t = sorted(g for g, m in tg.items() if analytic(m))
    log_t = sorted(g for g in tg if LOGICAL.match(g))
    if log_t:
        kinds = []
        if any(re.match(r'Real\.(decidable|instDecidable)|Complex\.instDecidableEq', g) for g in log_t):
            kinds.append('piecewise')
        if any(re.match(r'Classical\.|Exists\.choose|Function\.|limUnder|lim$|Zorn|zorn|WellFounded', g)
               for g in log_t):
            kinds.append('choiceop')
        if any(re.match(r'Set\.(ncard|encard)|Cardinal', g) for g in log_t):
            kinds.append('card')
        if any(re.match(r'Real\.s(Sup|Inf)', g) for g in log_t):
            kinds.append('sup')
        where = 'over ℝ/ℂ' if an_t else 'discrete'
        return 'C', 'C-' + '+'.join(kinds or ['other']), (
            f'statement ({where}) uses ' + ', '.join(log_t[:4]))
    if an_t:
        # ℝ/ℂ used only algebraically: every analytic entry point (statement and proof) is a basic
        # Real/Complex instance or def (no exp/log/sqrt/π, norms, limits, integrals, ...)
        arith = all(re.match(r'^Mathlib\.Data\.(Real|Complex)\.Basic$', gw.get(g, tg.get(g, '')))
                    for g in an_t + an_g)
        if arith:
            return 'B', 'B-arith', ('statement over ℝ/ℂ used algebraically only (' + ', '.join(an_t[:3])
                                    + '); restate over Constructive R/Cx (ring, order, apartness) or ℚ/ℚ(i)')
        return 'B', 'B-stmt', 'statement over mathlib ℝ/ℂ/analysis (' + ', '.join(an_t[:3]) + ')'
    if an_g:
        return 'B', 'B-proof', 'statement discrete, proof uses mathlib analysis (' + ', '.join(an_g[:3]) + ')'
    fams = sorted({family(m) for m in gw.values()})
    if tg:
        return 'A', 'A-stmt', ('statement mentions choice-dependent library defs ' + ', '.join(sorted(tg)[:3])
                               + '; families ' + '/'.join(fams))
    return 'A', 'A-proof', 'proof-level only; families ' + '/'.join(fams)


def entry_points(r, k=8):
    """Most informative entry points first: Classical.*, then statement ones, then the rest."""
    gw = r['gw']
    order = sorted(gw, key=lambda g: (not g.startswith('Classical.'), g not in r['tg'], g))
    s = ', '.join(order[:k])
    if len(order) > k:
        s += f', … (+{len(order) - k})'
    return s


def main():
    cmd, outdir = sys.argv[1], sys.argv[2]
    if cmd == 'collect':
        return collect(outdir)
    tsv = sys.argv[3] if len(sys.argv) > 3 else str(ROOT.parent / 'docs/constructive/classical_triage.tsv')
    guards = json.loads(pathlib.Path(outdir, 'guards.json').read_text())
    rows = parse(sorted(glob.glob(os.path.join(outdir, 'out*.txt'))))
    out = ['decl\tsource_file\tguard_file\tgroup\tsubgroup\tarea\tentry_points\tnote']
    stats = collections.Counter()
    subs = collections.Counter()
    grp = {}
    by_area = collections.defaultdict(collections.Counter)
    ep_count = collections.Counter()
    ep_mod = {}
    ep_by_group = collections.defaultdict(collections.Counter)
    cls_count = collections.Counter()
    missing = []
    for name, gfiles in guards.items():
        r = rows.get(name)
        if r is None or r['choice'] is None:
            missing.append(name)
            continue
        if not r['choice']:
            g, sub, note = '-', '-', 'no Classical.choice found by the walk (check guard / tool)'
        else:
            g, sub, note = classify(r)
            log_t = {x for x in r['tg'] if LOGICAL.match(x)}
            if g == 'C' and r['module'].startswith('TDLean.Audit.') and log_t <= {'limUnder'}:
                # the only choice operator is `limUnder` inside the bridge maps `toReal`/`toC`
                g = 'B'
            if g == 'B' and r['module'].startswith('TDLean.Audit.'):
                # a bridge: states a constructive/certificate result in mathlib's terms (ℝ, ℂ,
                # L-series, elliptic curves); choice is in the target language itself
                sub, note = 'B-bridge', 'Audit bridge to mathlib statement; ' + note
        subs[sub] += 1
        if r['cls']:
            note += '; direct Classical.* in ' + ', '.join(f'{k}←{u.split(".")[-1]}' for k, u in
                                                          sorted(r['cls'].items())[:3])
        a = area(r['module'])
        stats[g] += 1
        grp[name] = g
        by_area[a][g] += 1
        for e, m in r['gw'].items():
            ep_count[e] += 1
            ep_mod[e] = m
            ep_by_group[g][e] += 1
        for k in r['cls']:
            cls_count[k] += 1
        src = os.path.relpath(source_file(r['module']), ROOT.parent)
        ln = line_of(name, r['module'])
        out.append('\t'.join([name, f'{src}:{ln}' if ln else src, ','.join(gfiles), g, sub, a,
                              entry_points(r), note.replace('\t', ' ')]))
    pathlib.Path(tsv).parent.mkdir(parents=True, exist_ok=True)
    pathlib.Path(tsv).write_text('\n'.join(out) + '\n')
    print('groups:', dict(stats), 'subgroups:', dict(subs), 'missing:', len(missing), missing[:10])
    print('\nby area:')
    for a, c in sorted(by_area.items(), key=lambda kv: -sum(kv[1].values())):
        print(f'  {a:28} total {sum(c.values()):5}  A {c["A"]:5}  B {c["B"]:5}  C {c["C"]:5}  - {c["-"]:3}')
    print('\ntop entry points (all groups):')
    for e, c in ep_count.most_common(40):
        print(f'  {c:5}  {e}  [{ep_mod[e]}]  A:{ep_by_group["A"][e]} B:{ep_by_group["B"][e]} C:{ep_by_group["C"][e]}')
    print('\ntop entry points in group A:')
    for e, c in ep_by_group['A'].most_common(40):
        print(f'  {c:5}  {e}  [{ep_mod[e]}]')
    print('\nentry-point families (headlines reaching >=1 entry point of the family), per group:')
    famc = collections.defaultdict(collections.Counter)
    tiers = collections.Counter()
    for name in guards:
        r = rows.get(name)
        if not r or not r['choice']:
            continue
        g = grp[name]
        fs = {coarse(e, m) for e, m in r['gw'].items()}
        for f in fs:
            famc[f][g] += 1
        if g == 'A':
            cheap = {'Classical.* (explicit)', 'tactics (linarith/norm_num/omega/simp lemmas)',
                     'order/lattice/ordered-ring instances', 'core List/Nat/Int lemmas',
                     'normed-instance path (ℤ as NormedCommRing)'}
            tiers['A1 tooling only' if fs <= cheap else
                  'A2 + Fintype/Finset/ZMod' if fs <= cheap | {'Fintype/Finset/Multiset', 'ZMod/CharP/CRT'} else
                  'A3 + ℚ (core Rat) / fields' if fs <= cheap | {'Fintype/Finset/Multiset', 'ZMod/CharP/CRT', 'ℚ (core Rat, mathlib Rat)', 'fields/division'} else
                  'A4 other (polynomials, primes, number fields, EC, ...)'] += 1
    for f, c in sorted(famc.items(), key=lambda kv: -sum(kv[1].values())):
        print(f'  {sum(c.values()):5}  {f:52} A {c["A"]:5}  B {c["B"]:5}  C {c["C"]:5}')
    print('\ngroup A tiers (by entry-point families):')
    for t, c in sorted(tiers.items()):
        print(f'  {c:5}  {t}')
    print('\ndirect Classical.* uses in TDLean code (headlines reaching):')
    for e, c in cls_count.most_common(20):
        print(f'  {c:5}  {e}')


if __name__ == '__main__':
    main()
