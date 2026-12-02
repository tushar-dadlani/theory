"""Discovery loop, round 3: generated ternary-form features (Waldspurger/Tunnell-shaped candidates).

Features.  Theta counts r_Q(n) = #{(x,y,z) in Z^3 : a x^2 + b y^2 + c z^2 = n} for every diagonal form
  Q = (a, b, c), a <= b <= c, coefficients in COEF, at least one coefficient odd (so Q represents odd n),
  plus a small base {1, a_n, (a*mu)(n)} (a_n = 32a2, (a*mu) from round 1, D1).

Shapes tried, per target T and domain (odd squarefree n in one class mod 8, so units chi(n) are constant):
  Q1  T = c * r_Q^2                       (single form, Waldspurger with one theta lift)
  Q2  T = c1 r_Q1^2 + c2 r_Q1 r_Q2 + c3 r_Q2^2   (Tunnell shape: c (r_Q1 - lambda r_Q2)^2 and more)
      -- only tried when T passes the square-class prefilter (all nonzero T(n) have the same sign and
         T(n)/T(n0) is a rational square), so the search stays honest and fast;
  L   T = sum of <= 2 features (forms or base), or base pair + one form.

Gates: training n < split, then the candidate must hold on EVERY held-out n in [split, limit);
a candidate is flagged DEGENERATE if its features are constant on the held-out domain.
Novelty: OEIS lookup (--oeis) of the target sequence; 'literature' to be filled in by hand.

usage: python3 discover3.py [limit] [split] [--oeis]      (defaults 900, 350; ~ a few minutes)
Writes discover3_report.json to the cwd.
"""
import sys, json, math, itertools, urllib.request, urllib.parse
from fractions import Fraction
from arith import kap, factor, jacobi

args = [a for a in sys.argv[1:] if not a.startswith('--')]
LIMIT = int(args[0]) if args else 900
SPLIT = int(args[1]) if len(args) > 1 else 350
OEIS = '--oeis' in sys.argv

# ---------------- features: ternary theta counts ----------------
COEF = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32]
def theta1(c, N):
    t = [0]*(N + 1); x = 0
    while c*x*x <= N:
        t[c*x*x] += 1 if x == 0 else 2; x += 1
    return t
def mul(s, t, N):
    out = [0]*(N + 1)
    for i, si in enumerate(s):
        if si:
            for j in range(0, N + 1 - i):
                if t[j]: out[i + j] += si*t[j]
    return out
TH = {c: theta1(c, LIMIT) for c in COEF}
PAIR = {}
FORMS = {}
for a, b, c in itertools.combinations_with_replacement(COEF, 3):
    if a % 2 == 0 and b % 2 == 0 and c % 2 == 0: continue
    if (a, b) not in PAIR: PAIR[(a, b)] = mul(TH[a], TH[b], LIMIT)
    FORMS['r(%d,%d,%d)' % (a, b, c)] = mul(PAIR[(a, b)], TH[c], LIMIT)
# drop forms with identical counts on odd n (keep the first, i.e. the smallest coefficients)
seen = {}
for k in list(FORMS):
    key = tuple(FORMS[k][1::2])
    if key in seen: del FORMS[k]
    else: seen[key] = k

def coeffs_32a2(N):
    c = [0]*(N+1); c[1] = 1
    for k in range(1, N//4 + 1):
        for e in (4*k, 8*k):
            if e > N: continue
            for _ in range(2):
                for i in range(N, e - 1, -1): c[i] -= c[i - e]
    return c
AN = coeffs_32a2(LIMIT + 5)
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def mu(n):
    f = factor(n) if n > 1 else []
    return 0 if len(set(f)) != len(f) else (-1)**len(f)
BASE = {'1': lambda n: 1, 'a_n': lambda n: AN[n], '(a⋆μ)(n)': lambda n: sum(AN[d]*mu(n // d) for d in divisors(n))}

def feat(name, n):
    return FORMS[name][n] if name in FORMS else BASE[name](n)

# ---------------- targets ----------------
chi4 = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
chi8 = lambda n: 0 if n % 2 == 0 else (1 if n % 8 in (1, 7) else -1)
def inv(a, n):
    try: return pow(a, -1, n)
    except ValueError: return None
KC = {}
def K(n):
    if n not in KC: KC[n] = [kap(4*a, n) for a in range(n)]
    return KC[n]
def tw(w): return lambda n: [sum(w(a, n)*K(n)[a][c] for a in range(n)) for c in (0, 1)]
def sq(m): return lambda n: [sum(kap(m*a*a, n)[c] for a in range(n)) for c in (0, 1)]
def cmul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
TARGETS = {
    'Σ (a/n) κ  [calibration: Tunnell]': tw(lambda a, n: jacobi(a, n)),
    'Σ χ₋₄(a) κ': tw(lambda a, n: chi4(a)),
    'Σ χ₈(a) κ': tw(lambda a, n: chi8(a)),
    'Σ χ₋₈(a) κ': tw(lambda a, n: chi4(a)*chi8(a)),
    'Σ a κ': tw(lambda a, n: a),
    'Σ κ(4a²/n)': sq(4), 'Σ κ(12a²/n)': sq(12),
    'Σ κ(4a/n)κ(4a⁻¹/n)': lambda n: [sum(cmul(K(n)[a], K(n)[inv(a, n)])[c]
                                        for a in range(1, n) if inv(a, n) is not None) for c in (0, 1)],
}

# ---------------- exact solve ----------------
def solve(rows, ys):
    m = len(rows[0]); A = [[Fraction(x) for x in r] + [Fraction(y)] for r, y in zip(rows, ys)]
    piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; iv = 1 / A[r][c]; A[r] = [x*iv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f*y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(all(x == 0 for x in row[:m]) and row[m] != 0 for row in A): return None
    sol = [Fraction(0)]*m
    for i, c in enumerate(piv): sol[c] = A[i][m]
    return sol

def fit(cols, Y):
    """exact fit Y = sum sol_i cols_i on all rows, or None. Tries a few row windows (rank deficiency)."""
    n = len(Y); w = min(n, 3*len(cols) + 6)
    for start in list(range(0, max(1, n - w + 1), max(1, (n - w) // 5 or 1)))[:6]:
        sol = solve([[c[i] for c in cols] for i in range(start, start + w)], Y[start:start + w])
        if sol is None: return None
        if all(sum(x*c[i] for x, c in zip(sol, cols)) == Y[i] for i in range(n)): return sol
    return None

def is_rat_square(f):
    f = Fraction(f)
    if f < 0: return False
    a, b = f.numerator, f.denominator
    return math.isqrt(a)**2 == a and math.isqrt(b)**2 == b

def square_class(Y):
    nz = [y for y in Y if y]
    if len(nz) < 4: return False
    return all(is_rat_square(Fraction(y, nz[0])) for y in nz)

def oeis(seq):
    if not OEIS: return None
    if len(set(seq)) < 3 or sum(1 for x in seq if x) < 6: return 'skipped (trivial or sparse sequence)'
    try:
        url = 'https://oeis.org/search?' + urllib.parse.urlencode({'q': ','.join(map(str, seq[:12])), 'fmt': 'json'})
        req = urllib.request.Request(url, headers={'User-Agent': 'explore-script/1.0'})
        with urllib.request.urlopen(req, timeout=15) as r: data = json.load(r)
        res = data.get('results') if isinstance(data, dict) else data
        return [('A%06d' % x['number'], x['name']) for x in (res or [])[:3]]
    except Exception as e:
        return 'lookup failed: %s' % e

def squarefree(n): f = factor(n) if n > 1 else []; return len(set(f)) == len(f)
DOMAINS = {'odd sqfree n ≡ %d (8)' % r: (lambda n, r=r: n % 8 == r and squarefree(n)) for r in (1, 3, 5, 7)}

VC = {}
def search(tname, comp, dname, pred):
    tr = [n for n in range(3, SPLIT) if pred(n)]
    te = [n for n in range(SPLIT, LIMIT) if pred(n)]
    def val(n):
        if (tname, n) not in VC: VC[(tname, n)] = TARGETS[tname](n)
        return VC[(tname, n)][comp]
    Y = [val(n) for n in tr]
    label = '%s %s  [%s]' % ('Re' if comp == 0 else 'Im', tname, dname)
    if all(y == 0 for y in Y):
        cand = ('identically 0', [], [], lambda n: 0)
    else:
        cand = None
        FC = {f: [feat(f, n) for n in tr] for f in list(BASE) + list(FORMS)}
        names = list(BASE) + list(FORMS)
        # L: one or two features
        for k in (1, 2):
            for B in itertools.combinations(names, k):
                sol = fit([FC[b] for b in B], Y)
                if sol is not None and any(sol):
                    cand = ('linear', B, sol, None); break
            if cand: break
        # L3: two base features + one form
        if cand is None:
            for B0 in itertools.combinations(BASE, 2):
                for f in FORMS:
                    B = B0 + (f,); sol = fit([FC[b] for b in B], Y)
                    if sol is not None and sol[2] != 0: cand = ('linear', B, sol, None); break
                if cand: break
        # Q1 / Q2: quadratic in theta counts, only for square-class targets
        if cand is None and square_class(Y):
            for f in FORMS:
                col = [x*x for x in FC[f]]; sol = fit([col], Y)
                if sol is not None and sol[0]: cand = ('quadratic', (f + '²',), sol, None); break
            if cand is None:
                fl = list(FORMS)
                for f, g in itertools.combinations(fl, 2):
                    a, b = FC[f], FC[g]
                    cols = [[x*x for x in a], [x*y for x, y in zip(a, b)], [y*y for y in b]]
                    # cheap float screen on 3 rows before the exact fit
                    sol = fit(cols, Y)
                    if sol is not None and any(sol):
                        cand = ('quadratic', (f + '²', f + '·' + g, g + '²'), sol, None); break
        if cand is None:
            print('%-12s %s  (square-class: %s)' % ('none', label, square_class(Y)))
            return {'target': label, 'verdict': 'no candidate', 'square_class': square_class(Y)}
        kind, B, sol, _ = cand
        def pv(n, B=B, sol=sol):
            tot = Fraction(0)
            for b, c in zip(B, sol):
                if b.endswith('²'): v = feat(b[:-1], n)**2
                elif '·' in b and b.startswith('r('):
                    f, g = b.split('·'); v = feat(f, n)*feat(g, n)
                else: v = feat(b, n)
                tot += c*v
            return tot
        cand = (kind + ': ' + ' + '.join('%s·%s' % (c, b) for b, c in zip(B, sol) if c), B, sol, pv)
    fails = [n for n in te if cand[3](n) != val(n)]
    feats = [b for b, c in zip(cand[1], cand[2]) if c]
    degenerate = bool(feats) and all(len({cand[3](n) for n in te}) <= 1 for _ in [0])
    entry = {'target': label, 'candidate': cand[0], 'train': len(tr), 'test': len(te),
             'held_out_failures': len(fails), 'first_fail': fails[:3], 'degenerate': degenerate,
             'verdict': 'SURVIVES' if not fails else 'rejected'}
    if not fails:
        seq = [val(n) for n in range(3, 400) if pred(n)][:16]
        entry['sequence'] = seq; entry['oeis'] = oeis(seq); entry['literature'] = 'TODO'
    print('%-12s %s  %s   [train %d, test %d, fails %d]%s' % (entry['verdict'], label, cand[0], len(tr), len(te),
          len(fails), '  (DEGENERATE: constant on held-out)' if degenerate else ''))
    return entry

if __name__ == '__main__':
    print('%d distinct ternary forms (on odd n), %d base features' % (len(FORMS), len(BASE)))
    report = []
    for tname in TARGETS:
        for comp in (0, 1):
            for dname, pred in DOMAINS.items():
                report.append(search(tname, comp, dname, pred)); sys.stdout.flush()
    json.dump(report, open('discover3_report.json', 'w'), indent=1, ensure_ascii=False)
