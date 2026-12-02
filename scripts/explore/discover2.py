"""Discovery loop, round 2: automatically generated features and richer κ targets.

Features.  A library of multiplicative functions: Dirichlet convolutions of up to 3 primitives from
  {1, μ, id, id·μ, χ₋₄, χ₋₄μ, χ₈, χ₈μ, χ₋₈, χ₋₈μ, a, a·χ₈, a·χ₋₄}
  where a = a_n(32a2), χ₋₄ = (−4/·), χ₈ = (2/·), χ₋₈ = χ₋₄χ₈.
  Values are computed on prime powers only (multiplicativity).

Targets.  Sums over a < n of twisted κ(4a/n) and related objects (see TARGETS); Re and Im separately.

Gates.  For each target T on odd n:
  1. multiplicative?  T(mk) = T(m)T(k) on coprime training pairs;
     if so, match T against the library on training prime powers (also ±T, 2T, T/2);
  2. otherwise, a linear fit with ≤ 2 library or simple-basis terms on training n;
  3. held-out: the candidate must hold on EVERY odd n in [split, limit);
  4. novelty: OEIS lookup (--oeis) of the odd-n sequence; literature field for hand-checking.

usage: python3 discover2.py [limit] [split] [--oeis]      (defaults 1200, 400)
"""
import sys, json, math, itertools, urllib.request, urllib.parse
from fractions import Fraction
from arith import kap, factor, isprime, jacobi, tunnell

args = [a for a in sys.argv[1:] if not a.startswith('--')]
LIMIT = int(args[0]) if args else 1200
SPLIT = int(args[1]) if len(args) > 1 else 400
OEIS = '--oeis' in sys.argv

# ---------------- primitives ----------------
def coeffs_32a2(N):
    c = [0]*(N+1); c[1] = 1
    for k in range(1, N//4 + 1):
        for e in (4*k, 8*k):
            if e > N: continue
            for _ in range(2):
                for i in range(N, e - 1, -1): c[i] -= c[i - e]
    return c
AN = coeffs_32a2(LIMIT + 5)
chi4 = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
chi8 = lambda n: 0 if n % 2 == 0 else (1 if n % 8 in (1, 7) else -1)
chim8 = lambda n: chi4(n)*chi8(n)
def mu(n):
    f = factor(n) if n > 1 else []
    return 0 if len(set(f)) != len(f) else (-1)**len(f)
PRIM = {
    '1': lambda n: 1, 'μ': mu, 'id': lambda n: n, 'idμ': lambda n: n*mu(n),
    'χ₋₄': chi4, 'χ₋₄μ': lambda n: chi4(n)*mu(n), 'χ₈': chi8, 'χ₈μ': lambda n: chi8(n)*mu(n),
    'χ₋₈': chim8, 'χ₋₈μ': lambda n: chim8(n)*mu(n),
    'a': lambda n: AN[n], 'aχ₈': lambda n: AN[n]*chi8(n), 'aχ₋₄': lambda n: AN[n]*chi4(n),
}
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
PP = [q for q in range(2, LIMIT) if len(set(factor(q))) == 1]          # prime powers
def conv_pp(fs):
    """values of the Dirichlet convolution of the primitives fs on prime powers (dict q -> value)."""
    out = {}
    for q in PP:
        p = factor(q)[0]; k = len(factor(q))
        # convolution on p^k: sum over compositions of k into len(fs) parts
        tot = 0
        for parts in itertools.product(range(k + 1), repeat=len(fs)):
            if sum(parts) != k: continue
            v = 1
            for f, e in zip(fs, parts): v *= PRIM[f](p**e) if e else 1
            tot += v
        out[q] = tot
    return out
LIB = {}
for r in (1, 2, 3):
    for fs in itertools.combinations_with_replacement(sorted(PRIM), r):
        LIB['⋆'.join(fs)] = conv_pp(fs)
def lib_value(name, n):
    v = 1
    for p in set(factor(n)) if n > 1 else []:
        q = p**factor(n).count(p); v *= LIB[name][q]
    return v

# ---------------- κ targets ----------------
KC = {}
def K(n):
    if n not in KC: KC[n] = [kap(4*a, n) for a in range(n)]
    return KC[n]
def euclid_len(p, q):
    L = 0
    while True:
        k = (2*p + q) // (2*q); r = p - k*q; L += 1
        if r == 0: return L
        p, q = (-q, 2*r) if r > 0 else (q, -2*r)
def inv(a, n):
    try: return pow(a, -1, n)
    except ValueError: return None
WEIGHTS = {}
def tw(w, name=None):
    f = lambda n: [sum(w(a, n)*K(n)[a][c] for a in range(n)) for c in (0, 1)]
    f.weight = w
    return f
TARGETS = {
    'Σ χ₋₄(a) κ': tw(lambda a, n: chi4(a)),
    'Σ χ₈(a) κ': tw(lambda a, n: chi8(a)),
    'Σ χ₋₈(a) κ': tw(lambda a, n: chim8(a)),
    'Σ (a/n) κ': tw(lambda a, n: jacobi(a, n)),
    'Σ (−1)^a κ': tw(lambda a, n: (-1)**a),
    'Σ a κ': tw(lambda a, n: a),
    'Σ (−1)^len κ': tw(lambda a, n: (-1)**euclid_len(4*a, n)),
    'Σ κ(4a²/n)': lambda n: [sum(kap(4*a*a, n)[c] for a in range(n)) for c in (0, 1)],
    'Σ κ(8a²/n)': lambda n: [sum(kap(8*a*a, n)[c] for a in range(n)) for c in (0, 1)],
    'Σ κ(12a²/n)': lambda n: [sum(kap(12*a*a, n)[c] for a in range(n)) for c in (0, 1)],
    'Σ κ(4a/n)κ(4a⁻¹/n)': lambda n: [sum((lambda x, y: (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]))(K(n)[a], K(n)[inv(a, n)])[c]
                                         for a in range(1, n) if inv(a, n) is not None) for c in (0, 1)],
    'Σ κ(4a/n)·conj κ(−4a/n)': lambda n: [sum((lambda x, y: (x[0]*y[0]+x[1]*y[1], x[1]*y[0]-x[0]*y[1]))(K(n)[a], K(n)[(-a) % n])[c]
                                              for a in range(n)) for c in (0, 1)],
}

# ---------------- simple linear basis (non-multiplicative targets) ----------------
def tun2(n):
    A, B = tunnell(n); return (A - 2*B)**2 // 4 if n % 2 else 0
SIMPLE = {'1': lambda n: 1, 'n': lambda n: n, 'n²': lambda n: n*n, 'χ₋₄(n)': chi4, 'χ₈(n)': chi8,
          'a_n': lambda n: AN[n], 'n a_n': lambda n: n*AN[n],
          '(A−2B)²/4': tun2, 'χ₋₄(n)(A−2B)²/4': lambda n: chi4(n)*tun2(n)}
for name in [k for k in LIB if k.count('⋆') <= 1]:
    SIMPLE['[' + name + ']'] = lambda n, name=name: lib_value(name, n)
    SIMPLE['n·[' + name + ']'] = lambda n, name=name: n*lib_value(name, n)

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

def oeis(seq):
    if not OEIS: return None
    if len(set(seq)) < 3: return 'skipped (trivial sequence)'
    try:
        url = 'https://oeis.org/search?' + urllib.parse.urlencode({'q': ','.join(map(str, seq[:12])), 'fmt': 'json'})
        req = urllib.request.Request(url, headers={'User-Agent': 'explore-script/1.0'})
        with urllib.request.urlopen(req, timeout=15) as r: data = json.load(r)
        res = data.get('results') if isinstance(data, dict) else data
        return [('A%06d' % x['number'], x['name']) for x in (res or [])[:3]]
    except Exception as e:
        return 'lookup failed: %s' % e

def squarefree(n): f = factor(n) if n > 1 else []; return len(set(f)) == len(f)
DOMAINS = {'odd n': lambda n: True, 'odd squarefree n': squarefree}

def main(dname, pred, report):
    odd_tr = [n for n in range(1, SPLIT, 2) if pred(n)]
    odd_te = [n for n in range(SPLIT + (SPLIT % 2 == 0), LIMIT, 2) if pred(n)]
    vcache = VCACHE
    for tname, T in TARGETS.items():
        for comp, cname in ((0, 'Re'), (1, 'Im')):
            def val(n):
                if (tname, n) not in vcache: vcache[(tname, n)] = T(n) if n > 1 else [1, 0]
                return vcache[(tname, n)][comp]
            label = '%s %s  [%s]' % (cname, tname, dname)
            ys = {n: val(n) for n in odd_tr}
            if all(v == 0 for v in ys.values()):
                fails = [n for n in odd_te if val(n) != 0]
                cand = ('identically 0', lambda n: 0)
            else:
                cand = None
                # multiplicative branch
                pairs = [(m, k) for m in range(3, SPLIT, 2) for k in range(m + 2, SPLIT, 2)
                         if math.gcd(m, k) == 1 and m*k < SPLIT]
                mult = all(val(m*k) == val(m)*val(k) for m, k in pairs) and val(1) == 1 if cname == 'Re' else False
                if mult:
                    ppt = [q for q in PP if q < SPLIT and q % 2 == 1]
                    for name in LIB:
                        if all(LIB[name][q] == val(q) for q in ppt):
                            cand = ('multiplicative = ' + name, lambda n, name=name: lib_value(name, n)); break
                    if cand is None: cand = ('multiplicative (no library match)', None)
                if cand is None:
                    trn = [n for n in odd_tr if n > 1]
                    FV = {b: [f(n) for n in trn] for b, f in SIMPLE.items()}
                    Y = [ys[n] for n in trn]
                    def fit(B):
                        # solve on a few rows, verify on all training rows (fast path)
                        cols = [FV[b] for b in B]
                        for start in list(range(0, max(1, len(trn) - 24), 11))[:8]:
                            rows = [[c[i] for c in cols] for i in range(start, start + 24)]
                            sol = solve(rows, Y[start:start + 24])
                            if sol is None: return None          # inconsistent on real data rows
                            if all(sum(x*c[i] for x, c in zip(sol, cols)) == Y[i] for i in range(len(trn))):
                                return sol
                            # window may have been rank-deficient: try another window
                        return None
                    for k in (1, 2):
                        for B in itertools.combinations(SIMPLE, k):
                            sol = fit(B)
                            if sol is not None and any(sol):
                                f = ' + '.join('%s·%s' % (c, b) for b, c in zip(B, sol) if c)
                                cand = ('linear: ' + f, lambda n, B=B, sol=sol: sum(c*SIMPLE[b](n) for b, c in zip(B, sol)))
                                break
                        if cand: break
                if cand is None or cand[1] is None:
                    entry = {'target': label, 'candidate': cand[0] if cand else 'none', 'verdict': 'no candidate'}
                    report.append(entry); print('%-12s %-48s %s' % ('none', label, entry['candidate'])); continue
                fails = [n for n in odd_te if n > 1 and cand[1](n) != val(n)]
            w = getattr(T, 'weight', None)
            degenerate = False
            if w is not None:
                degenerate = all(len({w(a, n) for a in range(n)}) <= 1 for n in odd_te[:20])
            entry = {'target': label, 'candidate': cand[0], 'train': len(odd_tr), 'test': len(odd_te),
                     'degenerate_weight': degenerate,
                     'held_out_failures': len(fails), 'first_fail': fails[:3],
                     'verdict': 'SURVIVES' if not fails else 'rejected'}
            if not fails:
                seq = [val(n) for n in range(1, 4*16, 2) if pred(n)][:16]
                entry['sequence'] = seq; entry['oeis'] = oeis(seq); entry['literature'] = 'TODO'
            report.append(entry)
            print('%-12s %-48s %s   [held-out fails %d]%s' % (entry['verdict'], label, cand[0], len(fails),
                  '  (DEGENERATE: weight constant on n)' if degenerate else ''))

VCACHE = {}
if __name__ == '__main__':
    report = []
    for dname, pred in DOMAINS.items(): main(dname, pred, report)
    json.dump(report, open('discover2_report.json', 'w'), indent=1, ensure_ascii=False)
