"""Discovery loop for κ: candidate exact formulas -> held-out test -> novelty check.

For each target sequence T(n) built from κ, and each "domain" (all n, primes, n in a residue class),
search for the SIMPLEST exact relation  T(n) = Σ c_i B_i(n)  (rational c_i, at most `maxk` basis terms)
that holds on every training n (n < split). Then
  held-out:  the relation must hold on EVERY n in [split, limit) -- otherwise it is discarded;
  novelty:   the target sequence (first terms on the domain) is looked up in the OEIS (--oeis), and the
             report has a 'literature' field to be filled in by hand (known / reformulation / new?).

usage: python3 discover.py [limit] [split] [--oeis]       (defaults 1200, 500)
Writes discover_report.json next to the cwd and prints surviving candidates.
"""
import sys, json, math, itertools, urllib.request, urllib.parse
from fractions import Fraction
from arith import kap, factor, isprime, jacobi

args = [a for a in sys.argv[1:] if not a.startswith('--')]
LIMIT = int(args[0]) if args else 1200
SPLIT = int(args[1]) if len(args) > 1 else 500
OEIS = '--oeis' in sys.argv

# ---------- basis functions ----------
def coeffs_32a2(N):
    """a_n of 32a2: q prod (1-q^{4k})^2 (1-q^{8k})^2."""
    c = [0]*(N+1); c[1] = 1
    for k in range(1, N//4 + 1):
        for e, rep in ((4*k, 2), (8*k, 2)):
            if e > N: continue
            for _ in range(rep):
                for i in range(N, e - 1, -1): c[i] -= c[i - e]
    return c
AN = coeffs_32a2(LIMIT + 5)

def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def sigma(n): return sum(divisors(n))
def phi(n): return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)
def psi(n):
    r = n
    for p in set(factor(n)): r = r * (p + 1) // p
    return r
def classno(D):
    h = 0
    for a in range(1, math.isqrt(-D // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b*b - D) % (4*a): continue
            c = (b*b - D) // (4*a)
            if c < a or (c == a and b < 0) or math.gcd(math.gcd(a, abs(b)), c) != 1: continue
            h += 1
    return h
def chi4(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)

def mobius(n):
    f = factor(n)
    return 0 if len(set(f)) != len(f) else (-1)**len(f)
def conv(f, g): return lambda n: sum(f(d)*g(n // d) for d in divisors(n))
A_ = lambda n: AN[n]
A_MU = conv(A_, mobius); A_MU2 = conv(A_MU, mobius)

BASIS = {
    'a*mu': A_MU, 'a*mu*mu': A_MU2,
    '1': lambda n: 1, 'n': lambda n: n, 'sigma': sigma, 'phi': phi, 'psi': psi,
    'd(n)': lambda n: len(divisors(n)), 'a_n': lambda n: AN[n],
    'sum_d|n a_d': lambda n: sum(AN[d] for d in divisors(n)),
    'chi4(n)': chi4, 'chi4(n) n': lambda n: chi4(n)*n,
    'h(-4n)': lambda n: classno(-4*n), 'n a_n': lambda n: n*AN[n],
}

# ---------- targets built from κ ----------
def kvals(n): return [kap(4*a, n) for a in range(n)]
def T_sum(n):  return sum(v[0] for v in kvals(n))                     # Re Σ_{a<n} κ(4a/n)
def T_sumcop(n): return sum(kap(4*a, n)[0] for a in range(n) if math.gcd(a, n) == 1)
def T_abs2(n): return sum(x*x + y*y for x, y in kvals(n))            # Σ |κ|²
def T_sq(n):   return sum(x*x - y*y for x, y in kvals(n))            # Re Σ κ²
def T_imsum(n): return sum(v[1] for v in kvals(n))                    # Im Σ κ  (expect 0)
def T_tw(n):   return sum(jacobi(a, n)*kap(4*a, n)[0] for a in range(n)) if n % 2 else 0  # Re Σ (a/n)κ
TARGETS = {'Re Σκ': T_sum, 'Re Σ_{(a,n)=1} κ': T_sumcop, 'Σ|κ|²': T_abs2, 'Re Σκ²': T_sq,
           'Im Σκ': T_imsum, 'Re Σ(a/n)κ': T_tw}

DOMAINS = {
    'odd n': lambda n: n % 2 == 1,
    'primes': lambda n: isprime(n) and n > 2,
    'primes 1 mod 4': lambda n: isprime(n) and n % 4 == 1,
    'primes 3 mod 4': lambda n: isprime(n) and n % 4 == 3,
    'odd squarefree': lambda n: n % 2 == 1 and len(set(factor(n))) == len(factor(n)),
}

# ---------- exact solving over Q ----------
def solve(rows, ys):
    """Exact least-norm-free solve: find c with rows·c = ys (all rows) over Q, or None."""
    m = len(rows[0]); A = [[Fraction(x) for x in r] + [Fraction(y)] for r, y in zip(rows, ys)]
    piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; inv = 1 / A[r][c]; A[r] = [x*inv for x in A[r]]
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
    q = ','.join(str(x) for x in seq[:12])
    try:
        url = 'https://oeis.org/search?' + urllib.parse.urlencode({'q': q, 'fmt': 'json'})
        req = urllib.request.Request(url, headers={'User-Agent': 'explore-script/1.0'})
        with urllib.request.urlopen(req, timeout=15) as r: data = json.load(r)
        res = data.get('results') if isinstance(data, dict) else data
        return [('A%06d' % x['number'], x['name']) for x in (res or [])[:3]]
    except Exception as e:
        return 'lookup failed: %s' % e

def main(maxk=3):
    cache = {}
    def val(t, n):
        if (t, n) not in cache: cache[(t, n)] = TARGETS[t](n)
        return cache[(t, n)]
    bcache = {}
    def bval(b, n):
        if (b, n) not in bcache: bcache[(b, n)] = BASIS[b](n)
        return bcache[(b, n)]
    report = []
    for dname, dom in DOMAINS.items():
        train = [n for n in range(3, SPLIT) if dom(n)]
        test = [n for n in range(SPLIT, LIMIT) if dom(n)]
        for t in TARGETS:
            ys = [val(t, n) for n in train]
            found = None
            for k in range(0, maxk + 1):
                for B in itertools.combinations(BASIS, k):
                    if k == 0:
                        if all(y == 0 for y in ys): found = ((), []); break
                        continue
                    sol = solve([[bval(b, n) for b in B] for n in train], ys)
                    if sol is not None: found = (B, sol); break
                if found: break
            if not found: continue
            B, sol = found
            pred = lambda n: sum(c*bval(b, n) for b, c in zip(B, sol))
            fails = [n for n in test if pred(n) != val(t, n)]
            formula = ' + '.join('%s·%s' % (c, b) for b, c in zip(B, sol) if c != 0) or '0'
            entry = {'target': t, 'domain': dname, 'formula': formula,
                     'train': len(train), 'test': len(test), 'held_out_failures': len(fails),
                     'first_fail': fails[:3], 'verdict': 'SURVIVES' if not fails else 'rejected'}
            if not fails:
                entry['sequence'] = [val(t, n) for n in (train + test)[:16]]
                entry['oeis'] = oeis(entry['sequence'])
                entry['literature'] = 'TODO: known / reformulation / new?'
            report.append(entry)
            print('%-9s %-18s %-16s %s   [train %d, test %d, fails %d]' % (
                entry['verdict'], t, dname, formula, len(train), len(test), len(fails)))
    # ---- candidate type 2: multiplicativity T(mn) = T(m) T(n) for coprime odd m, n > 1 ----
    for t in TARGETS:
        pairs = lambda lo, hi: [(m, k) for m in range(3, hi, 2) for k in range(m + 2, hi, 2)
                                if math.gcd(m, k) == 1 and lo <= m*k < hi]
        tr, te = pairs(0, SPLIT), pairs(SPLIT, LIMIT)
        if not tr or any(val(t, m*k) != val(t, m)*val(t, k) for m, k in tr): continue
        fails = [m*k for m, k in te if val(t, m*k) != val(t, m)*val(t, k)]
        entry = {'target': t, 'domain': 'odd n, coprime factorisations', 'formula': 'T(mn) = T(m)·T(n)',
                 'train': len(tr), 'test': len(te), 'held_out_failures': len(fails), 'first_fail': fails[:3],
                 'verdict': 'SURVIVES' if not fails else 'rejected'}
        if not fails:
            entry['sequence'] = [val(t, n) for n in range(1, 34, 2)]
            entry['oeis'] = oeis(entry['sequence']); entry['literature'] = 'TODO'
        report.append(entry)
        print('%-9s %-18s %-16s %s   [train %d, test %d, fails %d]' % (
            entry['verdict'], t, 'odd n', entry['formula'], len(tr), len(te), len(fails)))
    json.dump(report, open('discover_report.json', 'w'), indent=1, ensure_ascii=False)

if __name__ == '__main__':
    main()
