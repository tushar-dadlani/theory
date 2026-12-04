r"""Do *linear* lattice-sum identities pin down E1* on torsion?  (docs/c13_scoping.md sec. 4.4, question 2(c))

Unknowns: f(beta) for beta in (Z[i]/M) \ {0}  (f(beta) stands for H(beta/M) = E1*(beta/M; Z[i])).
Relations, all Q(i)-linear and all provable by reindexing lattice sums (no analysis):
  odd     f(-beta) = -f(beta)
  CM      f(i beta) = -i f(beta)
  dist    sum_{v in d^{-1}L/L} f(u + v) = d f(d u)   for every Gaussian d | M (d up to units, N(d) > 1) and every
          u in M^{-1}L with u + v != 0 for all v and d u != 0   (sum_{v} H(z+v) = d H(dz), c3_identities item 11)
Exact Gaussian elimination over Q(i) (fractions).  Reports #unknowns, rank, dim of the solution space, and
checks that the true values H(beta/M) satisfy every relation (float).  If dim > 1 the linear identities do
not determine E1* up to the one transcendental scale varpi, so some nonlinear (elliptic) input is needed.

usage: python3 c3_linear.py M1 [M2 ...]      (e.g. python3 c3_linear.py 3 5 6 9 12 15)
"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c13lib import E1

class G:  # Gaussian rational
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): return G(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return G(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return G(s.a*o.a - s.b*o.b, s.a*o.b + s.b*o.a)
    def inv(s):
        n = s.a*s.a + s.b*s.b; return G(s.a/n, -s.b/n)
    def z(s): return s.a == 0 and s.b == 0

def gdiv(x, y):
    """Gaussian integer exact division test: returns quotient if y | x else None"""
    (a, b), (c, d) = x, y; n = c*c + d*d
    re, im = a*c + b*d, b*c - a*d
    if re % n or im % n: return None
    return (re//n, im//n)

def divisors(M):
    """Gaussian divisors d of M up to units, N(d) > 1 (first-quadrant normalised)"""
    out = []
    for a in range(0, M + 1):
        for b in range(0, M + 1):
            if (a, b) == (0, 0) or a*a + b*b == 1 or a <= 0 and b > 0: continue
            if a <= 0: continue
            if gdiv((M, 0), (a, b)) is not None: out.append((a, b))
    return out

def run(M):
    keys = [(x, y) for x in range(M) for y in range(M) if (x, y) != (0, 0)]
    idx = {k: i for i, k in enumerate(keys)}; n = len(keys)
    def nm(x, y): return (x % M, y % M)
    rows = []
    for (x, y) in keys:
        r = {}; r[idx[(x, y)]] = G(1); j = idx[nm(-x, -y)]; r[j] = r.get(j, G(0)) + G(1); rows.append(r)
        r = {}; j = idx[nm(-y, x)]; r[j] = G(1); k = idx[(x, y)]; r[k] = r.get(k, G(0)) + G(0, 1); rows.append(r)
    for d in divisors(M):
        Nd = d[0]**2 + d[1]**2
        e_ = gdiv((M, 0), d)                       # M = d e
        # v in d^{-1}L/L  <->  M v = e k, k in Z[i]/d ; reps: k = (a, b), a, b < Nd, distinct mod d
        reps = []
        for a in range(Nd):
            for b in range(Nd):
                if all(gdiv((a - c, b - c2), d) is None for (c, c2) in reps): reps.append((a, b))
        assert len(reps) == Nd
        vs = [nm(e_[0]*a - e_[1]*b, e_[0]*b + e_[1]*a) for (a, b) in reps]
        for (x, y) in keys:
            pts = [nm(x + vx, y + vy) for (vx, vy) in vs]
            du = nm(d[0]*x - d[1]*y, d[0]*y + d[1]*x)
            if (0, 0) in pts or du == (0, 0): continue
            r = {}
            for p in pts: r[idx[p]] = r.get(idx[p], G(0)) + G(1)
            j = idx[du]; r[j] = r.get(j, G(0)) - G(d[0], d[1])
            rows.append(r)
    # float sanity: true values satisfy all rows
    vals = [E1(complex(x, y)/M) for (x, y) in keys]
    worst = max(abs(sum(complex(float(c.a), float(c.b))*vals[j] for j, c in r.items())) for r in rows)
    # exact rank
    piv = {}
    rank = 0
    for r in rows:
        r = {j: c for j, c in r.items() if not c.z()}
        while r:
            j = min(r)
            if j in piv:
                p = piv[j]; f = r[j]
                for jj, cc in p.items():
                    nv = r.get(jj, G(0)) - f*cc
                    if nv.z(): r.pop(jj, None)
                    else: r[jj] = nv
            else:
                f = r[j].inv(); piv[j] = {jj: cc*f for jj, cc in r.items()}; rank += 1; break
    print('M = %3d : unknowns %4d, relations %5d, rank %4d, solution dim %3d   (true values satisfy all: %.1e)'
          % (M, n, len(rows), rank, n - rank, worst))

if __name__ == '__main__':
    args = [int(a) for a in sys.argv[1:]] or [3, 5, 6, 9, 12, 15]
    for M in args: run(M)
