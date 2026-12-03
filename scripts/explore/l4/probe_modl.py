"""Integrality probe, core library: Eisenstein values at torsion points of the lemniscatic curve, computed
EXACTLY (no transcendental numerics) by reduction modulo split primes l, and characteristic polynomials over
K = Q(i) recovered by CRT + rational reconstruction.  Newton polygons at (1+i) then give the minimal 2-adic
valuation over all K-conjugates of any grouped sum of terms.

Model.  y'^2 = x^3 - x  (= y^2 = 4x^3 - 4x with y = 2y', period lattice  varpi*Z[i]).  With
E(u) := E_1^*(u, varpi Z[i]) = zeta(u) - (pi/A) ubar we have, for torsion u,v with u != +-v,
    E(u+v) = E(u) + E(v) + slope(u, v)          (slope of the chord/tangent on y'^2 = x^3 - x),
    E([i]u) = -i E(u),   [i](x, y') = (-x, i y'),
    E(-u) = -E(u),  E(u + L) = E(u).
Hence e(beta) := E_1^*(beta/g, Z[i]) / varpi  (g = (2+2i) p, beta = 1 mod (2+2i)) equals
    e(beta) = E(u2) + E(w) + slope(u2, w),   u2 = (i, 1-i) = varpi/(2+2i),  E(u2) = (1+i)/2,
w = [beta] P0 a p-torsion point; E on E[p] is fixed by E(kP0) = k E(P0) + C_k and E((p-1)P0) = -E(P0).
These identities are algebraic, so they hold verbatim in F_l for l = N(lambda), lambda = 1 mod 4p
(l splits completely in K(E[p]) = K(E[g])); the two embeddings i -> +-r give the two primes over l.

The K-conjugates of e(beta) are e(alpha beta), alpha in (O/p)^x (CM main theorem; here it is elementary,
since the formulas above are Galois-equivariant and u2 is K-rational).  So for a set G of labels the
K-conjugates of s_G = sum_{beta in G} e(beta) are the s_{alpha G}.

Normalisations (see docs/l4_scoping.md 2.2):
    Y1 = (16 sqrt p / g)  * s_H,  H = squares mod pi and mod pibar   ->  ord2 Y1 = 5/2 + ord2 s_H
    Y' = (8 sqrt pi / g') * s_H', g' = (2+2i) pi, H' = squares mod pi ->  ord2 Y' = 3/2 + ord2 s_H'
So (I1) <=> ord2 s_H >= 5/2 and (I2) <=> ord2 s_H' >= 1.  (ord2(1+i) = 1/2 throughout.)

Library; probe_run.py / probe_lattice.py are the probes.  Self-test (prints the exact characteristic
polynomials over Q(i) of s_H' and s_H, i.e. of the (I2) and (I1) partial traces, with Newton slopes):

usage: python3 probe_modl.py P        (P prime, P = 1 mod 8)
"""
import math, random
from fractions import Fraction as F

# ---------------------------------------------------------------- elliptic curve y^2 = x^3 - x over F_l
def ec_add(P, Q, l):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % l == 0: return None
        m = (3*x1*x1 - 1) * pow(2*y1, -1, l) % l
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, l) % l
    x3 = (m*m - x1 - x2) % l
    return (x3, (m*(x1 - x3) - y1) % l)

def slope(P, Q, l):
    """chord/tangent slope = zeta(u+v) - zeta(u) - zeta(v); requires P != -Q, both finite."""
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        assert (y1 - y2) % l == 0
        return (3*x1*x1 - 1) * pow(2*y1, -1, l) % l
    return (y2 - y1) * pow(x2 - x1, -1, l) % l

def ec_mul(n, P, l):
    if n < 0: n = -n; P = None if P is None else (P[0], -P[1] % l)
    R = None
    while n:
        if n & 1: R = ec_add(R, P, l)
        P = ec_add(P, P, l); n >>= 1
    return R

def ec_i(P, r, l): return None if P is None else ((-P[0]) % l, r*P[1] % l)

def ec_gauss(a, b, P, r, l):
    return ec_add(ec_mul(a, P, l), ec_mul(b, ec_i(P, r, l), l), l)

def isprime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x*x % n
            if x == n - 1: break
        else: return False
    return True

def primary(p):
    """pi = a + bi, p = a^2 + b^2, pi = 1 (mod 2+2i)."""
    for b in range(0, math.isqrt(p) + 1, 2):
        a = math.isqrt(p - b*b)
        if a*a == p - b*b and a % 2:
            for sa in (a, -a):
                for sb in (b, -b):
                    x, y = sa - 1, sb
                    if (2*x + 2*y) % 8 == 0 and (2*y - 2*x) % 8 == 0: return sa, sb

def split_primes(p, count, bits=62, seed=1):
    """lambda = 1 + 4p(s + t i) with l = N(lambda) prime: E[p] subset E(F_l)."""
    rnd = random.Random(seed * 1000003 + p); out = []; seen = set()
    lim = int(math.isqrt(2**bits) // (4*p * 1.5))
    while len(out) < count:
        s = rnd.randrange(1, lim); t = rnd.randrange(1, lim)
        A, B = 1 + 4*p*s, 4*p*t; l = A*A + B*B
        if l not in seen and isprime(l): seen.add(l); out.append((l, A, B, s, t))
    return out

def sqrt_mod(a, l):
    """Tonelli-Shanks."""
    a %= l
    if a == 0: return 0
    q, s = l - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (l - 1)//2, l) != l - 1: z += 1
    m, c, t, R = s, pow(z, q, l), pow(a, q, l), pow(a, (q + 1)//2, l)
    while t != 1:
        i, tt = 0, t
        while tt != 1: tt = tt*tt % l; i += 1
        b = pow(c, 1 << (m - i - 1), l)
        m, c, t, R = i, b*b % l, t*b*b % l, R*b % l
    return R

def random_point(l, rnd):
    while True:
        x = rnd.randrange(l); f = (x*x*x - x) % l
        if pow(f, (l - 1)//2, l) == 1: return (x, sqrt_mod(f, l))

# ---------------------------------------------------------------- torsion data mod l
class Torsion:
    """All e-values mod l for one split prime and one embedding sign (i -> sgn*r)."""
    def __init__(self, p, lrec, sgn, seed=0):
        l, A, B, s, t = lrec; self.l = l; self.p = p
        r = (-A * pow(B, -1, l)) % l               # i = -A/B mod lambda
        if sgn < 0: r = (-r) % l
        assert r*r % l == l - 1
        self.r = r
        a, b = primary(p); self.pi = (a, b)
        rnd = random.Random(seed + l)
        N = (A - 1)**2 + B*B                       # #E(F_l) = N(lambda - 1)
        R = random_point(l, rnd); assert ec_mul(N, R, l) is None, 'point count'
        # (lambda-1)/p = 4(s + t i) w.r.t. the embedding used for lambda (sgn=+1); for sgn=-1 conj
        cs, ct = 4*s, 4*t*sgn
        while True:
            R = random_point(l, rnd); P0 = ec_gauss(cs, ct, R, r, l)
            if P0 is None: continue
            assert ec_mul(p, P0, l) is None
            if ec_gauss(a, b, P0, r, l) is not None and ec_gauss(a, -b, P0, r, l) is not None: break
        self.P0 = P0
        # E on multiples of P0
        mult = [None, P0]; C = [0, 0]
        for k in range(1, p - 1):
            C.append((C[k] + slope(mult[k], P0, l)) % l); mult.append(ec_add(mult[k], P0, l))
        E0 = (-C[p - 1]) * pow(p, -1, l) % l
        Ek = [None] + [(k*E0 + C[k]) % l for k in range(1, p)]
        for k in range(1, p): assert (Ek[k] + Ek[p - k]) % l == 0, 'oddness check'
        self.mult, self.Ek = mult, Ek
        self.u2 = (r, (1 - r) % l); self.Eu2 = (1 + r) * pow(2, -1, l) % l
        assert (self.u2[1]**2 - self.u2[0]**3 + self.u2[0]) % l == 0

    def Ew(self, a, b):
        """(point, E) of w = [a + b i] P0 (a, b mod p, not both 0)."""
        l, r, p = self.l, self.r, self.p; a %= p; b %= p
        if b == 0: return self.mult[a], self.Ek[a]
        Pb = ec_i(self.mult[b], r, l); Eb = (-r * self.Ek[b]) % l
        if a == 0: return Pb, Eb
        Pa = self.mult[a]
        return ec_add(Pa, Pb, l), (self.Ek[a] + Eb + slope(Pa, Pb, l)) % l

    def e_full(self, a, b, twopart='u2'):
        """e-value of u2 + [a+bi]P0; twopart selects the 2-part (u2 default, or None for pure E(w),
        or an explicit point t with known E(t) given as (t, Et))."""
        l = self.l; W, Ew = self.Ew(a, b)
        if twopart is None: return Ew
        if twopart == 'u2': t, Et = self.u2, self.Eu2
        else: t, Et = twopart
        return (Et + Ew + slope(t, W, l)) % l

# ---------------------------------------------------------------- labels: (O/p)^x  <->  F_p^x x F_p^x
class Labels:
    """beta = a + b i mod p  <->  (beta mod pi, beta mod pibar) in F_p^2 (via i = rp mod pi, -rp mod pibar)."""
    def __init__(self, p):
        a, b = primary(p); self.p = p
        self.rp = (-a * pow(b, -1, p)) % p          # i mod pi
        self.inv2 = pow(2, -1, p); self.invr = pow(self.rp, -1, p)
    def coords(self, a, b): p = self.p; return ((a + b*self.rp) % p, (a - b*self.rp) % p)
    def gauss(self, x, y):
        p = self.p; return ((x + y)*self.inv2 % p, (x - y)*self.inv2*self.invr % p)

# ---------------------------------------------------------------- polynomials mod l via Kronecker substitution
def polyprod(roots, l):
    """coefficients (low -> high) of prod (T - r) mod l, product tree with big-int packing."""
    polys = [[(-x) % l, 1] for x in roots]
    if not polys: return [1]
    while len(polys) > 1:
        nxt = []
        for k in range(0, len(polys) - 1, 2):
            nxt.append(pmul(polys[k], polys[k + 1], l))
        if len(polys) % 2: nxt.append(polys[-1])
        polys = nxt
    return polys[0]

def pmul(f, g, l):
    n = min(len(f), len(g)); bits = 2*l.bit_length() + n.bit_length() + 1
    pack = lambda h: int.from_bytes(b''.join(c.to_bytes(bits//8 + 1, 'little') for c in h), 'little')
    w = bits//8 + 1
    prod = pack(f) * pack(g)
    raw = prod.to_bytes(w*(len(f) + len(g) - 1) + 8, 'little')
    return [int.from_bytes(raw[k*w:(k + 1)*w], 'little') % l for k in range(len(f) + len(g) - 1)]

# ---------------------------------------------------------------- CRT / rational reconstruction over Q(i)
def ratrec(u, M):
    """rational reconstruction of u mod M with |num|, den <= sqrt(M/2); None if it fails."""
    u %= M; bound = math.isqrt(M // 2)
    r0, r1, s0, s1 = M, u, 0, 1
    while r1 > bound:
        q = r0 // r1; r0, r1 = r1, r0 - q*r1; s0, s1 = s1, s0 - q*s1
    if s1 == 0 or abs(s1) > bound: return None
    return F(r1, s1)

def crt_pair(c1, c2, l, r):
    """c1 = A + B r, c2 = A - B r (mod l)  ->  (A, B) mod l."""
    inv2 = pow(2, -1, l)
    return ((c1 + c2)*inv2 % l, (c1 - c2)*inv2*pow(r, -1, l) % l)

class GaussCRT:
    def __init__(self): self.M = 1; self.vals = None
    def add(self, l, pairs):
        if self.vals is None: self.vals = [(0, 0)]*len(pairs)
        M = self.M; Minv = pow(M, -1, l); out = []
        for (A0, B0), (A, B) in zip(self.vals, pairs):
            out.append((A0 + M*((A - A0)*Minv % l), B0 + M*((B - B0)*Minv % l)))
        self.vals = out; self.M = M*l
    def recon(self):
        res = []
        for A, B in self.vals:
            x, y = ratrec(A, self.M), ratrec(B, self.M)
            if x is None or y is None: return None
            res.append((x, y))
        return res

def check_against(res, l, pairs):
    for (x, y), (A, B) in zip(res, pairs):
        if (x.numerator - A*x.denominator) % l or (y.numerator - B*y.denominator) % l: return False
    return True

# ---------------------------------------------------------------- 2-adic Newton polygon over Q(i)
def v2int(n):
    n = abs(n)
    if n == 0: return math.inf
    return (n & -n).bit_length() - 1

def val(c):
    """ord_2 (ord_2(1+i) = 1/2) of a Gaussian rational c = (x, y) of Fractions."""
    x, y = c; N = x*x + y*y
    if N == 0: return math.inf
    return F(v2int(N.numerator) - v2int(N.denominator), 2)

def newton_slopes(coeffs):
    """root valuations (multiset, as list of (slope, multiplicity)) of sum c_k T^k from the lower hull."""
    pts = [(k, val(c)) for k, c in enumerate(coeffs) if val(c) != math.inf]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1)*(pt[0] - x1) >= (pt[1] - y1)*(x2 - x1): hull.pop()
            else: break
        hull.append(pt)
    out = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        out.append((-(F(y2 - y1) / (x2 - x1)), x2 - x1))
    if pts[0][0] > 0: out.append((math.inf, pts[0][0]))
    return out

# ---------------------------------------------------------------- driver: charpolys of grouped sums
def charpolys(p, families, nprimes_max=4000, batch=8, verbose=False, workers=1):
    """families: dict name -> function(T, lab) returning list of mod-l values (one per K-conjugate).
    Returns dict name -> list of Gaussian-rational coefficients of prod (X - conj) over K."""
    from multiprocessing import Pool
    crts = {k: GaussCRT() for k in families}; done = {}
    seed = 1; used = 0
    while len(done) < len(families) and used < nprimes_max:
        recs = split_primes(p, batch, seed=seed); seed += 1; used += batch
        todo = [k for k in families if k not in done]
        args = [(p, rec, todo, families) for rec in recs]
        if workers > 1:
            with Pool(workers) as pool: outs = pool.map(_one_prime, args)
        else: outs = list(map(_one_prime, args))
        for (l, pairs_by_k) in outs:
            for k in todo:
                if k in done: continue
                c = crts[k]
                if c.M > 1:
                    rec = c.recon()
                    if rec is not None and check_against(rec, l, pairs_by_k[k]):
                        done[k] = rec; continue
                c.add(l, pairs_by_k[k])
        if verbose: print('  primes used %d, done %d/%d' % (used, len(done), len(families)), flush=True)
    return done

def _one_prime(arg):
    p, rec, todo, families = arg
    l = rec[0]; lab = Labels(p)
    Tp = Torsion(p, rec, +1); Tm = Torsion(p, rec, -1)
    out = {}
    for k in todo:
        f1 = polyprod(families[k](Tp, lab), l); f2 = polyprod(families[k](Tm, lab), l)
        out[k] = [crt_pair(c1, c2, l, Tp.r) for c1, c2 in zip(f1, f2)]
    return l, out

# ---------------------------------------------------------------- grouping families (picklable)
def _cached(T, lab, twopart='u2'):
    key = '_cache_' + str(twopart)
    if not hasattr(T, key):
        p = T.p; d = {}
        for x in range(p):
            for y in range(p):
                if x == 0 and y == 0: continue
                a, b = lab.gauss(x, y); d[(x, y)] = T.e_full(a, b, twopart)
        setattr(T, key, d)
    return getattr(T, key)

def subgroup(gens, p, level):
    """subgroup of (F_p^x)^2 (level 'p') or F_p^x x {0} (level 'pi') generated by gens (pairs)."""
    one = (1, 1) if level == 'p' else (1, 0)
    mul = (lambda u, v: (u[0]*v[0] % p, u[1]*v[1] % p)) if level == 'p' else (lambda u, v: (u[0]*v[0] % p, 0))
    S = {one}; frontier = [one]
    while frontier:
        nf = []
        for u in frontier:
            for g in gens:
                w = mul(u, g)
                if w not in S: S.add(w); nf.append(w)
        frontier = nf
    return sorted(S), mul

def cosets(gens, p, level):
    A, mul = subgroup(gens, p, level)
    elems = [(x, y) for x in range(1, p) for y in range(1, p)] if level == 'p' else [(x, 0) for x in range(1, p)]
    seen = set(); out = []
    for u in elems:
        if u in seen: continue
        c = [mul(u, a) for a in A]; seen.update(c); out.append(c)
    return out

class CosetFamily:
    """K-conjugates of s_{coset of A}: one value per coset (all cosets = full Galois orbit)."""
    def __init__(self, gens, p, level='p', twopart='u2'):
        self.cos = cosets(gens, p, level); self.twopart = twopart
    def __call__(self, T, lab):
        d = _cached(T, lab, self.twopart); l = T.l
        return [sum(d[u] for u in c) % l for c in self.cos]

class PairFamily:
    """K-conjugates of e(beta) + e(beta*delta): orbit {gamma, gamma*delta} over gamma (deduplicated)."""
    def __init__(self, delta, p):
        self.pairs = []; seen = set()
        for x in range(1, p):
            for y in range(1, p):
                q = (x*delta[0] % p, y*delta[1] % p); key = frozenset([(x, y), q])
                if key in seen: continue
                seen.add(key); self.pairs.append(((x, y), q))
    def __call__(self, T, lab):
        d = _cached(T, lab); l = T.l
        return [(d[u] + d[v]) % l for u, v in self.pairs]


if __name__ == '__main__':
    import sys
    if len(sys.argv) != 2: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    p = int(sys.argv[1])
    fam = {"s_H' (I2, need ord2 >= 1)": CosetFamily([(pow(g, 2, p), 0) for g in range(1, p)], p, 'pi'),
           's_H  (I1, need ord2 >= 5/2)': CosetFamily([(pow(g, 2, p), 1) for g in range(1, p)] +
                                                     [(1, pow(g, 2, p)) for g in range(1, p)], p)}
    for k, c in charpolys(p, fam).items():
        print(k, [(str(x), str(y)) for x, y in c], 'slopes', [(str(s), m) for s, m in newton_slopes(c)])
