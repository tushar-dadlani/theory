"""Shared library for the cube-sum scoping study (docs/cubesum_scoping.md).

    E_N : x^3 + y^3 = N   ~   Y^2 = X^3 - 432 N^2,   X = 12N/(x+y),  Y = 36N(x-y)/(x+y).

Pure Python, integer arithmetic wherever possible; floats only for L-values, periods and heights.
Reuses ../cm/ec.py (point counts, minimal models, a_n recursion, FE check) and ../cm/cmfield.py
(Z[omega] helpers, residue symbols).

Contents
* ap(N, p), an_list(N, M): a_p from the sextic Hecke character psi_D, D = -432 N^2
  (a_p = -Tr(conj((4D/pi)_6) pi), pi primary, p = 1 mod 3; a_p = 0 at p = 2 mod 3 and at bad p),
  cross-checked against exact point counts in check_ap.
* conductor_root(N): conductor and root number by the numerical functional equation.
* Lderiv(an, N, r): L^(r)(E, 1) by the rapidly converging series with G_r (Cremona, Algorithms 2.13),
  valid when eps = (-1)^r.
* real_period(N): Omega of the global minimal model (AGM, checked by quadrature).
* canon_height(a, P, k): Neron-Tate height, normalisation hhat = lim h(x(nP))/n^2 (the BSD/LMFDB one),
  by exact x-only doubling.
* local_soluble(F, p): Q_p-solubility of a ternary cubic form by a Hensel tree search.
* selmer3(N): the two 3-isogeny Selmer groups (phi to Y^2 = X^3 + (4N)^2 and its dual), rank <= s_A + s_B - 1.
"""
import sys
import os
import cmath
from math import exp, log, pi, sqrt, gcd, tan
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cm"))
from ec import (primes_upto, factor, legendre, invariants, count_points, minimal_model,  # noqa: E402
                short_model, fe_check, an_len_for, vp)
from cmfield import prime_element, residue_symbol, primary_eis, mul  # noqa: E402

EULER = 0.57721566490153286061

# ---------------------------------------------------------------- the curve

def weier(N):
    return short_model(0, -432 * N * N)


def to_weier(N, x, y):
    """(x, y) on x^3 + y^3 = N  ->  (X, Y) on Y^2 = X^3 - 432 N^2 (as Fractions)."""
    x, y = Fraction(x), Fraction(y)
    s = x + y
    return (Fraction(12 * N) / s, 36 * N * (x - y) / s)


def on_curve(a, P):
    a1, a2, a3, a4, a6 = a
    X, Y = P
    return Y * Y + a1 * X * Y + a3 * Y == X ** 3 + a2 * X * X + a4 * X + a6


_PE = {}


def _prime_elt(p):
    if p not in _PE:
        _PE[p] = primary_eis(prime_element(-3, p))
    return _PE[p]


def ap(N, p, minmodel=None):
    """a_p of E_N.  Character formula at good p = 1 mod 3; 0 at good p = 2 mod 3; point count at bad p."""
    if p in (2, 3) or N % p == 0:
        if minmodel is None:
            minmodel = minimal_model(weier(N))[0]
        return p + 1 - count_points(minmodel, p)
    if p % 3 == 2:
        return 0
    D = -432 * N * N
    pi_ = _prime_elt(p)
    chi = residue_symbol(-3, (8 * D, 0), pi_, p, 6)      # (4D/pi)_6 ; (u, v) coordinates, element = u/2
    x = mul(-3, (chi[0], -chi[1]), pi_)
    return -x[0]                                          # -Tr(conj(chi) pi) = -u


def check_ap(N, pmax):
    """Compare ap() with exact point counts on the minimal model for all p <= pmax. Returns #checks."""
    mm = minimal_model(weier(N))[0]
    n = 0
    for p in primes_upto(pmax):
        A = p + 1 - count_points(mm, p)
        assert A == ap(N, p, mm), (N, p, A, ap(N, p, mm))
        n += 1
    return n


def an_list(N, M):
    """[a_0 .. a_M] (a_0 = 0) by the Hecke recursion; bad p: a_{p^k} = a_p^k."""
    mm = minimal_model(weier(N))[0]
    disc = invariants(mm)["disc"]
    an = [0] + [1] * M
    for p in primes_upto(M):
        A = ap(N, p, mm)
        good = 1 if disc % p else 0
        pk = [1, A]
        q = p
        while q * p <= M:
            pk.append(A * pk[-1] - good * p * pk[-2])
            q *= p
        for m in range(p, M + 1, p):
            k, t = 0, m
            while t % p == 0:
                t //= p
                k += 1
            an[m] *= pk[k]
    return an


def conductor_candidates(N):
    rad = 1
    for q in factor(N):
        if q != 3:
            rad *= q
    return [3 ** e * rad * rad for e in (2, 3, 4, 5)]


def conductor_root(N, an=None):
    """Smallest candidate 3^e rad(N)^2 (2 <= e <= 5) passing the numerical FE; returns (cond, eps, defect, an)."""
    cands = conductor_candidates(N)
    M = an_len_for(max(cands))
    if an is None or len(an) <= M:
        an = an_list(N, M)
    for C in cands:
        eps, defect = fe_check(an[: an_len_for(C) + 1], C)
        if defect < 1e-8:
            return C, eps, defect, an
    return None, None, None, an


# ---------------------------------------------------------------- L-series at s = 1

def _G_series(x, r):
    L = log(x)
    if r == 1:
        s = -EULER - L
        t = 1.0
        for n in range(1, 200):
            t *= -x / n
            s -= t / n
            if abs(t) < 1e-18:
                break
        return s
    if r == 2:
        s = L * L / 2 + EULER * L + EULER ** 2 / 2 + pi ** 2 / 12
        t = 1.0
        for n in range(1, 200):
            t *= -x / n
            s += t / (n * n)
            if abs(t) < 1e-18:
                break
        return s
    raise ValueError


def _G_quad(x, r, U=60.0, K=1200):
    """e^{-x}/x * int_0^U e^{-u} log(1+u/x)^(r-1) / (1+u/x) du  (Simpson)."""
    h = U / K
    s = 0.0
    for i in range(K + 1):
        u = i * h
        w = 1 if i in (0, K) else (4 if i % 2 else 2)
        z = 1 + u / x
        s += w * exp(-u) * (log(z) ** (r - 1)) / z
    return exp(-x) / x * s * h / 3


def G(x, r):
    if r == 0:
        return exp(-x)
    if x < 5:
        return _G_series(x, r)
    if x > 700:
        return 0.0
    return _G_quad(x, r)


def Lderiv(an, N, r, tol=1e-30):
    """L^(r)(E,1) = r! * 2 * sum a_n/n G_r(2 pi n/sqrt N); requires eps = (-1)^r.  Returns (value, terms used)."""
    beta = 2 * pi / sqrt(N)
    fact = [1, 1, 2, 6][r]
    s = 0.0
    used = 0
    for n in range(1, len(an)):
        x = beta * n
        if x > 45:
            break
        if an[n]:
            s += an[n] / n * G(x, r)
        used = n
    return fact * 2 * s, used


# ---------------------------------------------------------------- real period

def agm(a, b):
    for _ in range(100):
        a, b = (a + b) / 2, cmath.sqrt(a * b)
        if abs(a - b) < 1e-17 * abs(a):
            break
    return a


def real_period_short(B):
    """Omega = int over E(R) of |dx/2y| for y^2 = x^3 + B, B < 0 (one real component):
    Omega = int_{e1}^oo dx / sqrt(x^3 + B) = 2 int_0^oo dt / sqrt(t^4 + 3 e1 t^2 + 3 e1^2)."""
    assert B < 0
    e1 = (-B) ** (1.0 / 3)
    # t^4 + 3e1 t^2 + 3e1^2 = (t^2 + c)(t^2 + conj c)
    c = (3 * e1 + cmath.sqrt(9 * e1 * e1 - 12 * e1 * e1)) / 2
    a = cmath.sqrt(c)
    b = a.conjugate()
    val = 2 * (pi / (2 * agm(a, b))).real
    # quadrature check: t = tan(th)
    K = 4000
    h = (pi / 2) / K
    q = 0.0
    for i in range(K + 1):
        th = i * h
        if i == K:
            f = 1.0       # limit of sec^2/sqrt(tan^4...) = 1
        else:
            t = tan(th)
            f = (1 + t * t) / sqrt(t ** 4 + 3 * e1 * t * t + 3 * e1 * e1)
        w = 1 if i in (0, K) else (4 if i % 2 else 2)
        q += w * f
    q = 2 * q * h / 3
    assert abs(q - val) < 1e-8 * val, (q, val)
    return val


def real_period(N):
    """Omega of the global minimal model of E_N (Delta < 0: one real component)."""
    _, u = minimal_model(weier(N))
    return u * real_period_short(-432 * N * N)


# ---------------------------------------------------------------- heights

def _logabs(n):
    n = abs(n)
    b = n.bit_length()
    if b < 1000:
        return log(n)
    sh = b - 900
    return log(n >> sh) + sh * log(2)


def naive_h(x):
    x = Fraction(x)
    return max(_logabs(x.numerator) if x.numerator else 0.0, _logabs(x.denominator))


def double_x(I, x):
    """x(2P) from x(P) (Silverman III.2.3), exact."""
    b2, b4, b6, b8 = I["b2"], I["b4"], I["b6"], I["b8"]
    n, d = x.numerator, x.denominator
    num = n ** 4 - b4 * n * n * d * d - 2 * b6 * n * d ** 3 - b8 * d ** 4
    den = 4 * n ** 3 * d + b2 * n * n * d * d + 2 * b4 * n * d ** 3 + b6 * d ** 4
    return Fraction(num, den)


def canon_height(a, P, k=8):
    """hhat(P) ~ h(x(2^k P)) / 4^k with the list of intermediate values (error <= C / 4^k)."""
    I = invariants(a)
    x = Fraction(P[0])
    vals = []
    for j in range(k + 1):
        vals.append(naive_h(x) / 4 ** j)
        if j < k:
            x = double_x(I, x)
    return vals[-1], vals


def add_pts(a, P, Q):
    """P + Q on a short Weierstrass model y^2 = x^3 + a4 x + a6 (affine, P != -Q)."""
    _, _, _, a4, a6 = a
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        assert y1 == y2 and y1 != 0
        lam = (3 * x1 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


# ---------------------------------------------------------------- arithmetic mod q (short model)

def ec_add_mod(P, Q, a4, q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % q == 0:
            return None
        lam = (3 * x1 * x1 + a4) * pow(2 * y1, -1, q) % q
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, q) % q
    x3 = (lam * lam - x1 - x2) % q
    return (x3, (lam * (x1 - x3) - y1) % q)


def ec_mul_mod(k, P, a4, q):
    R = None
    while k:
        if k & 1:
            R = ec_add_mod(R, P, a4, q)
        P = ec_add_mod(P, P, a4, q)
        k >>= 1
    return R


# ---------------------------------------------------------------- local solubility of ternary cubics

def _eval(F, x):
    return sum(c * x[0] ** e[0] * x[1] ** e[1] * x[2] ** e[2] for e, c in F.items())


def _grad(F, x):
    g = [0, 0, 0]
    for e, c in F.items():
        for i in range(3):
            if e[i]:
                ee = list(e)
                ee[i] -= 1
                g[i] += c * e[i] * x[0] ** ee[0] * x[1] ** ee[1] * x[2] ** ee[2]
    return g


def local_soluble(F, p, maxdepth=12):
    """F: dict {(i,j,k): coeff} homogeneous cubic in 3 variables.  True / False (proved by the tree dying out)
    / None (undecided at maxdepth).  Hensel: a primitive x with F(x) = 0 mod p^k and k > 2 v, v = min v_p(grad F(x))."""
    undecided = False
    for chart in range(3):
        # chart 0: x0 = 1 ; chart 1: x0 = 0 mod p, x1 = 1 ; chart 2: x0, x1 = 0 mod p, x2 = 1
        free = {0: (1, 2), 1: (0, 2), 2: (0, 1)}[chart]
        fixed = chart
        states = [(0, 0)]
        mods = 1
        for depth in range(1, maxdepth + 1):
            newmod = mods * p
            nxt = []
            for (s, t) in states:
                for i in range(p):
                    for j in range(p):
                        a, b = s + i * mods, t + j * mods
                        x = [0, 0, 0]
                        x[fixed] = 1
                        x[free[0]], x[free[1]] = a, b
                        if chart >= 1 and a % p:       # chart 1: x0 = 0 mod p ; chart 2: x0 = x1 = 0 mod p
                            continue
                        if chart == 2 and b % p:
                            continue
                        val = _eval(F, x)
                        if val % newmod:
                            continue
                        g = _grad(F, x)
                        v = min(vp(p, gi) for gi in g)
                        if v < 10 ** 8 and val % (p ** (2 * v + 1)) == 0:
                            return True
                        nxt.append((a, b))
            states = nxt
            mods = newmod
            if not states:
                break
            if len(states) > 2000000:
                undecided = True
                break
        else:
            undecided = True
    return None if undecided else False


def cubefree(n):
    """(c, m) with n = c * m^3, c cube-free (sign kept in c)."""
    s = -1 if n < 0 else 1
    c, m = s, 1
    for q, e in factor(n).items():
        c *= q ** (e % 3)
        m *= q ** (e // 3)
    return c, m


def diag_form(a, b, c):
    """a X^3 + b Y^3 + c Z^3 with each coefficient made cube-free."""
    return {(3, 0, 0): cubefree(a)[0], (0, 3, 0): cubefree(b)[0], (0, 0, 3): cubefree(c)[0]}


def is_cube_mod(u, p):
    u %= p
    if p % 3 == 2 or p == 2:
        return True
    return pow(u, (p - 1) // 3, p) == 1


def diag_soluble(a, b, c, p):
    """Q_p-solubility of a X^3 + b Y^3 + c Z^3 = 0 (abc != 0) for p != 3, by the classical valuation argument:
    normalise valuations to {0,1,2} with min 0; (0,0,0) soluble (smooth genus one, Hasse + Hensel);
    (0,0,v>0) soluble iff -b/a is a cube mod p; (0,1,1) -> X = pX' gives (2,0,0); (0,2,2) -> X = pX' gives
    (1,0,0) after dividing by p^2; (0,1,2) insoluble (forces X = Y = Z = 0 mod p)."""
    assert p != 3
    co = [x // p ** (3 * (vp(p, x) // 3)) for x in (a, b, c)]       # absorb cubes into the variables
    for step in range(2):
        m = min(vp(p, x) for x in co)
        co = [x // p ** m for x in co]
        v = [vp(p, x) for x in co]
        z = [i for i in range(3) if v[i] == 0]
        if len(z) == 3:
            return True
        if len(z) == 2:
            i, j = z
            return is_cube_mod(-co[j] * pow(co[i], -1, p), p)
        i = z[0]
        others = sorted(v[k] for k in range(3) if k != i)
        if others == [1, 2]:
            return False
        co[i] *= p ** 3                  # (0,1,1) or (0,2,2): X = p X', then divide -> (2,0,0) or (1,0,0)
    raise RuntimeError


def binary_root_mod(Fb, p):
    """Does the binary cubic sum c_{ij} u^i v^j have a simple root on P^1(F_p)?  Fb: {(i,j): c}."""
    def ev(u, v):
        return sum(c * u ** i * v ** j for (i, j), c in Fb.items()) % p

    def dev(u, v):
        du = sum(c * i * u ** (i - 1) * v ** j for (i, j), c in Fb.items() if i) % p
        dv = sum(c * j * u ** i * v ** (j - 1) for (i, j), c in Fb.items() if j) % p
        return du or dv
    pts = [(t, 1) for t in range(p)] + [(1, 0)]
    return any(ev(u, v) == 0 and dev(u, v) for u, v in pts)


# ---------------------------------------------------------------- 3-isogeny descent

def selB(N):
    """E' : y^2 = x^3 + c^2, c = 4N, rational kernel (0, c).  y - c = d r^3 gives C_d : S^3 - d^2 R^3 - 2cd T^3 = 0.
    Returns the list of cube-free d (supported on 2, 3 and primes of N) with C_d everywhere locally soluble."""
    c = 4 * N
    S = sorted(set([2, 3]) | set(factor(N)))
    out = []
    undec = []
    from itertools import product
    for exps in product(range(3), repeat=len(S)):
        d = 1
        for q, e in zip(S, exps):
            d *= q ** e
        F = diag_form(1, -d * d, -2 * c * d)
        ok = True
        for p in S:
            r = local_soluble(F, p) if p == 3 else diag_soluble(1, -d * d, -2 * c * d, p)
            if r is None:
                undec.append((d, p))
                ok = False
                break
            if not r:
                ok = False
                break
        if ok:
            out.append(d)
    return out, undec


def _kmul(x, y):
    """(a + b s)(c + d s), s^2 = -3, integer coordinates."""
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def selA(N):
    """E : y^2 = x^3 + D, D = -432 N^2, delta = sqrt D = 12 N sqrt(-3).  y - delta = alpha rho^3 with
    alpha in K(S,3), N(alpha) a cube: alpha in <omega, pi_l pibar_l^2 (l | N split)>.  With
    alpha rho^3 = P(u,v) + Q(u,v) sqrt(-3):  Q(u,v) + 12 N w^3 = 0.  Returns the list of alpha (integer
    coordinates a + b sqrt(-3)) whose curve is everywhere locally soluble, and the undecided cases."""
    # generators in half-integral coordinates (u + v s)/2: omega = (-1 + s)/2 and, for split l | N,
    # pi pibar^2 (e = 1) or pi^2 pibar (e = 2, = (pi pibar^2)^2 / pibar^3), so every representative has small norm.
    S = sorted(set([2, 3]) | set(factor(N)))
    gens = [[(2, 0), (-1, 1), (-1, -1)]]                      # 1, omega, omega^2
    for l in factor(N):
        if l % 3 == 1:
            p_ = prime_element(-3, l)
            pb = (p_[0], -p_[1])
            gens.append([(2, 0), mul(-3, p_, mul(-3, pb, pb)), mul(-3, mul(-3, p_, p_), pb)])
    from itertools import product
    out, undec = [], []
    for exps in product(range(3), repeat=len(gens)):
        al = (2, 0)
        for g, e in zip(gens, exps):
            al = mul(-3, al, g[e])
        # alpha = (U + V s)/2 ~ 8 alpha = 4 (U + V s)  (8 a cube)
        a, b = 4 * al[0], 4 * al[1]
        # alpha (u + v s)^3, (u + v s)^3 = (u^3 - 9 u v^2) + (3 u^2 v - 3 v^3) s
        # Q = a (3u^2 v - 3v^3) + b (u^3 - 9 u v^2)
        F = {(3, 0, 0): b, (2, 1, 0): 3 * a, (1, 2, 0): -9 * b, (0, 3, 0): -3 * a, (0, 0, 3): 12 * N}
        F = {k: v for k, v in F.items() if v}
        g = 0
        for v in F.values():
            g = gcd(g, v)
        ok = True
        for p in S:
            if p > 3 and p % 3 == 2 and vp(p, N) == 1:
                # alpha is a p-unit and disc(Q_alpha) is prime to p: soluble iff Q_alpha has a simple root mod p
                # (else u = v = 0 mod p, and then p | w).
                Fb = {(i, j): cc for (i, j, k), cc in F.items() if k == 0}
                r = binary_root_mod(Fb, p)
            else:
                r = local_soluble(F, p)
            if r is None:
                undec.append((al, p))
                ok = False
                break
            if not r:
                ok = False
                break
        if ok:
            out.append(al)
    return out, undec


def dim3(n):
    k = 0
    while n > 1:
        assert n % 3 == 0
        n //= 3
        k += 1
    return k


def rank_bound(N):
    A, ua = selA(N)
    B, ub = selB(N)
    sA, sB = dim3(len(A)), dim3(len(B))
    return dict(selA=len(A), selB=len(B), sA=sA, sB=sB, bound=sA + sB - 1, undecided=ua + ub)


def isqrt_sq(n):
    """True iff n >= 0 is a perfect square."""
    from math import isqrt
    return n >= 0 and isqrt(n) ** 2 == n
