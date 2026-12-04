r"""Exact (mod split primes l) check of the per-term identity

    kappa(4a/n) = (1-i)/n * sum_{beta in Z[i]/n} zeta_n^{a N(beta)} * e(t + [beta] P_n)        (*)

for odd n and every a mod n, where
  * kappa is the 32a2 cusp recursion of lean/TDLean/Millennium/BSD41Kappa.lean (kapO),
  * E is the Kronecker-Eisenstein E_1^* on the torsion of y^2 = x^3 - x (lattice varpi Z[i]), given
    purely algebraically as the unique odd function on E_tors \ {O} with E(u+v) = E(u)+E(v)+slope(u,v),
  * e(u) = E(u), t = [n^{-1} mod (2+2i)] u2 = +-u2, u2 = (i, 1-i), E(u2) = (1+i)/2,
  * P_n is an O-generator of E[n], zeta_n = Weil pairing e_n(P_n, [i]P_n)^{+-1}.
No transcendental numerics: everything lives in F_l, l = N(lambda), lambda = 1 mod 4n, both embeddings
i -> +-r.  The script finds every zeta (primitive n-th root mod l) for which (*) holds for all a, and
reports whether it is unique and equal to the Weil pairing (sign printed).

(*) summed against (a/p) gives Hecke's formula S_p = (1-i) tau_p/p * sum_beta (N beta/p) e(...).

usage: python3 cusp_modl.py N1 [N2 ...]      (odd N; e.g. python3 cusp_modl.py 3 5 7 9 15 17 41)
       python3 cusp_modl.py --range LO HI [--mod8 R]   (all odd n in [LO,HI), optionally n = R mod 8)
For n <= 60 every primitive zeta is tried (brute force, reports how many satisfy (*)); for n > 60 only
the canonical zeta = e_n(P_n, [i]P_n)^8 (our Miller convention) is tested.
Observed: the valid zeta is always e_n(P_n,[i]P_n)^8, unique except when all kappa(4a/n) are real.
"""
import sys, math, random

def rnd(p, q): return (2*p + q)//(2*q)
def kap(p, q):
    """kappa(p/q) as a Gaussian integer (x, y); iterative version of kapO."""
    pre = (1, 0)                       # accumulated: value = pre * (?)  (affine maps)
    # kappa(x) = i^k (1 - kappa(x')) : maintain value = A + B*kappa(current)
    A, B = (0, 0), (1, 0)
    def mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])
    def ip(k): return [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
    while True:
        k = rnd(p, q); r = p - k*q; c = ip(k)
        if r == 0:
            v = mul(B, c); return (A[0] + v[0], A[1] + v[1])
        # kappa = c - c*kappa'
        Bc = mul(B, c); A = (A[0] + Bc[0], A[1] + Bc[1]); B = (-Bc[0], -Bc[1])
        p, q = (-q, 2*r) if r > 0 else (q, -2*r)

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

# ---- curve y^2 = x^3 - x over F_l
def add(P, Q, l):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if (y1 + y2) % l == 0: return None
        m = (3*x1*x1 - 1)*pow(2*y1, -1, l) % l
    else: m = (y2 - y1)*pow(x2 - x1, -1, l) % l
    x3 = (m*m - x1 - x2) % l
    return (x3, (m*(x1 - x3) - y1) % l)
def slope(P, Q, l):
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2: return (3*x1*x1 - 1)*pow(2*y1, -1, l) % l
    return (y2 - y1)*pow(x2 - x1, -1, l) % l
def mul(n, P, l):
    if n < 0: n = -n; P = None if P is None else (P[0], -P[1] % l)
    R = None
    while n:
        if n & 1: R = add(R, P, l)
        P = add(P, P, l); n >>= 1
    return R
def imap(P, r, l): return None if P is None else ((-P[0]) % l, r*P[1] % l)
def neg(P, l): return None if P is None else (P[0], (-P[1]) % l)

def sqrt_mod(a, l):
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

def weil(P, Q, n, l):
    """Weil pairing e_n(P, Q) via Miller's algorithm (P, Q in E[n], distinct cyclic groups)."""
    rng = random.Random(7)
    def line(A, B, X):          # function with divisor (A)+(B)+(-(A+B)) - 3(O), divided by vertical at A+B
        if A is None or B is None: return 1
        if A[0] == B[0] and (A[1] + B[1]) % l == 0: return (X[0] - A[0]) % l
        m = slope(A, B, l); C = add(A, B, l)
        num = (X[1] - A[1] - m*(X[0] - A[0])) % l
        den = (X[0] - C[0]) % l
        return num*pow(den, -1, l) % l
    def miller(P, X):           # f_P evaluated at divisor X = (X1) - (X2) handled by caller
        T = None; f = 1
        bits = bin(n)[2:]
        for b in bits:
            if T is not None: f = f*f*line(T, T, X) % l; T = add(T, T, l)
            if b == '1':
                f = f*line(T, P, X) % l if T is not None else f; T = add(T, P, l) if T is not None else P
        return f
    while True:
        Sx = None
        while Sx is None:
            x = rng.randrange(l); fx = (x**3 - x) % l
            if pow(fx, (l - 1)//2, l) == 1: Sx = (x, sqrt_mod(fx, l))
        try:
            QS = add(Q, Sx, l); PmS = add(P, neg(Sx, l), l)
            fP = miller(P, QS)*pow(miller(P, Sx), -1, l) % l
            fQ = miller(Q, PmS)*pow(miller(Q, neg(Sx, l)), -1, l) % l
            return fP*pow(fQ, -1, l) % l
        except (ValueError, ZeroDivisionError, TypeError):
            continue

def split_prime(n, seed):
    rng = random.Random(seed)
    lim = max(2, int(2**30 // (4*n)))
    while True:
        s, t = rng.randrange(1, lim), rng.randrange(1, lim)
        A, B = 1 + 4*n*s, 4*n*t; l = A*A + B*B
        if isprime(l): return l, A, B, s, t

def check(n, seed=1):
    """returns (ok, number of valid zeta, weil sign or None, l)"""
    l, A, B, s, t = split_prime(n, seed*7919 + n)
    out = []
    for sgn in (1, -1):
        r = (-A*pow(B, -1, l)) % l
        if sgn < 0: r = (-r) % l
        rng = random.Random(seed + l + sgn)
        Ncnt = (A - 1)**2 + B*B
        cs, ct = 4*s, 4*t*sgn                      # (lambda-1)/n in the embedding
        while True:
            x = rng.randrange(l); fx = (x**3 - x) % l
            if pow(fx, (l - 1)//2, l) != 1: continue
            R = (x, sqrt_mod(fx, l))
            P0 = add(mul(cs, R, l), mul(ct, imap(R, r, l), l), l)
            if P0 is None: continue
            # O-generator of E[n]: [beta]P0 != O for beta != 0 mod q for each prime q | n
            okgen = True
            for q in set(f for f in range(3, n + 1, 2) if n % f == 0 and isprime(f)):
                # check [n/q]P0 generates E[q] as O-module: [n/q]P0 not killed by any prime above q
                Q1 = mul(n//q, P0, l)
                if Q1 is None: okgen = False; break
                for a in range(q):
                    for b in range(q):
                        if (a, b) != (0, 0) and (a*a + b*b) % q == 0:
                            if add(mul(a, Q1, l), mul(b, imap(Q1, r, l), l), l) is None: okgen = False
            if okgen: break
        assert mul(n, P0, l) is None
        mults = [None, P0]; C = [0, 0]
        for k in range(1, n - 1):
            C.append((C[k] + slope(mults[k], P0, l)) % l); mults.append(add(mults[k], P0, l))
        E0 = (-C[n - 1])*pow(n, -1, l) % l
        Ek = [None] + [(k*E0 + C[k]) % l for k in range(1, n)]
        def Ew(a, b):
            a %= n; b %= n
            if b == 0: return mults[a], Ek[a]
            Pb = imap(mults[b], r, l); Eb = (-r*Ek[b]) % l
            if a == 0: return Pb, Eb
            Pa = mults[a]; return add(Pa, Pb, l), (Ek[a] + Eb + slope(Pa, Pb, l)) % l
        u2 = (r, (1 - r) % l); Eu2 = (1 + r)*pow(2, -1, l) % l
        if n % 4 == 3: u2 = neg(u2, l); Eu2 = (-Eu2) % l
        # group e-values by N(beta) mod n
        byN = [0]*n
        for a in range(n):
            for b in range(n):
                if a == 0 and b == 0: ev = Eu2
                else:
                    W, EW = Ew(a, b)
                    ev = (Eu2 + EW + slope(u2, W, l)) % l
                byN[(a*a + b*b) % n] = (byN[(a*a + b*b) % n] + ev) % l
        c = (1 - r)*pow(n, -1, l) % l
        kv = [kap(4*a, n) for a in range(n)]
        kl = [(x + y*r) % l for x, y in kv]
        pf = [q for q in range(3, n + 1, 2) if n % q == 0 and isprime(q)]
        g = 2
        while True:                                 # element of exact order n
            z1 = pow(g, (l - 1)//n, l)
            if all(pow(z1, n//q, l) != 1 for q in pf): break
            g += 1
        wp = weil(P0, imap(P0, r, l), n, l) if n > 1 else 1
        good = []
        cands = [pow(z1, j, l) for j in range(1, n) if math.gcd(j, n) == 1] if n <= BRUTE else [pow(wp, 8, l)]
        for z in cands:
            ok = True
            for a in range(n):
                za = pow(z, a, l); acc = 0; zz = 1
                for m in range(n): acc = (acc + zz*byN[m]) % l; zz = zz*za % l
                if c*acc % l != kl[a]: ok = False; break
            if ok: good.append(z)
        # exponent k with zeta = e_n(P0,[i]P0)^k, for each valid zeta (expect k = -1/8 mod n)
        ks = []
        for z in good:
            kk = [k for k in range(n) if math.gcd(k, n) == 1 and pow(wp, k, l) == z]
            ks.append(kk[0] * 8 % n if kk else None)     # report 8k mod n (expect n-1)
        out.append((len(good), ks))
    return out, l

BRUTE = 60

def factor(m):
    fs = set(); d = 2
    while d*d <= m:
        while m % d == 0: fs.add(d); m //= d
        d += 1
    if m > 1: fs.add(m)
    return fs

if __name__ == '__main__':
    args = sys.argv[1:]
    if not args: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    if args[0] == '--range':
        lo, hi = int(args[1]), int(args[2]); r8 = int(args[4]) if len(args) > 4 else None
        ns = [n for n in range(lo, hi) if n % 2 and n > 1 and (r8 is None or n % 8 == r8)]
    else: ns = [int(a) for a in args]
    bad = 0
    for n in ns:
        res, l = check(n)
        ok = all(k >= 1 for k, _ in res)
        bad += not ok
        print(n, 'l=%d' % l, '(#valid zeta, [8k mod n for zeta = Weil^k]) per embedding:', res, 'OK' if ok else 'FAIL', flush=True)
    print('checked %d, failures %d' % (len(ns), bad))
