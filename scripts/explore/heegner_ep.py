#!/usr/bin/env python3
"""Heegner points on the congruent-number curves E_p : y^2 = x^3 - p^2 x (pure Python, big-int fixed point).

Usage:  python3 heegner_ep.py <p> [D' (default -3)] [bits (default: adaptive from 1024)]

Method (twisted Heegner point on X_0(32), "option (b)"):
  * f = eta(4t)^2 eta(8t)^2 is the newform of level 32 (curve 32a1 = X_0(32) : y^2 = x^3 + 4x, Manin constant 1);
    a_n = sum_{x^2+y^2=n, x = 1 mod 4, y even} x (-1)^{y/2}  (checked against the eta product).
  * D = p*D' with D' a negative fundamental discriminant, D = 1 (mod 8) (so 2 splits: classical Heegner
    hypothesis for N = 32), and the twist E^{(D')} of rank 0 (D' = -3: 3 is not congruent).
  * Heegner forms [32a, b, c], b = beta (mod 64), b^2 - 128ac = D, one per class of Pic(O_D) (minimal a),
    tau = (-b + sqrt D)/(64a), z(tau) = sum a_n/n q^n.  The genus character chi of D = p * D' (chi = (m/p) for
    m represented, p not | m) gives the twisted trace z = sum chi(Q) z(tau_Q), a point of 32a1 over Q(sqrt p, sqrt D')
    in the chi-part; by Gross-Zagier (genus-character form) its height ~ L'(E_p,1) L(E_{D'},1) != 0, so it is a
    point of 32a1^{(p)}(Q) = {y^2 = x^3 + 4p^2 x}(Q) of infinite order.
  * x = p * wp(z) on y^2 = x^3 + 4 p^2 x is recognized by continued fractions (denominator a square, exact check),
    small divisions z -> (z + lattice)/k are tried, and the 2-isogeny (x,y) -> (y^2/x^2, y(4p^2-x^2)/x^2) followed by
    (X,Y) -> (X/4, Y/8) lands on E_p.  Every output point is verified exactly with Fractions.

Periods: the lattice of y^2 = x^3 + 4x (omega = dx/2y) is r e^{i pi/4} Z[i], r^4 = pi^4 E4(i)/12 (g2 = -16, g3 = 0).
"""
import sys, time
from fractions import Fraction as F
from math import isqrt, gcd

# ---------------------------------------------------------------- fixed point (scale 2^B)
B = 0
ONE = 0

def setprec(bits):
    global B, ONE
    B = bits; ONE = 1 << bits

def fmul(a, b): return (a * b) >> B
def fdiv(a, b): return (a << B) // b
def cmul(z, w):
    a, b = z; c, d = w
    return ((a * c - b * d) >> B, (a * d + b * c) >> B)
def cdiv(z, w):
    a, b = z; c, d = w
    n = (c * c + d * d) >> B
    return (((a * c + b * d) >> B) * ONE // n, ((b * c - a * d) >> B) * ONE // n)
def cadd(z, w): return (z[0] + w[0], z[1] + w[1])
def csub(z, w): return (z[0] - w[0], z[1] - w[1])
def fsqrt(a): return isqrt(a << B)

def atan_inv(n):
    s = 0; t = ONE // n; k = 0; n2 = n * n
    while t:
        s += t // (2 * k + 1) if k % 2 == 0 else -(t // (2 * k + 1))
        t //= n2; k += 1
    return s

def fpi(): return 16 * atan_inv(5) - 4 * atan_inv(239)

def cexp(z):
    """exp of a fixed-point complex number (|z| moderate)."""
    k = 0; x, y = z
    while abs(x) + abs(y) > (ONE >> 8): x >>= 1; y >>= 1; k += 1
    s = (ONE, 0); t = (ONE, 0); n = 1
    while abs(t[0]) + abs(t[1]) > 2:
        t = cmul(t, (x, y)); t = (t[0] // n, t[1] // n); s = cadd(s, t); n += 1
    for _ in range(k): s = cmul(s, s)
    return s

def tofrac(a): return F(a, ONE)

# ---------------------------------------------------------------- arithmetic
def a_coeffs(M):
    a = [0] * (M + 1)
    R = isqrt(M)
    x = -R + ((1 + R) % 4)          # smallest x = 1 (mod 4) with x >= -R
    while x <= R:
        y = 0
        while x * x + y * y <= M:
            v = x * (1 if (y // 2) % 2 == 0 else -1)
            a[x * x + y * y] += v if y == 0 else 2 * v
            y += 2
        x += 4
    return a

def eta_check(M=400):
    # q * prod (1-q^{4n})^2 (1-q^{8n})^2
    c = [0] * (M + 1); c[1] = 1
    for m in range(1, M + 1):
        for step in (4 * m, 4 * m, 8 * m, 8 * m):
            if step > M: continue
            for i in range(M, step - 1, -1): c[i] -= c[i - step]
    assert c == a_coeffs(M), "a_n mismatch with eta product"

def reduce_form(A, Bq, C):
    while True:
        if C < A: A, C = C, A; Bq = -Bq
        if abs(Bq) > A:
            k = (A - Bq) // (2 * A); C = A * k * k + Bq * k + C; Bq = Bq + 2 * A * k
            continue
        if Bq < 0 and (A == C or abs(Bq) == A): Bq = -Bq
        if A == C and Bq < 0: Bq = -Bq
        return (A, Bq, C)

def class_number(D):
    h = 0; A = 1
    while 3 * A * A <= -D:
        for Bq in range(-A + 1, A + 1):
            if (Bq * Bq - D) % (4 * A): continue
            C = (Bq * Bq - D) // (4 * A)
            if C < A or gcd(gcd(A, Bq), C) != 1: continue
            if A == C and Bq < 0: continue
            h += 1
        A += 1
    return h

def legendre(m, p):
    r = pow(m % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r

def heegner_forms(D, N=32):
    h = class_number(D)
    beta = next(b for b in range(1, 2 * N, 2) if (b * b - D) % (4 * N) == 0)
    reps = {}; a = 1
    while len(reps) < h:
        for j in range(-a, a + 1):
            b = beta + 2 * N * j
            if not (-N * a < b <= N * a): continue
            if (b * b - D) % (4 * N * a): continue
            c = (b * b - D) // (4 * N * a)
            if gcd(gcd(a, b), c) != 1: continue
            key = reduce_form(N * a, b, c)
            if key not in reps: reps[key] = (a, b, c)
        a += 1
    return h, beta, list(reps.values())

def is_square_frac(q):
    if q < 0: return False
    n, d = q.numerator, q.denominator
    return isqrt(n) ** 2 == n and isqrt(d) ** 2 == d

def fsqrt_frac(q): return F(isqrt(q.numerator), isqrt(q.denominator))

# ---------------------------------------------------------------- the computation
def run(p, Dp=-3, bits=1024, verbose=True):
    t0 = time.time()
    setprec(bits + 80)
    D = p * Dp
    assert D % 8 == 1 or D % 8 == -7 or (D % 8) == 1
    h, beta, forms = heegner_forms(D)
    amax = max(f[0] for f in forms)
    PI = fpi()
    sqD = fsqrt(-D * ONE)
    # term counts: |q| = exp(-2 pi sqrt|D| / (64 a))
    imt_min = (-D) ** 0.5 / (64 * amax)
    import math
    M = int((bits + 40) * math.log(2) / (2 * math.pi * imt_min)) + 8
    an = a_coeffs(M)
    if verbose: print(f"p={p} D={D} h={h} beta={beta} amax={amax} terms<={M} bits={bits}", flush=True)
    zsum = (0, 0)
    for (a, b, c) in forms:
        # chi(Q) for Q = [32a, b, c]
        for m in (32 * a, c, 32 * a + b + c, 32 * a - b + c):
            if m % p: chi = legendre(m, p); break
        # 2 pi i tau = 2 pi i (-b/(64a)) - 2 pi sqrt|D|/(64a)
        arg = (-((2 * PI * sqD) >> B) // (64 * a), -(2 * PI * b) // (64 * a))
        q = cexp(arg)
        imt = (-D) ** 0.5 / (64 * a)
        Ma = int((bits + 40) * math.log(2) / (2 * math.pi * imt)) + 8
        q4 = cmul(cmul(q, q), cmul(q, q))
        qn = q; acc = (0, 0); n = 1
        while n <= Ma:
            if an[n]:
                acc = (acc[0] + an[n] * qn[0] // n, acc[1] + an[n] * qn[1] // n)
            qn = cmul(qn, q4); n += 4
        zsum = (zsum[0] + chi * acc[0], zsum[1] + chi * acc[1])
    # lattice of 32a1: r e^{i pi/4} Z[i]
    e2 = cexp((-2 * PI, 0))[0]
    E4 = ONE; qn = e2; n = 1
    while qn:
        s3 = sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
        E4 += 240 * s3 * qn; qn = fmul(qn, e2); n += 1
    pi4 = fmul(fmul(PI, PI), fmul(PI, PI))
    r = fsqrt(fsqrt(pi4 * E4 // ONE // 12))
    h2 = fsqrt(ONE // 2)
    w1 = (fmul(r, h2), fmul(r, h2))         # r e^{i pi/4}
    w2 = (-w1[1], w1[0])                     # i * w1
    ctx = dict(PI=PI, e2=e2, w1=w1, w2=w2)
    if verbose: print(f"  z-sum done {time.time()-t0:.1f}s", flush=True)
    found = None
    for k in range(1, 13):
        for m1 in range(k):
            for m2 in range(k):
                z = cadd(zsum, cadd((m1 * w1[0], m1 * w1[1]), (m2 * w2[0], m2 * w2[1])))
                z = (z[0] // k, z[1] // k)
                X = wp(z, ctx)
                if X is None: continue
                if abs(X[1]) > (ONE >> (bits // 2)): continue
                pt = recognize(p, X[0], bits)
                if pt: found = (k, pt); break
            if found: break
        if found: break
    if verbose: print(f"  done {time.time()-t0:.1f}s", flush=True)
    return found, dict(D=D, h=h, beta=beta, amax=amax, M=M, secs=time.time() - t0)

def wp(z, ctx):
    PI, e2, w1, w2 = ctx['PI'], ctx['e2'], ctx['w1'], ctx['w2']
    u = cdiv(z, w1)          # u = s + t i  (tau = i)
    s, t = u
    s -= ((s + ONE // 2) // ONE) * ONE; t -= ((t + ONE // 2) // ONE) * ONE
    if abs(s) + abs(t) < (ONE >> (B // 4)): return None   # torsion-trivial
    w = cexp((-2 * PI * t >> B, 2 * PI * s >> B))
    winv = cdiv((ONE, 0), w)
    def term(v):
        d = csub((ONE, 0), v); return cdiv(v, cmul(d, d))
    S = cadd((ONE // 12, 0), term(w))
    qn = e2
    while qn:
        S = cadd(S, term((fmul(qn, w[0]), fmul(qn, w[1]))))
        S = cadd(S, term((fmul(qn, winv[0]), fmul(qn, winv[1]))))
        d = ONE - qn
        S = csub(S, (2 * fdiv(qn, fmul(d, d)), 0))
        qn = fmul(qn, e2)
    tp = (0, 2 * PI)  # 2 pi i
    f = cdiv(tp, w1); f = cmul(f, f)
    return cmul(f, S)

def recognize(p, x1, bits):
    """x' = p*x1 on y^2 = x^3 + 4p^2 x; continued fractions, exact check; returns point on E_p."""
    v = F(p * x1, ONE)
    lim = 1 << ((bits - 40) // 2)
    h0, h1, k0, k1 = 0, 1, 1, 0
    xv = v
    while True:
        a = xv.numerator // xv.denominator
        h0, h1 = h1, a * h1 + h0; k0, k1 = k1, a * k1 + k0
        if k1 > lim: return None
        xp = F(h1, k1)
        if xp != 0 and isqrt(k1) ** 2 == k1:
            rhs = xp ** 3 + 4 * p * p * xp
            if is_square_frac(rhs):
                yp = fsqrt_frac(rhs)
                X = yp * yp / (xp * xp); Y = yp * (4 * p * p - xp * xp) / (xp * xp)
                x, y = X / 4, Y / 8
                if y != 0 and y * y == x ** 3 - p * p * x: return (x, y)
        fr = xv - a
        if fr == 0: return None
        xv = 1 / fr

def digits(q): return len(str(abs(q.numerator))), len(str(q.denominator))

if __name__ == "__main__":
    eta_check()
    p = int(sys.argv[1]); Dp = int(sys.argv[2]) if len(sys.argv) > 2 else -3
    bits = int(sys.argv[3]) if len(sys.argv) > 3 else 1024
    while True:
        found, info = run(p, Dp, bits)
        if found or bits > 40000: break
        bits *= 2
    if not found: print("no point found"); sys.exit(1)
    k, (x, y) = found
    assert y != 0 and y * y == x ** 3 - p * p * x
    print(f"p={p} D={info['D']} h={info['h']} division k={k} bits={bits} secs={info['secs']:.1f} digits(x)={digits(x)}")
    print("x =", x); print("y =", y)
