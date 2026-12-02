"""Square-root identity for E_n : y^2 = x^3 - n^2 x (docs/theta_correspondence_plan.md).

  python3 theta3h.py identity N    S_n = u_n c(n)^2 for all odd squarefree n < N        (L0)
  python3 theta3h.py eta N         c(n) = q^n-coefficient of eta(8z)eta(16z)theta(2z)    (L0)
  python3 theta3h.py fricke N      kappa(4a/n) = kappa(4a*/n), 32 a a* = -1 (mod n)       (L2)
  python3 theta3h.py shintani LO HI   the cycle-integral formulas for c(n)               (L3)

c(n) = (2B(n) - A(n))/2 = 1/2 sum_{x^2+2y^2+8z^2=n} (-1)^z ; u_n = 1, i for n = 1, 3 (mod 8).

L3 (n squarefree, n = 1, 3 mod 8). Forms Q = [a, b, c] with 32 | a, discriminant Delta = 16 n m
(m = 1 for n = 1 mod 8, m = 3 for n = 3 mod 8), one per Gamma_0(32)-class; t^2 - Delta u^2 = 4
fundamental; gamma_Q = [[(t - bu)/2, -cu], [au, (t + bu)/2]] in Gamma_0(32); the cycle integral is
r_Q = kappa(4 gamma_Q(oo)) (the Eichler integral F(tau) = kappa(4 tau) Phi, F(oo) = 0);
chi = chi_{-4n} the genus character.  Then
   n = 1 (8):  c(n)        = -(i/2) * sum_{chi(Q) = -1, 128 | a, c = 3 (4)} r_Q
   n = 3 (8):  c(n) c(3)   =          sum_{chi(Q) = -1, 128 | a, c = 1 (4)} (-4 / (b/4)) r_Q,  c(3) = 2.
(a/32 mod 4, b/4 mod 8 and c mod 4 are Gamma_0(32)-invariants on these discriminants.)
"""
import math, sys
from fractions import Fraction
from arith import *

N32 = 32

# ---------------------------------------------------------------- L0
def c_of(n):
    if n == 1: return 1
    A, B = tunnell(n); return (2*B - A)//2

def u_pred(n):
    c = c_of(n); r = n % 8
    return (c*c, 0) if r == 1 else (0, c*c) if r == 3 else (0, 0)

def check_identity(N):
    bad = 0; tot = 0
    for n in range(3, N, 2):
        f = factor(n)
        if len(set(f)) != len(f): continue
        tot += 1
        if S(n) != u_pred(n): bad += 1; print('FAIL', n, S(n), u_pred(n))
    print('identity: %d odd squarefree n < %d, %d failures' % (tot, N, bad))

def check_eta(M):
    P = [0]*(M+1); P[1] = 1
    for k in range(1, M//8 + 1):
        for st in (8*k, 16*k):
            if st > M: continue
            for i in range(M, st - 1, -1): P[i] -= P[i - st]
    G = [0]*(M+1)
    for i in range(M+1):
        if P[i]:
            m = 0
            while i + 2*m*m <= M:
                G[i + 2*m*m] += P[i] * (1 if m == 0 else 2); m += 1
    bad = sum(1 for n in range(1, M, 2) if G[n] != c_of(n))
    print('eta: odd n < %d, %d failures' % (M, bad))

# ---------------------------------------------------------------- L2
def check_fricke(N):
    bad = tot = 0
    for n in range(3, N, 2):
        for a in range(1, n):
            if math.gcd(a, n) != 1: continue
            s = (-pow(32*a, -1, n)) % n; tot += 1
            if kap(4*a, n) != kap(4*s, n): bad += 1
    print('fricke: %d pairs (odd n < %d), %d failures' % (tot, N, bad))

# ---------------------------------------------------------------- L3
def pell4(D):
    """fundamental t^2 - D u^2 = 4 for D = 0 mod 4 (continued fraction of sqrt(D/4))."""
    d = D // 4; a0 = math.isqrt(d); m, dd, a = 0, 1, a0
    p0, p1, q0, q1 = 1, a0, 0, 1
    while p1*p1 - d*q1*q1 != 1:
        m = dd*a - m; dd = (d - m*m)//dd; a = (a0 + m)//dd
        p0, p1 = p1, a*p1 + p0; q0, q1 = q1, a*q1 + q0
    return 2*p1, q1

def divisors(P):
    f = factor(P); ds = [1]
    for p in set(f):
        ds = [d * p**k for d in ds for k in range(f.count(p) + 1)]
    return ds

def sl2_reps(D):
    """one form per SL2(Z)-class of discriminant D > 0 (non-square), via Zagier-reduced cycles."""
    red = []
    for b in range(math.isqrt(D) + 1, D//2 + 3):
        if (b*b - D) % 4: continue
        P = (b*b - D)//4
        for a in divisors(P):
            if b > a + P//a: red.append((a, b, P//a))
    seen = set(); reps = []; sq = math.sqrt(D)
    for Q in red:
        if Q in seen: continue
        reps.append(Q); cur = Q
        while True:
            seen.add(cur); a, b, c = cur
            k = math.ceil((b + sq)/(2*c))
            while not (2*c*k - b > sq): k += 1
            while 2*c*(k - 1) - b > sq: k -= 1
            cur = (c, 2*k*c - b, a - b*k + c*k*k)
            if cur == Q: break
    return reps

def act(Q, M):
    a, b, c = Q; (p, q), (r, s) = M
    return (a*p*p + b*p*r + c*r*r, 2*a*p*q + b*(p*s + q*r) + 2*c*r*s, a*q*q + b*q*s + c*s*s)

def egcd(a, b):
    if b == 0: return (a, 1, 0)
    g, x, y = egcd(b, a % b); return (g, y, x - (a//b)*y)

UNITS = [u for u in range(N32) if u % 2]
def p1norm(x, y): return min(((u*x) % N32, (u*y) % N32) for u in UNITS)
P1 = sorted({p1norm(x, y) for x in range(N32) for y in range(N32) if math.gcd(math.gcd(x, y), N32) == 1})

def lift(x, y):
    for k in range(50):
        for l in range(50):
            X, Y = x + k*N32, y + l*N32
            if math.gcd(X, Y) == 1:
                g, s, t = egcd(X, Y); return [[X, -t], [Y, s]]

def gamma0_reps(D):
    out = []; t, u = pell4(D)
    for Q0 in sl2_reps(D):
        a, b, c = Q0
        g0 = [[(t - b*u)//2, -c*u], [a*u, (t + b*u)//2]]
        zs = [p for p in P1 if (a*p[0]**2 + b*p[0]*p[1] + c*p[1]**2) % N32 == 0]
        seen = set()
        for p in zs:
            if p in seen: continue
            cur = p
            while True:
                seen.add(cur)
                cur = p1norm(g0[0][0]*cur[0] + g0[0][1]*cur[1], g0[1][0]*cur[0] + g0[1][1]*cur[1])
                if cur == p: break
            out.append(act(Q0, lift(*p)))
    return out, (t, u)

def kron(D, m):
    s = 1
    if m < 0: m = -m; s = -1 if D < 0 else 1
    while m % 2 == 0:
        m //= 2
        if D % 2 == 0: return 0
        s *= 1 if D % 8 in (1, 7) else -1
    return s * jacobi(D % m, m) if m > 1 else s

def genus_chi(D1, Q):
    a, b, c = Q
    if math.gcd(math.gcd(math.gcd(a, b), c), abs(D1)) != 1: return 0
    for x in range(30):
        for y in range(-30, 30):
            if math.gcd(x, y) != 1: continue
            v = a*x*x + b*x*y + c*y*y
            if v and math.gcd(v, D1) == 1: return kron(D1, v)

def r_Q(Q, tu):
    a, b, c = Q; t, u = tu
    x = Fraction(4*(t - b*u), 2*a*u)
    return kap(x.numerator, x.denominator)

def shintani(n):
    """returns the right-hand side of L3 (should equal c(n) resp. 2 c(n))"""
    m = 1 if n % 8 == 1 else 3
    D1 = -4*n; cls, tu = gamma0_reps(16*n*m)
    s = [0, 0]
    for Q in cls:
        a, b, c = Q
        if a % 128 or genus_chi(D1, Q) != -1: continue
        r = r_Q(Q, tu)
        if n % 8 == 1 and c % 4 == 3: w = 1
        elif n % 8 == 3 and c % 4 == 1: w = 1 if (b//4) % 4 == 1 else -1
        else: continue
        s[0] += w*r[0]; s[1] += w*r[1]
    if n % 8 == 1:
        return Fraction(s[1], 2), Fraction(-s[0], 2)        # -(i/2) z
    return Fraction(s[0]), Fraction(s[1])                    # z = c(n) c(3)

def check_shintani(lo, hi):
    bad = tot = 0
    for n in range(lo | 1, hi, 2):
        f = factor(n)
        if len(set(f)) != len(f) or n % 8 not in (1, 3) or n in (1, 3): continue
        want = c_of(n) * (1 if n % 8 == 1 else 2)
        got = shintani(n); tot += 1
        if got != (want, 0): bad += 1; print('FAIL', n, want, got)
    print('shintani: %d n in [%d, %d), %d failures' % (tot, lo, hi, bad))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'identity': check_identity(int(sys.argv[2]))
    elif cmd == 'eta': check_eta(int(sys.argv[2]))
    elif cmd == 'fricke': check_fricke(int(sys.argv[2]))
    elif cmd == 'shintani': check_shintani(int(sys.argv[2]), int(sys.argv[3]))
