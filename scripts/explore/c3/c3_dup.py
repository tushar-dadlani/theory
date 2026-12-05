r"""C3 -> V2/C5 interface: the doubling relations Phi_k for the analytic X at p-torsion (docs/c3_scoping.md sec. 3).

 (1) algebra (exact, Gaussian rationals): ID3 at z and at z' = (1-i)z, with X(z') = -X((1+i)z) (ID2 + evenness),
     gives DUP  X(2z)*4X(X^2-1) = (X^2+1)^2.  Checked as a rational-function identity at random rational X.
 (2) homogeneous doubling recursion (no division):  N_0 = x, D_0 = 1,
       N_{j+1} = (N_j^2 + D_j^2)^2,   D_{j+1} = 4 N_j D_j (N_j^2 - D_j^2).
     Multiplying DUP by D_j^4 shows:  X(u) D_j = N_j  ==>  X(2u) D_{j+1} = N_{j+1}  (ring identity, checked symbolically).
 (3) analytic: for w in (1/p)Z[i] \ 0, x = X(w): X(2^j w) D_j(x) = N_j(x) for j <= k, and since 2^k w = +-w mod L
     (k = least k >= 1 with 2^k = +-1 mod p) and X is even and L-periodic:  Phi_k(x) := N_k(x) - x D_k(x) = 0.
     Same for x = X((1+i)w) (x_M) and, with the reversed recursion, for 1/X(2w) (x2inv).  60-digit check.

usage: python3 c3_dup.py [P ...]        (default 5 13 17 29)
"""
import sys, os, random
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpc import C, D, X, digits, I, PREC

# ---- (1)+(2): exact algebra over Q(i) as pairs of Fractions
class G:
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return G(o) - s
    def __mul__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = o if isinstance(o, G) else G(o); n = o.a * o.a + o.b * o.b
        return G((s.a * o.a + s.b * o.b) / n, (s.b * o.a - s.a * o.b) / n)
    def __eq__(s, o): o = o if isinstance(o, G) else G(o); return s.a == o.a and s.b == o.b
    def __neg__(s): return G(-s.a, -s.b)
i = G(0, 1)
random.seed(1); ok1 = ok2 = True
for _ in range(50):
    x = G(F(random.randint(-50, 50), random.randint(1, 30)), F(random.randint(-50, 50), random.randint(1, 30)))
    if x * x * (x * x - 1) * (x * x + 1) == 0: continue
    Y = (x * x - 1) / (2 * i * x)                 # ID3:  X((1+i)z) = (X^2-1)/(2iX)
    Xp = -Y                                       # X((1-i)z) = X(-i(1+i)z) = -X((1+i)z)
    Z = (Xp * Xp - 1) / (2 * i * Xp)              # ID3 at z' = (1-i)z: X(2z) = X((1+i)z')
    ok1 &= (Z * 4 * x * (x * x - 1) == (x * x + 1) * (x * x + 1))
    # (2) the homogeneous step: if x = N/Dd then X(2u) = N'/D'
    N, Dd = G(random.randint(-9, 9), random.randint(-9, 9)), G(random.randint(1, 9), random.randint(-9, 9))
    xx = N / Dd
    if xx * (xx * xx - 1) == 0: continue
    N1 = (N * N + Dd * Dd) * (N * N + Dd * Dd); D1 = 4 * N * Dd * (N * N - Dd * Dd)
    X2 = (xx * xx + 1) * (xx * xx + 1) / (4 * xx * (xx * xx - 1))
    ok2 &= (X2 * D1 == N1)
print('(1) DUP from ID3 twice + ID2 (exact, 50 random x in Q(i)):', 'OK' if ok1 else 'FAIL')
print('(2) homogeneous doubling step X(u)D_j = N_j => X(2u)D_{j+1} = N_{j+1} (exact):', 'OK' if ok2 else 'FAIL')

# ---- (3) analytic
def kp(p):
    k, t = 1, 2 % p
    while t not in (1, p - 1): k += 1; t = 2 * t % p
    return k
def orbit_ok(x, k, w):
    """w = (a, b, p) integer data or None; the orbit points 2^j w are reduced mod L exactly before evaluating X"""
    N, Dd = x, C(1); worst = 99.0
    for j in range(1, k + 1):
        N, Dd = (N * N + Dd * Dd) ** 2, 4 * N * Dd * (N * N - Dd * Dd)
        s = abs(N) + abs(Dd); N, Dd = N / s, Dd / s          # projective rescaling
        if w is not None:
            a, b, p = w; a, b = (2 ** j * a) % p, (2 ** j * b) % p
            xu = X(C(D(a) / p, D(b) / p)); worst = min(worst, digits(abs(xu * Dd - N), max(abs(xu * Dd), abs(N))))
    phi = digits(abs(N - x * Dd), max(abs(N), abs(x * Dd)))
    return worst, phi
def rev_ok(y, k):
    """reversed recursion for y = 1/x: with x = N/D, y = D/N: (D, N) -> (4ND(N^2-D^2), (N^2+D^2)^2) in y-variables"""
    Dn, Nn = y, C(1)      # y = Dn/Nn, x = Nn/Dn
    for _ in range(k):
        Nn, Dn = (Nn * Nn + Dn * Dn) ** 2, 4 * Nn * Dn * (Nn * Nn - Dn * Dn)
        s = abs(Nn) + abs(Dn); Nn, Dn = Nn / s, Dn / s
    return digits(abs(Dn - y * Nn), max(abs(Dn), abs(y * Nn)))
PS = [int(a) for a in sys.argv[1:]] or [5, 13, 17, 29]
print('(3) p  k(p) | min digits: X(2^j w) D_j = N_j | Phi_k(X(w)) = 0 | Phi_k(x_M) = 0 | reversed Phi_k(1/x_2) = 0')
for p in PS:
    k = kp(p); random.seed(p); a1 = a2 = a3 = a4 = 99.0
    for _ in range(6):
        a, b = random.randrange(p), random.randrange(p)
        if (a, b) == (0, 0): continue
        w = C(D(a) / p, D(b) / p)
        o, ph = orbit_ok(X(w), k, (a, b, p)); a1 = min(a1, o); a2 = min(a2, ph)
        _, phm = orbit_ok(X(C(1, 1) * w), k, None); a3 = min(a3, phm)
        a4 = min(a4, rev_ok(1 / X(2 * w), k))
    print('     %3d %3d  | %6.1f | %6.1f | %6.1f | %6.1f' % (p, k, a1, a2, a3, a4))
print('(working precision %d digits; the orbit loses ~log10 of the condition number per doubling)' % PREC)
