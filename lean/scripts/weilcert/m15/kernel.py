# Condition of a sign test of J^{d,n} at a test point x<0, two ways:
#  (a) from coefficient enclosures: |J(x)| / sum_j |C(d,j) gamma(n+j) x^j|
#  (b) from one kernel integral J(x) = int_0^inf u^{2n} Phi(u) L_d(x u^2) du (Phi in Titchmarsh normalisation Phi_T = 2 Phi_CNV),
#      L_d(y) = 32 sum_j C(d,j) j! (4y)^j/(2j)!, gamma(m) = 32 4^m m!/(2m)! int u^{2m} Phi:  |J(x)| / int |integrand|
import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 40
GLn = mpmath.calculus.quadrature.GaussLegendre(mp).calc_nodes(8, mp.prec)
PH = {}
def gl(f, X=mpf(5)/2, h=mpf(1)/80):
    s = mpf(0)
    for p in range(int(X / h)):
        for (x0, w0) in GLn:
            u = p * h + h * (x0 + 1) / 2; s += w0 * h / 2 * f(u)
    return s
G = [mpf(x) for x in json.load(open(sys.argv[1]))['gB']]
def Phi0(u):
    return sum((2 * (2 * mp.pi ** 2 * k ** 4 * mp.exp(9 * u) - 3 * mp.pi * k ** 2 * mp.exp(5 * u)) * mp.exp(-mp.pi * k * k * mp.exp(4 * u))) for k in range(1, 12))
def Phi(u):
    if u not in PH: PH[u] = Phi0(u)
    return PH[u]
LC = {}
def L(d, y):
    if d not in LC: LC[d] = [32 * mp.binomial(d, j) * mp.factorial(j) * mpf(4) ** j / mp.factorial(2 * j) for j in range(d + 1)]
    return mpmath.polyval(LC[d][::-1], y)
for (d, n) in [tuple(map(int, a.split(','))) for a in sys.argv[2:]]:  # n = 0 only (L_d is the n = 0 kernel)
    c = [mp.binomial(d, j) * G[n + j] for j in range(d + 1)]
    rts = sorted([-mpmath.re(r) for r in mpmath.polyroots(c[::-1], maxsteps=500, extraprec=300)])
    worst_a = worst_b = None
    for i in range(d - 1):
        x = -mp.sqrt(rts[i] * rts[i + 1])
        J = sum(c[j] * x ** j for j in range(d + 1))
        ra = abs(J) / sum(abs(c[j] * x ** j) for j in range(d + 1))
        f = lambda u: u ** (2 * n) * Phi(u) * L(d, x * u * u)
        Ji = gl(f)
        Ia = gl(lambda u: abs(f(u)))
        rb = abs(Ji) / Ia
        if worst_a is None or ra < worst_a: worst_a = ra
        if worst_b is None or rb < worst_b: worst_b = rb
        if i == 0: chk = mpmath.nstr(Ji / J - 1, 3)
    print(d, n, "coef route digits", mpmath.nstr(-mp.log10(worst_a), 4), " kernel route digits", mpmath.nstr(-mp.log10(worst_b), 4), "check", chk, flush=True)
