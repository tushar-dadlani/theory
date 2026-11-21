# gamma(n), GORZ normalisation: 8 xi(1/2+z) = sum_n gamma(n) z^{2n}/n!   (gamma_OSullivan = gamma/8)
# route A: Phi-kernel moments  b_m = int_0^inf u^{2m} Phi(u) du; Xi(t) = 4 int_0^inf Phi(u) cos(2ut) du, gamma(m) = 32 4^m m! b_m/(2m)!
#          Phi(u) = 2 sum_n (2 pi^2 n^4 e^{9u} - 3 pi n^2 e^{5u}) exp(-pi n^2 e^{4u})
# route B: the tower's theta form  Xi(w) = 2w(w-1/2)(I(w)+I(1/2-w)) + 1/2, w = s/2, I(v) = int_0^inf e^{vx} psi(e^x) dx
#          at s = 1/2+z: w = 1/4+z/2;  xi(1/2+z) = 1/2 + (z^2/2 - 1/8) * 2 sum_j m_{2j}(1/4) (z/2)^{2j}/(2j)!
# route C (small m only): mpmath numerical derivatives of xi at 1/2
# usage: gamma.py NMAX dps out.json
import sys, json, time, mpmath
from mpmath import mp, mpf
NMAX, dps, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
mp.dps = dps
GL = mpmath.calculus.quadrature.GaussLegendre(mp)
deg = int(sys.argv[4]) if len(sys.argv) > 4 else 10
nodes = GL.calc_nodes(deg, mp.prec)
eps = mpf(10) ** (-dps - 30)
def quad_moments(f, X, hw, K, scale=1):
    """moments int_0^X x^k f(x) dx, k = 0..K (power x^k), piecewise Gauss-Legendre"""
    m = [mpf(0)] * (K + 1)
    npc = int(X / hw)
    for p in range(npc):
        lo = p * hw
        for (x0, w0) in nodes:
            x = lo + hw * (x0 + 1) / 2; w = w0 * hw / 2
            fx = w * f(x); xp = mpf(1)
            for k in range(K + 1):
                m[k] += fx * xp; xp *= x
    return m
def Phi(u):
    s = mpf(0); n = 1
    e4 = mp.exp(4 * u)
    while True:
        t = (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u) - 3 * mp.pi * n ** 2 * mp.exp(5 * u)) * mp.exp(-mp.pi * n * n * e4)
        s += t; n += 1
        if abs(t) < eps * abs(s): break
    return 2 * s
def psi_ex(x):
    s = mpf(0); n = 1; ex = mp.exp(x)
    while True:
        t = mp.exp(-mp.pi * n * n * ex); s += t; n += 1
        if t < eps * s: break
    return s
t0 = time.time()
K = 2 * NMAX + 2
# route A: u in [0, 2.5] (e^{4u} = 2.2e4 at 2.5; Phi ~ exp(-pi e^{4u}))
bm = quad_moments(Phi, mpf(5) / 2, mpf(1) / 64, K)
gA = [32 * mpf(4) ** m * mp.factorial(m) * bm[2 * m] / mp.factorial(2 * m) for m in range(NMAX + 1)]
tA = time.time() - t0
# route B: x in [0, 10]
mq = quad_moments(lambda x: mp.exp(x / 4) * psi_ex(x), mpf(10), mpf(1) / 16, K)
M = [2 * mq[2 * j] / (mpf(4) ** j * mp.factorial(2 * j)) for j in range(NMAX + 1)]   # coefficient of z^{2j} in I(1/4+z/2)+I(1/4-z/2)
# c_{2n} = [z^{2n}] xi(1/2+z) = 1/2 [n=0] + M_{n-1}/2 - M_n/8
c = [(mpf(1) / 2 if n == 0 else M[n - 1] / 2) - M[n] / 8 for n in range(NMAX + 1)]
gB = [8 * mp.factorial(n) * c[n] for n in range(NMAX + 1)]
canc = [mpmath.nstr((M[n - 1] / 2 if n else mpf(1)/2) / abs(c[n]), 5) for n in range(NMAX + 1)]
tB = time.time() - t0 - tA
# route C
mp2 = mp.clone() if hasattr(mp, 'clone') else None
xi = lambda s: s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
gC = []
for m in range(0, 6):
    d = mp.diff(xi, mpf(1) / 2, 2 * m)
    gC.append(8 * mp.factorial(m) * d / mp.factorial(2 * m))
res = dict(NMAX=NMAX, dps=dps, gA=[str(x) for x in gA], gB=[str(x) for x in gB], gC=[str(x) for x in gC],
           relAB=[mpmath.nstr(abs(gA[n] / gB[n] - 1), 3) for n in range(NMAX + 1)],
           relAC=[mpmath.nstr(abs(gA[n] / gC[n] - 1), 3) for n in range(len(gC))],
           cancB=canc, tA=tA, tB=tB)
json.dump(res, open(out, 'w'), indent=0)
print("tA", tA, "tB", tB)
print("relAB max", max(abs(gA[n] / gB[n] - 1) for n in range(NMAX + 1)))
print("relAC", res['relAC'])
for n in [0, 1, 2, 5, 10, 20, 50, 100, NMAX]:
    if n <= NMAX: print(n, mpmath.nstr(gA[n], 20), "cancB", canc[n])
