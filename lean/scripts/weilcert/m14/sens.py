# sensitivity of lambda_n to the precision of the theta moments (what a Lean certificate must enclose)
# moments m_k^a, m_k^b rounded to D significant digits (relative error 10^-D each) -> error in lambda_n
import sys, json, mpmath, random
from mpmath import mp, mpf
N = int(sys.argv[1]); mp.dps = 70
GL = mpmath.calculus.quadrature.GaussLegendre(mp); nodes = GL.calc_nodes(6, mp.prec)
X, hw = mpf(9), mpf(1) / 8
ma = [mpf(0)] * (N + 1); mb = [mpf(0)] * (N + 1)
for p in range(int(X / hw)):
    lo = p * hw
    for (x0, w0) in nodes:
        x = lo + hw * (x0 + 1) / 2; w = w0 * hw / 2
        ex = mp.exp(x); ps = mpf(0); m = 1
        while True:
            t = mp.exp(-mp.pi * m * m * ex); ps += t; m += 1
            if t < mpf(10) ** (-90): break
        fb = w * ps; fa = fb * mp.exp(x / 2); xp = mpf(1)
        for k in range(N + 1):
            ma[k] += fa * xp; mb[k] += fb * xp; xp *= x
def lam_of(ma, mb, N):
    L0 = [(ma[k] + (-1) ** k * mb[k]) / (mp.factorial(k) * mpf(2) ** k) for k in range(N + 1)]
    a = [mpf(1) / 2] + [L0[k - 1] / 2 + (L0[k - 2] / 2 if k >= 2 else 0) for k in range(1, N + 1)]
    l = [mpf(0)] * (N + 1)
    for k in range(1, N + 1):
        l[k] = (k * a[k] - sum(j * l[j] * a[k - j] for j in range(1, k))) / (k * a[0])
    lam = []
    for n in range(1, N + 1):
        c = mpf(1); s = mpf(0)
        for j in range(1, n + 1):
            c = c * (n - j + 1) / j; s += j * c * l[j]
        lam.append(s)
    return lam, a
ref, a = lam_of(ma, mb, N)
out = {"N": N, "a": [mpmath.nstr(x, 20) for x in a], "ma": [mpmath.nstr(x, 20) for x in ma], "mb": [mpmath.nstr(x, 20) for x in mb]}
random.seed(1)
for D in (8, 12, 16, 24):
    pa = [x * (1 + mpf(random.uniform(-1, 1)) * mpf(10) ** (-D)) for x in ma]
    pb = [x * (1 + mpf(random.uniform(-1, 1)) * mpf(10) ** (-D)) for x in mb]
    lam, _ = lam_of(pa, pb, N)
    out["D%d" % D] = [mpmath.nstr(abs(lam[n] - ref[n]), 3) for n in range(N)]
json.dump(out, open("sens%d.json" % N, "w")); print("done")
