# Li / Keiper-Li coefficients lambda_n, two routes:
#  A: Stieltjes constants (Laurent of zeta at 1) + Gamma/pi closed forms  -> Bombieri-Lagarias split
#  B: theta moments  m_k^a = int_0^inf x^k e^{x/2} psi(e^x) dx, m_k^b = int_0^inf x^k psi(e^x) dx
#     xi(1+u) = 1/2 + u(1+u)/2 * (I(1/2+u/2) + I(-u/2))   (the tower's definition of Xi, w = s/2)
# usage: li.py N dps route(A|B) out.json
import sys, json, time, mpmath
from mpmath import mp, mpf
N, dps, route, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
mp.dps = dps

def log_series(a, N):
    """coefficients l_1..l_N of log(sum a_k u^k), a_0 != 0: k a_k = sum_{j=1}^k j l_j a_{k-j}"""
    l = [mpf(0)] * (N + 1)
    for k in range(1, N + 1):
        s = k * a[k] - sum(j * l[j] * a[k - j] for j in range(1, k))
        l[k] = s / (k * a[0])
    return l

def binom_row(n):
    r = [mpf(1)]
    for j in range(1, n + 1): r.append(r[-1] * (n - j + 1) / j)
    return r

def lam_from_l(l, N):
    lam = []
    for n in range(1, N + 1):
        C = binom_row(n)
        lam.append(sum(j * C[j] * l[j] for j in range(1, n + 1)))
    return lam

t0 = time.time()
res = {"N": N, "dps": dps, "route": route}
if route == "A":
    g = [mp.stieltjes(k) for k in range(N)]
    # F(u) = (s-1) zeta(s) = 1 + sum_k (-1)^k g_k u^{k+1}/k!
    F = [mpf(1)] + [(-1) ** k * g[k] / mp.factorial(k) for k in range(N)]
    lz = log_series(F, N)                       # coefficients of log((s-1)zeta(s))
    eta = [-(j * lz[j]) for j in range(1, N + 1)]   # -zeta'/zeta = 1/(s-1) - sum eta_k (s-1)^k
    lam, Sinf, Sf, arch = [], [], [], []
    zt = [mpf(0), mpf(0)] + [(1 - mpf(2) ** (-j)) * mp.zeta(j) for j in range(2, N + 1)]
    cst = (mp.euler + mp.log(mp.pi) + 2 * mp.log(2)) / 2
    for n in range(1, N + 1):
        C = binom_row(n)
        si = sum((-1) ** j * C[j] * zt[j] for j in range(2, n + 1))
        sf = sum(C[j] * eta[j - 1] for j in range(1, n + 1))
        a = si + 1 - n * cst
        Sinf.append(si); Sf.append(sf); arch.append(a); lam.append(a - sf)
    res.update(lam=[str(x) for x in lam], Sinf=[mpmath.nstr(x, 30) for x in Sinf],
               Sf=[mpmath.nstr(x, 30) for x in Sf], arch=[mpmath.nstr(x, 30) for x in arch],
               eta=[mpmath.nstr(x, 25) for x in eta[:60]],
               maxterm=[mpmath.nstr(max(abs(binom_row(n)[j] * eta[j - 1]) for j in range(1, n + 1)), 5)
                        for n in range(1, N + 1, max(1, N // 50))])
else:
    # Gauss-Legendre on [0, X], pieces of width hw
    X, hw, deg = mpf(sys.argv[5]) if len(sys.argv) > 5 else mpf(8), mpf(1) / 8, int(sys.argv[6]) if len(sys.argv) > 6 else 6
    GL = mpmath.calculus.quadrature.GaussLegendre(mp)
    nodes = GL.calc_nodes(deg, mp.prec)
    ma = [mpf(0)] * (N + 1); mb = [mpf(0)] * (N + 1)
    npc = int(X / hw)
    for p in range(npc):
        lo = p * hw
        for (x0, w0) in nodes:
            x = lo + hw * (x0 + 1) / 2; w = w0 * hw / 2
            ex = mp.exp(x); ps = mpf(0); m = 1
            while True:
                t = mp.exp(-mp.pi * m * m * ex); ps += t; m += 1
                if t < mpf(10) ** (-dps - 20): break
            fb = w * ps; fa = fb * mp.exp(x / 2); xp = mpf(1)
            for k in range(N + 1):
                ma[k] += fa * xp; mb[k] += fb * xp; xp *= x
    # Lambda0(u) = I(1/2+u/2) + I(-u/2), coefficient of u^k
    L0 = [(ma[k] + (-1) ** k * mb[k]) / (mp.factorial(k) * mpf(2) ** k) for k in range(N + 1)]
    # xi(1+u) = 1/2 + (u + u^2)/2 * L0(u)
    a = [mpf(1) / 2] + [mpf(0)] * N
    for k in range(1, N + 1):
        a[k] += L0[k - 1] / 2 + (L0[k - 2] / 2 if k >= 2 else 0)
    l = log_series(a, N)
    lam = lam_from_l(l, N)
    res.update(lam=[str(x) for x in lam], xi_coef=[mpmath.nstr(x, 25) for x in a[:40]],
               m_a=[mpmath.nstr(x, 25) for x in ma[:30]], m_b=[mpmath.nstr(x, 25) for x in mb[:30]])
res["sec"] = time.time() - t0
json.dump(res, open(out, "w"))
print("done", route, N, dps, res["sec"])
