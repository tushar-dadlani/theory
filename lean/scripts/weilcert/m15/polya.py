# Polya/Jensen limit: J^{d,0}(x/d) -> Theta(x) = 8 xi(1/2 + sqrt x);  roots of J^{d,0}(x/d) -> -gamma_k^2 (gamma_k = ordinates)
# usage: polya.py gamma.json
import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 60
G = [mpf(x) for x in json.load(open(sys.argv[1]))['gB']]
xi = lambda s: s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
def Jd(d, x):  # J^{d,0}(x/d), truncated at j <= 130 (terms beyond are < 1e-100 for |x| <= 1000)
    s = mpf(0); c = mpf(1)
    for j in range(0, min(d, len(G) - 1) + 1):
        s += c * G[j] * x ** j / mp.factorial(j)
        c *= mpf(d - j) / d
    return s
ords = [mp.im(mp.zetazero(k)) for k in (1, 2, 3)]
print("ordinates^2:", [mpmath.nstr(t ** 2, 8) for t in ords])
for z in [mpf(1) / 4 + 14j, 3j, 10j, mpf(1) / 2 + 20j]:
    ref = 8 * xi(mpf(1) / 2 + z)
    print("z =", mpmath.nstr(z, 5), "|8xi| =", mpmath.nstr(abs(ref), 6),
          [(d, mpmath.nstr(abs(Jd(d, z * z) - ref) / abs(ref), 3)) for d in (10, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6)])
# smallest roots of J^{d,0}(x/d) for d = 20, 40, 80, 120 (in x); compare with -gamma_k^2
for d in (20, 40, 80, 120):
    mp.dps = 60 + 2 * d
    c = [mp.binomial(d, j) * G[j] / mpf(d) ** j for j in range(d + 1)]
    rts = sorted(mpmath.polyroots(c[::-1], maxsteps=2000, extraprec=8 * d), key=lambda r: abs(r))
    print("d", d, "first roots x:", [mpmath.nstr(r, 8) for r in rts[:3]], "max|Im|", mpmath.nstr(max(abs(mpmath.im(r)) for r in rts), 3))
