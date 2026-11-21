# Is Phi(sqrt(s)) log-concave on s > 0?  (sufficient for Turan d = 2 via moments of a log-concave weight)
# Phi(u) = sum_n (2 pi^2 n^4 e^{9u} - 3 pi n^2 e^{5u}) exp(-pi n^2 e^{4u})   (CNV normalisation)
import mpmath
from mpmath import mp, mpf
mp.dps = 40
def Phi(u):
    s = mpf(0)
    for n in range(1, 30):
        s += (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u) - 3 * mp.pi * n ** 2 * mp.exp(5 * u)) * mp.exp(-mp.pi * n * n * mp.exp(4 * u))
    return s
f = lambda s: mp.log(Phi(mp.sqrt(s)))
worst = None
for k in range(1, 400):
    s = mpf(k) / 50
    d2 = mp.diff(f, s, 2)
    if worst is None or d2 > worst[0]: worst = (d2, s)
    if k in (1, 2, 5, 10, 25, 50, 100, 200, 300, 399): print(mpmath.nstr(s, 4), mpmath.nstr(d2, 6))
print("max second derivative", mpmath.nstr(worst[0], 6), "at s =", mpmath.nstr(worst[1], 4))
# near 0: Phi even in u, so Phi(sqrt s) = Phi(0) + Phi''(0) s/2 + Phi''''(0) s^2/24 ...
p0 = Phi(0); p2 = mp.diff(Phi, 0, 2); p4 = mp.diff(Phi, 0, 4)
print("Phi(0), Phi''(0), Phi''''(0):", mpmath.nstr(p0, 10), mpmath.nstr(p2, 10), mpmath.nstr(p4, 10))
print("(log Phi(sqrt s))''(0) = p4/(12 p0) - (p2/(2 p0))^2 =", mpmath.nstr(p4 / (12 * p0) - (p2 / (2 * p0)) ** 2, 10))
