"""Route T, M1, B3 (BSDRVZQ1-2): the real row g(t) = e^t sum_{n = c mod N} n e^{-pi n^2 e^t}.
Checks (N = 6, c = 1):
  * the dual series (1/N) sum_m phi_m beta_m f_{0,beta_m}(t) equals g(t)        (rp_row);
  * int_R g = cot(pi c/N)/N                                                     (rz_lim: V0/N, V0 = cot);
  * e^t |g(t)| <= K F(t), F = f_{1/2, 1/(2N)}: the ratio stays bounded           (rz_maj).
The direct sum is used for t >= 0, the dual sum for t < 0 (each converges fast there)."""
import math
N = 6; c = 1

def g(t):  # direct class sum
    u = math.exp(t); s = 0.0
    for k in range(-60, 61):
        n = k * N + c; x = math.pi * n * n * u
        if x < 700: s += n * math.exp(-x)
    return u * s

def gd(t):  # dual: (1/N) sum phi_m beta_m f_{0,beta_m}
    s = 0.0
    for m in range(0, 4000):
        b = (m + 1) / N; ph = 2 * math.sin(2 * math.pi * (m + 1) * c / N)
        x = math.pi * b * b * math.exp(-t)
        if x > 700: break
        s += ph * b * math.exp(-t / 2 - x)
    return s / N

G = lambda t: gd(t) if t < 0 else g(t)
print("dual check", g(-1.0), gd(-1.0), g(0.3), gd(0.3))
h = 0.001
I = sum(G(-30 + i * h) * h for i in range(int(40 / h)))
print("int", I, "cot/N", 1 / math.tan(math.pi * c / N) / N)
mx = 0; arg = None
for i in range(-400, 400):
    t = i / 40
    gv = G(t)
    lf = -t / 2 - math.pi * (0.25 * math.exp(t) + math.exp(-t) / (4 * N * N))
    if abs(gv) > 0:
        r = math.exp(t + math.log(abs(gv)) - lf)
        if r > mx: mx = r; arg = t
print("max e^t|g|/F", mx, "at t =", arg)
