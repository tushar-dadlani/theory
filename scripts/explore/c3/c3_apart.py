r"""C3 apartness (docs/c3_scoping.md sec. 4): explicit lower bounds for |th1(pi z)| and for X, X - 1, X + 1,
X^2 + 1 at odd-order torsion points, through the T1 factorisations.  Floats are enough here (all values are
far above 1e-10); the paper bounds are printed next to the observed minima.

 (a) delta := sup_{|Im z| <= 1/2} |th1(pi z)/(2 q^{1/4} sin(pi z)) - 1|
       paper:  delta <= sum_{n>=1} q^{n(n+1)} |sin((2n+1)v)/sin v|,  |sin(mv)/sin v| <= sum_j e^{(m-1-2j)|Im v|} (= 1 + 2cosh(2|Im v|) + ... for odd m)
 (b) |sin(pi z)|^2 = sin^2(pi x) + sinh^2(pi y) >= 4|z|^2 on the box |x|, |y| <= 1/2, hence
       |th1(pi z)| >= c0 rho(z),  c0 = 4 q^{1/4} (1 - delta),  rho(z) = dist(z, Z[i]),
     for ALL z (quasi-periodicity only increases |th1| when leaving the box).
 (c) factorisations (from T1 with b = pi/2, pi i/2, pi z2, pi i z2 and the shift th3(y) ~ th1(y - pi v0)):
       X = th3^2/th1^2,               |th3(pi w)| = e^{-pi/4 + pi Im w} |th1(pi(w - v0))|
       X - 1  = th3(0)^2 th1(pi(w+1/2))^2 / (th2(0)^2 th1(pi w)^2)
       X + 1  = -th3(0)^2 th1(pi(w+i/2)) th1(pi(w-i/2)) / (th1(pi w)^2 th1(pi i/2)^2)
       X -+ i = -th3(0)^2 th1(pi(w+u)) th1(pi(w-u)) / (th1(pi w)^2 th1(pi u)^2),  u = z2 resp. i z2
     with rho >= 1/p, 1/(2p), 1/(4p) at the shifted p-torsion points.
 (d) for p = 5, 13, 17, 29, 37, 41: observed minima over E[p] \ 0 against the bounds of (c).

usage: python3 c3_apart.py [P ...]
"""
import sys, cmath, math

PI = math.pi; q = math.exp(-PI); NT = 12
def th(k, x, nome=q):
    s = 0j
    for n in range(-NT, NT + 1):
        if k in (3, 4):
            c = nome ** (n * n) * ((-1) ** n if k == 4 else 1); s += c * cmath.exp(2j * n * x)
        else:
            c = nome ** ((n + .5) ** 2) * ((-1) ** n if k == 1 else 1); s += c * cmath.exp(1j * (2 * n + 1) * x)
    return -1j * s if k == 1 else s
def X(w): return (th(3, PI * w) / th(1, PI * w)) ** 2
def rho(z):
    x = z.real - math.floor(z.real + .5); y = z.imag - math.floor(z.imag + .5); return math.hypot(x, y)

# (a)
def ratio_bound(m, Y):  # sin(m v)/sin v = sum_j e^{i(m-1-2j)v}; |.| <= sum_j e^{(m-1-2j)|Im v|} = 1 + 2 sum cosh(2k|Im v|)
    return sum(math.exp((m - 1 - 2 * j) * Y) for j in range(m))
Y = PI / 2
delta_paper = sum(q ** (n * (n + 1)) * ratio_bound(2 * n + 1, Y) for n in range(1, 8))
G = 60
delta_obs = 0; minc = 1e9
for i in range(-G, G + 1):
    for j in range(-G, G + 1):
        z = complex(i / (2 * G), j / (2 * G))
        if z == 0: continue
        t = th(1, PI * z); s = 2 * q ** .25 * cmath.sin(PI * z)
        delta_obs = max(delta_obs, abs(t / s - 1)); minc = min(minc, abs(t) / abs(z))
c0 = 4 * q ** .25 * (1 - delta_paper)
print('(a) delta: paper bound %.5f (sum of cosh terms), observed sup on 121^2 grid %.5f' % (delta_paper, delta_obs))
print('(b) c0 = 4 q^{1/4}(1 - delta) = %.4f ; observed min |th1(pi z)|/|z| on box = %.4f' % (c0, minc))
T1MAX = 2 * sum(q ** ((n + .5) ** 2) * math.cosh((2 * n + 1) * PI / 2) for n in range(NT))
print('    upper bound |th1(pi z)| <= %.4f on the box (2 sum q^{(n+1/2)^2} cosh((2n+1) pi/2))' % T1MAX)

# (c) constants
z2 = (1 - 1j) / 4; v0 = (1 + 1j) / 2
th30, th20 = th(3, 0).real, th(2, 0).real
k_half = abs(th(1, PI * .5j)) ** 2; k_z2 = abs(th(1, PI * z2)) ** 2; k_iz2 = abs(th(1, PI * 1j * z2)) ** 2
print('(c) constants: th3(0)^2 = %.6f, th2(0)^2 = %.6f, |th1(pi i/2)|^2 = %.6f, |th1(pi z2)|^2 = %.6f = |th1(pi i z2)|^2 = %.6f'
      % (th30 ** 2, th20 ** 2, k_half, k_z2, k_iz2))
# check the factorisations at random points
import random
random.seed(3); err = 0
for _ in range(20):
    w = complex(random.uniform(-.5, .5), random.uniform(-.5, .5)); a = PI * w; t1 = th(1, a)
    err = max(err, abs(th(3, a) - 1j * q ** -.25 * cmath.exp(-1j * (a - PI * v0)) * th(1, a - PI * v0)) / abs(th(3, a)))
    err = max(err, abs((X(w) - 1) - th30 ** 2 * th(1, a + PI / 2) ** 2 / (th20 ** 2 * t1 ** 2)) / abs(X(w) - 1))
    err = max(err, abs((X(w) + 1) + th30 ** 2 * th(1, a + PI * .5j) * th(1, a - PI * .5j) / (t1 ** 2 * th(1, PI * .5j) ** 2)) / abs(X(w) + 1))
    for u, xv in ((z2, 1j), (1j * z2, -1j)):
        err = max(err, abs((X(w) - xv) + th30 ** 2 * th(1, a + PI * u) * th(1, a - PI * u) / (t1 ** 2 * th(1, PI * u) ** 2)) / abs(X(w) - xv))
print('    factorisations (c) hold at 20 random points, max rel err %.1e' % err)

# (d)
PS = [int(a) for a in sys.argv[1:]] or [5, 13, 17, 29, 37, 41]
print('(d) p | min|th1(pi w)|  bound | min|X|  bound | min|X-1|  bound | min|X+1|  bound | min|X^2+1|  bound')
for p in PS:
    mt = mx = mxm = mxp = mx2 = 1e9
    for a in range(-(p // 2), p // 2 + 1):
        for b in range(-(p // 2), p // 2 + 1):
            if (a, b) == (0, 0): continue
            w = complex(a, b) / p; x = X(w)
            mt = min(mt, abs(th(1, PI * w))); mx = min(mx, abs(x)); mxm = min(mxm, abs(x - 1))
            mxp = min(mxp, abs(x + 1)); mx2 = min(mx2, abs(x * x + 1))
    bt = c0 / p
    bx = (math.exp(-3 * PI / 4) * c0 / (2 * p)) ** 2 / T1MAX ** 2           # |th3| >= e^{-3pi/4} c0 rho(w-v0)
    bxm = th30 ** 2 * (c0 / (2 * p)) ** 2 / (th20 ** 2 * T1MAX ** 2)
    bxp = th30 ** 2 * (c0 / (2 * p)) ** 2 / (T1MAX ** 2 * k_half)
    bx1 = th30 ** 2 * (c0 / (4 * p)) ** 2 / (T1MAX ** 2 * k_z2)
    bx2 = bx1 * bx1
    print('  %3d | %.3e %.1e | %.3e %.1e | %.3e %.1e | %.3e %.1e | %.3e %.1e' % (p, mt, bt, mx, bx, mxm, bxm, mxp, bxp, mx2, bx2))
    assert mt >= bt and mx >= bx and mxm >= bxm and mxp >= bxp and mx2 >= bx2
print('all observed minima are above the explicit bounds')
