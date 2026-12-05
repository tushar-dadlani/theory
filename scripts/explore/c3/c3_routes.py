r"""C3: checks behind the comparison of ID4 routes and of the theta-side alternatives (docs/c3_scoping.md sec. 1.3-1.5, 2.4).
Pure Python, 60 digits (mpc.py).

 R1 route (alpha), half-period form: with v = w + z2,
      ORB = H(v) - iH(v+1/2) - H(v+v0) + iH(v+i/2)  and  H(v + h_k) = pi Z_k(pi v) + 2 pi i Im v  (k = 2, 3, 4)
      hence ORB = pi[(Z1 - Z3) - i(Z2 - Z4)](pi v) with NO additive constant;
      Z1 - Z3 = c13 th2 th4/(th1 th3),  Z2 - Z4 = c24 th1 th3/(th2 th4)  (prints c13, c24 against th3(0)^2)
 R2 the quarter-period transfer is not a Moebius map: X(w + z2) is not a Moebius function of X(w)
      (cross-ratio of 4 points is not preserved), so route (alpha) needs a translation formula by u2 anyway
 R3 the even part of translation by u2 (the analytic input of route gamma), closed form:
      S(w) = H(z2+w) + H(z2-w) = (1+i) varpi (X(w)+i)/(X(w)-i);   antisymmetric part by (1+i)-distribution:
      H(z2+w) - H(z2-w) = (1+i) H(1/2 + (1+i)w)
 R4 route (beta) data: residue of RHS(w) = 2(1+i)(X^2-1)/(X^2+1) at w = -z2 equals 1/varpi (finite difference),
      X'(z2) = 2(1-i) varpi, wp'(z2)^2 = -8i varpi^6 (curve at z2; NOT needed on route gamma)
 R5 theta-side alternatives via theta uniqueness (not on the recommended path):
      CM      th1(ix) = i e^{x^2/pi} th1(x),  th3(ix) = e^{x^2/pi} th3(x)
      (1+i)   th1((1+i)x) = c e^{(1-i)x^2/pi} th1(x) th3(x)   c = (1+i)/th3(0)  (degree 2; the odd subspace is 1-dim)
 R6 Fourier-Liouville sanity: the x-Fourier coefficients of H on lines Im z = y (0<y<1),
      a_n(y) = int_0^1 H(x+iy) e^{-2 pi i n x} dx, satisfy a_n(y) e^{2 pi n y} = const for n != 0
      (trapezoid rule, 64 nodes, exponentially accurate for periodic analytic integrands)

usage: python3 c3_routes.py
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpc import *

def rel(a, b):
    a = C.of(a); b = C.of(b); return digits(abs(a - b), max(abs(a), abs(b)))
def Zk(k, x): return th(k, x, 1) / th(k, x)
one_i = C(1, 1)
random.seed(4)
pts = [rnd(avoid=[0, HALF, IHALF, v0, z2, I * z2, -z2, -I * z2]) for _ in range(4)]
h = Hs(z2); vp = 2 * h / one_i

print('R1 route (alpha) half-period form')
e1 = []; e2 = []; c13s = []; c24s = []
for w in pts:
    v = w + z2
    orb = sum((Hs(z2 + zt * w) for zt in (C(1), I, C(-1), -I)), C(0))
    hp = Hs(v) - I * Hs(v + HALF) - Hs(v + v0) + I * Hs(v + IHALF)
    x = PI * v
    tf = PI * ((Zk(1, x) - Zk(3, x)) - I * (Zk(2, x) - Zk(4, x)))
    e1.append(rel(orb, hp)); e2.append(rel(hp, tf))
    c13s.append((Zk(1, x) - Zk(3, x)) * th(1, x) * th(3, x) / (th(2, x) * th(4, x)))
    c24s.append((Zk(2, x) - Zk(4, x)) * th(2, x) * th(4, x) / (th(1, x) * th(3, x)))
print('   ORB = H(v) - iH(v+1/2) - H(v+v0) + iH(v+i/2)             min digits %.1f' % min(e1))
print('   ... = pi[(Z1-Z3) - i(Z2-Z4)](pi v), constant 0           min digits %.1f' % min(e2))
print('   c13 = %s (constant: spread %.1f digits), c24 = %s; th3(0)^2 = %s' % (c13s[0], min(rel(c, c13s[0]) for c in c13s), c24s[0], th(3, 0) ** 2))

print('R2 quarter-period transfer is not Moebius')
def cr(a, b, c, d): return (a - c) * (b - d) / ((a - d) * (b - c))
ws = pts
xa = [X(w) for w in ws]; xb = [X(w + z2) for w in ws]
print('   cross-ratio of X(w_j): %s ; of X(w_j + z2): %s  (differ => not Moebius)' % (cr(*xa), cr(*xb)))

print('R3 even/odd parts of translation by u2')
print('   S(w) = (1+i) varpi (X+i)/(X-i)                            min digits %.1f'
      % min(rel(Hs(z2 + w) + Hs(z2 - w), one_i * vp * (X(w) + I) / (X(w) - I)) for w in pts))
print('   H(z2+w) - H(z2-w) = (1+i) H(1/2 + (1+i)w)                 min digits %.1f'
      % min(rel(Hs(z2 + w) - Hs(z2 - w), one_i * Hs(HALF + one_i * w)) for w in pts))

print('R4 route (beta) data')
eps = D(10) ** -30
def rhs(w): x = X(w); return 2 * one_i * (x * x - 1) / (x * x + 1)
res = rhs(-z2 + eps) * eps
print('   residue of RHS at -z2: %s, 1/varpi = %s, digits %.1f (limited by eps = 1e-30)' % (res, 1 / vp, rel(res, 1 / vp)))
Xd = PI * (2 * th(3, PI * z2) * (th(3, PI * z2, 1) * th(1, PI * z2) - th(3, PI * z2) * th(1, PI * z2, 1)) / th(1, PI * z2) ** 3)
print('   X\'(z2) = 2(1-i) varpi                                     digits %.1f' % rel(Xd, 2 * C(1, -1) * vp))

print('R5 theta-side alternatives (theta uniqueness)')
cm1 = min(rel(th(1, I * PI * z), I * (PI * z * z).exp() * th(1, PI * z)) if False else
          rel(th(1, I * PI * z), I * cexp(PI * z * z) * th(1, PI * z)) for z in pts)
cm3 = min(rel(th(3, I * PI * z), cexp(PI * z * z) * th(3, PI * z)) for z in pts)
print('   CM th1(ix) = i e^{x^2/pi} th1(x): %.1f digits;  th3(ix) = e^{x^2/pi} th3(x): %.1f digits' % (cm1, cm3))
cs = [th(1, one_i * PI * z) / (cexp(C(1, -1) * PI * z * z) * th(1, PI * z) * th(3, PI * z)) for z in pts]
print('   th1((1+i)x) = c e^{(1-i)x^2/pi} th1(x) th3(x): c = %s (spread %.1f digits); c = (1+i)/th3(0) (derivative at 0): %.1f digits'
      % (cs[0], min(rel(c, cs[0]) for c in cs), rel(cs[0], one_i / th(3, 0))))

print('R6 Fourier-Liouville sanity (a_n(y) e^{2 pi n y} independent of y, n != 0)')
getcontext().prec = 40
Nn = 64
def an(n, y):
    s = C(0)
    for j in range(Nn):
        x = D(j) / Nn; s = s + Hth(C(x, y)) * e(-n * x)
    return s / Nn
for n in (1, 2, -1):
    vals = [an(n, D(y)) * C((2 * PI * n * D(y)).exp()) for y in ('0.3', '0.5', '0.7')]
    print('   n = %2d: %s, %s, %s' % (n, vals[0], vals[1], vals[2]))
