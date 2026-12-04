r"""C3-min: the analytic identities that C5 + V actually consume (docs/c13_scoping.md sec. 4.2).
X(z) := wp(z)/varpi^2, varpi := 2 H(z2)/(1+i), z2 = 1/(2+2i) (the point u2), v0 = (1+i)/2.

 ID0  varpi real > 0, X(1/2) = 1, X(v0) = 0, X(z2) = i
 ID2  CM: X(iz) = -X(z)                                         (lattice reindexing)
 ID3  (1+i)-map: X((1+i)z) * 2i X(z) = X(z)^2 - 1                (=> duplication with ID2, algebra)
      ID3 = [distribution of wp over (1+i)^{-1}L/L: wp(z) + wp(z+v0) = 2i wp((1+i)z) + wp(v0), lattice reindexing]
          + [half-period law X(z) X(z+v0) = -1]
 HP   theta form: X(z) = -i (th1'(0)^2... ) -> checked as X(z) = k (th3(pi z)/th1(pi z))^2 with k = -X... (prints k)
      and X(z + v0) = -1/X(z) follows from th1(v + pi(1+i)/2) ~ th3(v) (series half-period shift)
 ID4  ORB: sum_{zeta in mu4} H(z2 + zeta w)/varpi = 2(1+i)(X(w)^2-1)/(X(w)^2+1)
      and its half-period form: z2 + i w = i(w + z2 - 1/2), z2 - w = -(w + z2 - v0'), ... (CM moves all four
      points to v + (1/2)L, v = w + z2)
 DUP  X(2z) 4X(z)(X(z)^2-1) = (X(z)^2+1)^2

usage: python3 c3_min.py
"""
import sys, os, cmath, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c13lib import PI, E1, red, wp, th1, th3

H = E1
z2 = 1/(2 + 2j); v0 = (1 + 1j)/2
vp = (2*H(z2)/(1 + 1j))
X = lambda z: wp(z)/vp**2

def rz():
    while True:
        z = complex(random.uniform(-.5, .5), random.uniform(-.5, .5))
        if abs(red(z)) > .08 and abs(red(z - v0)) > .08: return z

def mx(f, n=25):
    m = 0
    for _ in range(n):
        try: m = max(m, f())
        except ZeroDivisionError: pass
    return m

random.seed(5)
print('ID0 varpi = %s ; X(1/2) = %s ; X(v0) = %s ; X(z2) = %s' % (vp, X(0.5), X(v0 + 1e-9), X(z2)))
print('ID2 CM            max err %.1e' % mx(lambda: abs(X(1j*(z := rz())) + X(z))))
def id3():
    z = rz(); return abs(X((1 + 1j)*z)*2j*X(z) - (X(z)**2 - 1))/(1 + abs(X(z))**2)
print('ID3 (1+i)-map     max err %.1e' % mx(id3))
def dist():
    z = rz(); return abs(wp(z) + wp(z + v0) - 2j*wp((1 + 1j)*z))/(1 + abs(wp(z)))
print('ID3a wp(z)+wp(z+v0) = 2i wp((1+i)z)  [wp(v0) = 0]   max err %.1e' % mx(dist))
print('ID3b X(z)X(z+v0) = -1                 max err %.1e' % mx(lambda: abs(X(z := rz())*X(z + v0) + 1)))
ks = [X(z)*(th1(PI*z)/th3(PI*z))**2 for z in (0.13 + 0.07j, 0.31 - 0.22j, -0.4 + 0.1j)]
print('HP  X(z) (th1/th3)^2(pi z) = const: %s, %s, %s' % tuple(ks))
def orb():
    w = rz()
    if min(abs(red(z2 + zt*w)) for zt in (1, 1j, -1, -1j)) < .08: raise ZeroDivisionError
    x = X(w); s = sum(H(z2 + zt*w) for zt in (1, 1j, -1, -1j))/vp
    return abs(s - 2*(1 + 1j)*(x*x - 1)/(x*x + 1))/(1 + abs(s))
print('ID4 ORB           max err %.1e' % mx(orb))
def orbhp():
    w = rz(); v = w + z2
    if min(abs(red(v + h)) for h in (0, -.5, -v0, .5j)) < .08: raise ZeroDivisionError
    a = sum(H(z2 + zt*w) for zt in (1, 1j, -1, -1j))
    b = H(v) - 1j*H(v - .5) - H(v - v0) + 1j*H(v + .5j)
    return abs(a - b)
print('ID4 half-period form  sum = H(v) - iH(v-1/2) - H(v-v0) + iH(v+i/2), v = w+z2:  max err %.1e' % mx(orbhp))
def dup():
    z = rz(); x = X(z); return abs(X(2*z)*4*x*(x*x - 1) - (x*x + 1)**2)/(1 + abs(x))**4
print('DUP duplication   max err %.1e' % mx(dup))
