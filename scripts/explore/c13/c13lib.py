"""Shared pure-Python (no numpy/mpmath) helpers for the C1-C3 scoping checks (docs/c13_scoping.md).

Lattice L = Z[i].  Conventions:
  H(z)      = lim_{t->0} sum_{g in Z[i]} e^{-pi t |z+g|^2} / (z+g)      (Hecke-regularised class limit)
  Hsplit(z) = sum_g e^{-pi c|z+g|^2}/(z+g) - i sum_{l != 0} e^{-pi |l|^2/c} e(Re(conj(l) z))/l
              (Riemann's theta splitting at s = c; c = 1 by default)
  E1(z)     = 2 pi i Im z + pi th1'(pi z)/th1(pi z), q = e^{-pi}   (= zeta(z) - pi conj z; l4/eis.py)
  wp(z)     = Weierstrass p of Z[i]
Not a script; imported by the c13 scripts.
"""
import cmath, math

PI = math.pi
def e(x): return cmath.exp(2j*PI*x)

# ---------- theta functions at tau = i, nome q = e^{-pi}
#   theta_1(v) = 2 sum_{n>=0} (-1)^n q^{(n+1/2)^2} sin((2n+1)v), etc. (Whittaker-Watson)
Q = math.exp(-PI)
NT = 14
def th1(v, q=Q):
    return 2*sum((-1)**n * q**((n + 0.5)**2) * cmath.sin((2*n + 1)*v) for n in range(NT))
def th1d(v, q=Q):
    return 2*sum((-1)**n * q**((n + 0.5)**2) * (2*n + 1) * cmath.cos((2*n + 1)*v) for n in range(NT))
def th1dd(v, q=Q):
    return -2*sum((-1)**n * q**((n + 0.5)**2) * (2*n + 1)**2 * cmath.sin((2*n + 1)*v) for n in range(NT))
def th1ddd(v, q=Q):
    return -2*sum((-1)**n * q**((n + 0.5)**2) * (2*n + 1)**3 * cmath.cos((2*n + 1)*v) for n in range(NT))
def th2(v, q=Q):
    return 2*sum(q**((n + 0.5)**2)*cmath.cos((2*n + 1)*v) for n in range(NT))
def th3(v, q=Q):
    return 1 + 2*sum(q**(n*n)*cmath.cos(2*n*v) for n in range(1, NT))
def th4(v, q=Q):
    return 1 + 2*sum((-1)**n*q**(n*n)*cmath.cos(2*n*v) for n in range(1, NT))

def red(z):
    """reduce mod Z[i] to the box [-1/2,1/2)^2"""
    x = z.real - math.floor(z.real + 0.5); y = z.imag - math.floor(z.imag + 0.5)
    return complex(x, y)

def E1(z):
    z = red(z)
    return 2j*PI*z.imag + PI*th1d(PI*z)/th1(PI*z)

# ---------- Riemann splitting form (Gaussian-fast, absolutely convergent)
def Hsplit(z, c=1.0, R=7):
    s = 0j
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            w = z + complex(m, n)
            if w != 0: s += cmath.exp(-PI*c*abs(w)**2)/w
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            if m == 0 and n == 0: continue
            l = complex(m, n)
            s += -1j*cmath.exp(-PI*abs(l)**2/c)*e((l.conjugate()*z).real)/l
    return s

def Hclass(z, t, R=None):
    """regularised class sum sum_g e^{-pi t|z+g|^2}/(z+g), box truncated where the Gaussian is < 1e-17"""
    if R is None: R = int(math.sqrt(40/(PI*t))) + 2
    s = 0j
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            w = z + complex(m, n)
            s += cmath.exp(-PI*t*abs(w)**2)/w
    return s

# ---------- Weierstrass functions of Z[i] in theta form
#   Z(z) := pi th1'(pi z)/th1(pi z) (= zeta(z) - pi z on the real-period normalisation), wp = -Z' + c0
def Zt(z):
    v = PI*z; return PI*th1d(v)/th1(v)
def Ztd(z):
    v = PI*z; t = th1(v); return PI*PI*(th1dd(v)/t - (th1d(v)/t)**2)
def Ztdd(z):
    v = PI*z; t = th1(v); a = th1d(v)/t; b = th1dd(v)/t; c = th1ddd(v)/t
    return PI**3*(c - 3*a*b + 2*a**3)
# th1'''(0)/th1'(0) fixes the constant: zeta = Z + eta_1 z, eta_1 = -(pi^2/3) th1'''(0)/th1'(0) = pi, wp = -Z' - eta_1
C_WP = (PI*PI/3)*(th1ddd(0)/th1d(0)).real   # = -eta_1 = -pi
def wp(z): return -Ztd(z) + C_WP
def wpd(z): return -Ztdd(z)

def wp_direct(z, R=80):
    """Weierstrass p by its defining lattice sum over the symmetric box |m|,|n| <= R (error O(1/R^2))"""
    s = 1/z**2
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            if m == 0 and n == 0: continue
            w = complex(m, n)
            s += 1/(z - w)**2 - 1/w**2
    return s

# ---------- kappa (cusp recursion K41.kapO), as in scripts/explore/hecke/cusp_modl.py
def rnd(p, q): return (2*p + q)//(2*q)
def kap(p, q):
    A, B = (0, 0), (1, 0)
    def mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])
    def ip(k): return [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
    while True:
        k = rnd(p, q); r = p - k*q; c = ip(k)
        if r == 0:
            v = mul(B, c); return complex(A[0] + v[0], A[1] + v[1])
        Bc = mul(B, c); A = (A[0] + Bc[0], A[1] + Bc[1]); B = (-Bc[0], -Bc[1])
        p, q = (-q, 2*r) if r > 0 else (q, -2*r)

def primary(x, y):
    """alpha = x + iy = 1 mod (2+2i)  <=>  y even and x + y = 1 mod 4 (BSDThetaCoeff convention)"""
    return y % 2 == 0 and (x + y) % 4 == 1
