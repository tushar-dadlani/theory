r"""High-precision complex arithmetic and the C3 objects (docs/c3_scoping.md), pure Python (decimal only).

Not a script; imported by the c3 scripts.  Default working precision PREC = 60 significant digits.

Objects (lattice L = Z[i], tau = i, nome q = e^{-pi}; theta functions in the elliptic variable x = pi z):
  th(k, x, d=0, nome=Q)   d-th derivative of theta_k(x | nome), k = 1..4 (Whittaker-Watson normalisation)
                          th3 = sum q^{n^2} e^{2inx}, th4 = sum (-1)^n q^{n^2} e^{2inx},
                          th2 = sum q^{(n+1/2)^2} e^{i(2n+1)x}, th1 = -i sum (-1)^n q^{(n+1/2)^2} e^{i(2n+1)x}
  Z1(x)  = th1'(x)/th1(x)
  Hth(z) = pi Z1(pi z) + 2 pi i Im z                       (theta form of E1*)
  Hs(z, c=1) = sum_g e^{-pi c|z+g|^2}/(z+g) - i sum_{l != 0} e^{-pi|l|^2/c} e(Re(conj(l) z))/l
                                                           (Riemann split series = C2's class-limit closed form)
  X(z)   = (th3(pi z)/th1(pi z))^2
"""
from decimal import Decimal as D, getcontext
import random

PREC = 60
getcontext().prec = PREC + 10

def _pi():
    getcontext().prec += 2
    three = D(3); lasts, t, s, n, na, d, da = 0, three, 3, 1, 0, 0, 24
    while s != lasts:
        lasts = s; n, na = n + na, na + 8; d, da = d + da, da + 32; t = (t * n) / d; s += t
    getcontext().prec -= 2
    return +s
PI = _pi()
ZERO, ONE, TWO = D(0), D(1), D(2)

def rcos_sin(x):
    """(cos x, sin x) for real Decimal x (argument reduction mod 2 pi, then Taylor)."""
    twopi = 2 * PI
    k = (x / twopi).to_integral_value()
    y = x - k * twopi
    getcontext().prec += 4
    c, s, term, i = ONE, ZERO, ONE, 0
    # term = y^i / i!
    while True:
        i += 1; term = term * y / i
        if term == 0 or abs(term) < D(10) ** (-(PREC + 12)): break
        r = i % 4
        if r == 1: s += term
        elif r == 2: c -= term
        elif r == 3: s -= term
        else: c += term
    getcontext().prec -= 4
    return +c, +s

class C:
    __slots__ = ('re', 'im')
    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, D) else D(re)
        self.im = im if isinstance(im, D) else D(im)
    @staticmethod
    def of(z):
        if isinstance(z, C): return z
        if isinstance(z, complex): return C(D(repr(z.real)), D(repr(z.imag)))
        return C(D(z) if not isinstance(z, D) else z, 0)
    def __add__(a, b): b = C.of(b); return C(a.re + b.re, a.im + b.im)
    __radd__ = __add__
    def __neg__(a): return C(-a.re, -a.im)
    def __sub__(a, b): b = C.of(b); return C(a.re - b.re, a.im - b.im)
    def __rsub__(a, b): return C.of(b) - a
    def __mul__(a, b):
        b = C.of(b); return C(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = C.of(b); n = b.re * b.re + b.im * b.im
        return C((a.re * b.re + a.im * b.im) / n, (a.im * b.re - a.re * b.im) / n)
    def __rtruediv__(a, b): return C.of(b) / a
    def __pow__(a, k):
        r = C(1)
        for _ in range(k): r = r * a
        return r
    def conj(a): return C(a.re, -a.im)
    def abs2(a): return a.re * a.re + a.im * a.im
    def __abs__(a): return (a.re * a.re + a.im * a.im).sqrt()
    def __complex__(a): return complex(float(a.re), float(a.im))
    def __repr__(a): return '(%s %s %si)' % (format(float(a.re), '.15g'), '+' if a.im >= 0 else '-', format(abs(float(a.im)), '.15g'))

I = C(0, 1)

def cexp(z):
    z = C.of(z); m = z.re.exp(); c, s = rcos_sin(z.im); return C(m * c, m * s)

def e(x):
    """e(x) = exp(2 pi i x) for real Decimal x."""
    c, s = rcos_sin(2 * PI * x); return C(c, s)

def csin(z): z = C.of(z); return (cexp(I * z) - cexp(-I * z)) / (2 * I)

Q = (-PI).exp()          # nome q = e^{-pi}
NT = 16                  # |n| <= NT in theta sums: q^{n^2} e^{2n|Im x|} < 1e-70 for |Im x| <= 2 pi

_qpow = {}
def _qp(nome, ex):
    """nome^ex for Decimal ex via exp(ex log nome); cached"""
    key = (nome, ex)
    if key not in _qpow: _qpow[key] = (ex * nome.ln()).exp()
    return _qpow[key]

def th(k, x, d=0, nome=None):
    """d-th derivative of theta_k at complex x."""
    if nome is None: nome = Q
    x = C.of(x); s = C(0)
    for n in range(-NT, NT + 1):
        if k in (3, 4):
            m = 2 * n; coef = _qp(nome, D(n * n))
            if k == 4 and n % 2: coef = -coef
        else:
            m = 2 * n + 1; coef = _qp(nome, (D(n) + D('0.5')) ** 2)
        if k == 1 and n % 2: coef = -coef
        f = cexp(I * x * m) * coef
        if d: f = f * (I * m) ** d
        s = s + f
    if k == 1: s = s * (-I)
    return s

def Z1(x): return th(1, x, 1) / th(1, x)
def Pfun(x): return (th(3, x) / th(1, x)) ** 2          # P(x) = (th3/th1)^2
def X(z): return Pfun(PI * C.of(z))
def Hth(z):
    z = C.of(z); return PI * Z1(PI * z) + 2 * PI * I * z.im

def Hs(z, c=ONE, R=9):
    """Riemann split series with split parameter c (independent of c)."""
    z = C.of(z); c = D(c); s = C(0)
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            w = z + C(m, n)
            a2 = w.abs2()
            if a2 == 0: raise ZeroDivisionError
            s = s + C((-PI * c * a2).exp()) / w
    for k in range(-R, R + 1):
        for l in range(-R, R + 1):
            if k == 0 and l == 0: continue
            lam = C(k, l)
            ph = e(k * z.re + l * z.im)                     # Re(conj(l) z) = k x + l y
            s = s - I * ph * C((-PI * (k * k + l * l) / c).exp()) / lam
    return s

def rnd(lo=-0.5, hi=0.5, avoid=()):
    """random Decimal complex in the box, at distance > 0.06 from the points in avoid (mod L)"""
    while True:
        z = C(D(repr(random.uniform(lo, hi))), D(repr(random.uniform(lo, hi))))
        ok = True
        for a in avoid:
            a = C.of(a); w = z - a
            dx = float(w.re) - round(float(w.re)); dy = float(w.im) - round(float(w.im))
            if dx * dx + dy * dy < 0.06 ** 2: ok = False
        if ok: return z

def digits(err, scale=None):
    """number of correct significant digits of an error (relative to scale if given)"""
    import math
    err = abs(err) if not isinstance(err, D) else err
    if scale is not None: err = err / max(D(1), abs(scale) if not isinstance(scale, D) else scale)
    if err == 0: return PREC
    return -float(err.log10())

# frequently used constants
z2 = C(1, -1) / 4                 # 1/(2+2i)
v0 = C(1, 1) / 2                  # (1+i)/2
HALF = C(D('0.5'), 0)
IHALF = C(0, D('0.5'))
