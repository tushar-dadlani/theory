r"""Common objects for the heH scoping (docs/heH_scoping.md).  Library, not a script.

mpmath is required.  If it is not importable, set HEH_MPMATH=/path/containing/mpmath (a directory that has
the `mpmath` package in it); the scripts are meant to be run with `python3 -I`, which ignores PYTHONPATH.

Lean objects mirrored here (p prime, p = 1 mod 8, p | r^2 + 1, r < p; labels v = (x, y), x, y < p):

  dlU(p,x,y)   = ((x + y) * ((p+1)//2)) mod p                    Cx.dlU      (CxDistLabel)
  dlV(p,r,x,y) = ((y - x) * r * ((p+1)//2)) mod p                Cx.dlV
  dlB1 = dlU + p*((1 - dlU) mod 4),  dlB2 = dlV + p*((0 - dlV) mod 4)   (beta = b1 + b2 i, = 1 mod 4, = 0 mod 4)
  eLab(p,r,x,y) = LgG(4p-1, 2p, b1, b2)
                = LgC(4p-1, b1 mod 4p, b2 mod 4p) + LgC(4p-1, (b1+2p) mod 4p, (b2+2p) mod 4p)
  LgC(P,r,s)   = Cls1(r,s; y=1) + (-i/M) * sum_{k,l<M} e((kr+ls)/M) Cls1(k,l; Y=1/M^2)    (def, CxClassLimit7)
  Cls1(r,s; y) = sum_{alpha = r+si mod M, alpha != 0} e^{-pi|alpha|^2 y} / conj(alpha)       (CxClassLimit2)
  Phihat       = p * eLab(p,r,0,0)                                (Lean theorem HeckeC3Norm.p_mul_L00)
  cN p         = p (1+i) / (2 Phihat);   eT = cN * eLab            (HeckeC3Norm.cN, eT; eTc in CxBirch)
  wpt(p,r,x,y) = (dlU + i dlV)/p                                  (HeckeC3CxTor.wpt)
  sigma(x,y)   = (r x mod p, (p-r) y mod p)                       (beta -> i beta)
  z2 = (1-i)/4,  h = Hs(z2),  vi = (1+i) h^{-1} / 2  (= 1/varpi, varpi = 2h/(1+i))   (Cx.ellZ2, HeckeC3CxW.viW)

Analytic functions (L = Z[i], tau = i, nome q = e^{-pi}, theta_k(x|q) Whittaker-Watson, mpmath.jtheta):
  Hth(z)   = pi th1'(pi z)/th1(pi z) + 2 pi i Im z     (theta form; Cx.ell_link)
  Hsplit(z)= sum_g e^{-pi|z+g|^2}/(z+g) - i sum_{l!=0} e^{-pi|l|^2} e(Re(conj(l) z))/l   (Cx.Hs, CxSplitH)
  X(z)     = (th3(pi z)/th1(pi z))^2                  (Cx.ellXN / Cx.ellXD)
"""
import os
import sys

try:
    import mpmath  # noqa: F401
except ImportError:
    _p = os.environ.get("HEH_MPMATH")
    if _p:
        sys.path.insert(0, _p)
    import mpmath  # noqa: F401

from mpmath import mp, mpf, mpc, pi, exp, jtheta, conj, floor, fabs

I = mpc(0, 1)


def set_dps(d):
    mp.dps = d


def Q():
    return exp(-pi)


def reduce_lat(z):
    """z - (nearest Gaussian integer), so that |Re|, |Im| <= 1/2."""
    a = floor(z.real + mpf(1) / 2)
    b = floor(z.imag + mpf(1) / 2)
    return mpc(z.real - a, z.imag - b)


def Hth(z):
    """Theta form of Hs: pi th1'(pi z)/th1(pi z) + 2 pi i Im z (Z[i]-periodic; reduce first)."""
    z = reduce_lat(mpc(z))
    q = Q()
    x = pi * z
    return pi * jtheta(1, x, q, 1) / jtheta(1, x, q) + 2 * pi * I * z.imag


def Hsplit(z, R=None):
    """The split series Cx.Hs (both lattice sums truncated at |a|,|b| <= R)."""
    z = mpc(z)
    if R is None:
        R = int(mpmath.sqrt(mp.dps * mpmath.log(10) / pi)) + 3
    s1 = mpc(0)
    s2 = mpc(0)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            w = z + mpc(a, b)
            s1 += exp(-pi * (w.real ** 2 + w.imag ** 2)) / w
            if a or b:
                lam = mpc(a, b)
                s2 += exp(-pi * (a * a + b * b)) * mpmath.expj(2 * pi * (a * z.real + b * z.imag)) / lam
    return s1 - I * s2


def X(z):
    z = reduce_lat(mpc(z))
    q = Q()
    return (jtheta(3, pi * z, q) / jtheta(1, pi * z, q)) ** 2


# ---------------------------------------------------------------- labels

def roots_r(p):
    return [r for r in range(p) if (r * r + 1) % p == 0]


def dlU(p, x, y):
    return ((x + y) * ((p + 1) // 2)) % p


def dlV(p, r, x, y):
    return ((y - x) * r * ((p + 1) // 2)) % p


def dlB(p, r, x, y):
    u, v = dlU(p, x, y), dlV(p, r, x, y)
    return u + p * ((1 - u) % 4), v + p * ((0 - v) % 4)


def wpt(p, r, x, y):
    return mpc(dlU(p, x, y), dlV(p, r, x, y)) / p


def sigma(p, r, x, y, j=1):
    for _ in range(j % 4):
        x, y = (r * x) % p, ((p - r) * y) % p
    return x, y


def tau(p, r, x, y):
    """The corrected label map: (x, y) -> (c1 y, c2 x) mod p, c1 = (2+2r)^{-1}, c2 = (2-2r)^{-1}.
    In Gaussian terms beta -> t * conj(beta) mod p with t = (2+2i)^{-1} mod p."""
    c1 = pow((2 + 2 * r) % p, -1, p)
    c2 = pow((2 - 2 * r) % p, -1, p)
    return (c1 * y) % p, (c2 * x) % p


# ---------------------------------------------------------------- C2 table via the closed form

def LgC_closed(P, r, s, H=Hth):
    """Paper identity (checked numerically in heh_lgc_def.py): LgC(P,r,s) = (1/M) conj(Hs((r+si)/M))."""
    M = P + 1
    return conj(H(mpc(r, s) / M)) / M


def eLab(p, r, x, y, H=Hth):
    b1, b2 = dlB(p, r, x, y)
    P, M, d = 4 * p - 1, 4 * p, 2 * p
    return LgC_closed(P, b1 % M, b2 % M, H) + LgC_closed(P, (b1 + d) % M, (b2 + d) % M, H)


class Table:
    """eT and the H-side for one (p, r)."""

    def __init__(self, p, r, H=Hth):
        self.p, self.r, self.H = p, r, H
        self.Phi = p * eLab(p, r, 0, 0, H)                  # p_mul_L00
        self.cN = p * (1 + I) / (2 * self.Phi)
        self.z2 = mpc(1, -1) / 4
        self.h = H(self.z2)
        self.vi = (1 + I) / self.h / 2
        self._e = {}

    def eT(self, x, y):
        k = (x, y)
        if k not in self._e:
            self._e[k] = self.cN * eLab(self.p, self.r, x, y, self.H)
        return self._e[k]

    def Hz(self, w):
        return self.H(self.z2 + w)
