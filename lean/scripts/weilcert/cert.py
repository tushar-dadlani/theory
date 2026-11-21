"""Rational interval enclosures + Gershgorin/Bareiss pre-check (the Python mirror of Ram.gramCert).
Given a numerical Gram matrix W (mpmath) and an entry radius `rad` (the precision the formal enclosures will
have), build lo/hi, D = 10^p, K = round(D*mid), rho_ij = ceil(D*rad) + 1, d = max row sum of rho, and run exact
Bareiss on K - d*I.  Returns (passes, data)."""
from fractions import Fraction as F
import math
import mpmath as mp

def bareiss_psd(M):
    M = [row[:] for row in M]; p = 1
    while M:
        a = M[0][0]; b = M[0][1:]; R = [r[1:] for r in M[1:]]
        if a > 0:
            M = [[(a*R[i][j] - b[i]*b[j]) // p for j in range(len(b))] for i in range(len(b))]; p = a
        elif a == 0 and all(x == 0 for x in b): M = R
        else: return False
    return True

def certify(W, rad, p=None):
    k = len(W)
    rad = F(mp.nstr(rad, 20, min_fixed=-mp.inf, max_fixed=mp.inf)) if not isinstance(rad, (F, int)) else F(rad)
    if p is None: p = max(12, -int(math.floor(math.log10(float(rad)))) + 3)
    D = 10**p
    mid = [[F(mp.nstr(W[i][j], p + 5, min_fixed=-mp.inf, max_fixed=mp.inf)) for j in range(k)] for i in range(k)]
    mid = [[(mid[i][j] + mid[j][i])/2 for j in range(k)] for i in range(k)]
    lo = [[mid[i][j] - rad for j in range(k)] for i in range(k)]
    hi = [[mid[i][j] + rad for j in range(k)] for i in range(k)]
    K = [[round(D*mid[i][j]) for j in range(k)] for i in range(k)]
    rho = [[math.ceil(max(K[i][j] - D*lo[i][j], D*hi[i][j] - K[i][j])) for j in range(k)] for i in range(k)]
    rho = [[max(rho[i][j], rho[j][i]) for j in range(k)] for i in range(k)]
    d = max(sum(r) for r in rho)
    ok = bareiss_psd([[K[i][j] - (d if i == j else 0) for j in range(k)] for i in range(k)])
    return ok, dict(D=D, K=K, rho=rho, d=d, lo=lo, hi=hi)
