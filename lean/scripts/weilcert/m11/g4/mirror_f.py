"""Exact mirror (Python ints + Fractions) of the generation-4 checker CxPhiFk (W980)."""
import sys, math, copy
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror_s import *      # F, rdn, rup, psCq, psSq, trig0, psFm, psFmOK, pzBOK, pzBlk, wtLB, chk03, tail3, invSucc, ...

def fkDn(k, m): return m // (2 ** k)
def fkUp(k, m): return -((-m) // (2 ** k))
def fkRc(P, D): return (2 ** (3 * P)) // D if D > 0 else 0
def fkPL(eL, eH, lo): return eL * lo if lo >= 0 else eH * lo
def fkPH(eL, eH, hi): return eH * hi if hi >= 0 else eL * hi
def fkSqL(x0, x1, p):
    if x0 - p >= 0: return (x0 - p) ** 2
    if p - x1 >= 0: return (x1 - p) ** 2
    return 0
def fkMx(x0, x1, p): return (x1 - p) if (x1 - p) + (x0 - p) >= 0 else (p - x0)
Z = (0, 0, 0, 0)
def fkAdd(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])
def fkNeg(x): return (-x[1], -x[0], -x[3], -x[2])
def fkCmP(k, c, x): return (fkDn(k, c * x[0]), fkUp(k, c * x[1]), fkDn(k, c * x[2]), fkUp(k, c * x[3]))
def fkCm(k, c, x): return fkCmP(k, c, x) if c >= 0 else fkNeg(fkCmP(k, -c, x))
def fkCmI(P, eL, eH, x):
    return (fkDn(P, fkPL(eL, eH, x[0])), fkUp(P, fkPH(eL, eH, x[1])), fkDn(P, fkPL(eL, eH, x[2])), fkUp(P, fkPH(eL, eH, x[3])))
def fkWh(P, x, h):
    return (x[0] + fkDn(P, 0 if x[2] >= 0 else x[2] * h), x[1] + fkUp(P, x[3] * h if x[3] >= 0 else 0))
def fkWh0(P, x, h):
    w = fkWh(P, x, h); return (max(0, w[0]), w[1])
def fkMul(P, x, y, yw):
    return (fkDn(P, x[0] * y[0]), fkUp(P, x[1] * y[1]),
            fkDn(P, fkPL(yw[0], yw[1], x[2]) + fkPL(x[0], x[1], y[2])), fkUp(P, fkPH(yw[0], yw[1], x[3]) + fkPH(x[0], x[1], y[3])))
def fkW(P, x0, x1, p, p2):
    w0 = fkRc(P, (x0 - p) ** 2 + p2)
    qL = fkDn(P, w0 * fkRc(P, fkMx(x0, x1, p) ** 2 + p2))
    qH = fkUp(P, (w0 + 1) * (fkRc(P, fkSqL(x0, x1, p) + p2) + 1))
    return (w0, w0 + 1, fkDn(P, -fkPH(qL, qH, x1 + (x0 - 2 * p))), fkUp(P, -fkPL(qL, qH, x0 + (x0 - 2 * p))))
def mant(P, q):
    assert q.denominator <= 2 ** P and (2 ** P) % q.denominator == 0, q
    return int(q * 2 ** P)
def fkXs(P, x0, x1, L):
    A, B = Z, Z
    for (py, E, C, c) in L:
        pym, cm = mant(P, py), mant(P, c)
        w = fkW(P, x0, x1, 0, pym * pym)
        A = fkAdd(A, fkCm(P + P, cm * -pym, w)); B = fkAdd(B, fkCm(P, -cm, w))
    return A, B
def fkYs(P, x0, x1, Y):
    A, B = Z, Z
    for (om, py, E, C, c) in Y:
        omm, pym, cm = mant(P, om), mant(P, py), mant(P, c)
        w1 = fkW(P, x0, x1, omm, pym * pym); w2 = fkW(P, x0, x1, -omm, pym * pym)
        S = fkAdd(w1, w2); Pm = fkMul(P, w1, w2, fkWh0(P, w2, x1 - x0))
        A = fkAdd(A, fkCm(P + P, cm * -pym, S))
        B = fkAdd(B, fkCm(P, cm, fkAdd(fkCm(P + P, 4 * omm * omm, Pm), fkNeg(S))))
    return A, B
def fkH(P): return 2 ** (P + P) // 4
def fkWs(P, x0, x1, K0):
    r = Z
    for k in range(K0 + 1):
        c = 2 ** P // (k + 1)
        r = fkAdd(r, fkAdd((c, c + 1, 0, 0), fkCm(0, -(4 * k + 1), fkW(P, x0, x1, 0, (4 * k + 1) ** 2 * fkH(P)))))
    return r
def fkPole(P, eL, eH, x0, x1): return fkCmI(P, eL, eH, fkW(P, x0, x1, 0, fkH(P)))
def fkOf(P, x): return (math.floor(x[0] * 2 ** P), math.ceil(x[1] * 2 ** P), math.floor(x[2] * 2 ** P), math.ceil(x[3] * 2 ** P))
def fkV(P, x0, s, sw): return (fkDn(P, x0 * s[0]), fkUp(P, x0 * s[1]), sw[0] + fkDn(P, x0 * s[2]), sw[1] + fkUp(P, x0 * s[3]))
def fkLn(c, lo, hi): return c * lo if c >= 0 else c * hi
def fkMLo(aL, aH, bL, bH): return fkLn(aL, bL, bH) + fkLn(bL, aL, aH) - aL * bL
def fkSlope(P, sF, w, a, c, b, v, cw, vw):
    return sF + w[2] * 2 ** P + fkMLo(cw[0], cw[1], a[2], a[3]) + fkMLo(a[0], a[1], c[2], c[3]) + fkMLo(vw[0], vw[1], b[2], b[3]) + fkMLo(b[0], b[1], v[2], v[3])
def fkLBc(P, h, c0, fL, sF, w, a, c, b, v, cw, vw):
    return c0 + fL + w[0] * 2 ** P + fkMLo(a[0], a[1], c[0], c[1]) + fkMLo(b[0], b[1], v[0], v[1]) + fkDn(P, fkLn(fkSlope(P, sF, w, a, c, b, v, cw, vw), 0, h))

class FP: pass   # eL eH c0 ep pr kL kH pa dl

def d2of(d, pa):
    d2 = copy.copy(d); d2.a = pa; return d2
def fkCq(d, g, B, xb, x0, x1):
    q = lambda m: F(m, 2 ** d.P)
    C0L, C0H, S0L, S0H = trig0(d, g, B, q(xb), q(x0))
    return psCq(d.a, q(x0), q(x1), C0L, C0H, S0L, S0H), psSq(d.a, q(x0), q(x1), C0L, C0H, S0L, S0H)
def fkZp(d, g, f, B2, xb, x0, x1):
    if not f.pr: return Z
    c2 = fkCq(d2of(d, f.pa), g, B2, xb, x0, x1)[0]
    return fkNeg(fkCmI(d.P, f.kL, f.kH, fkOf(d.P, c2)))
def fkDl(P, f, x1): return fkUp(P, f.kH * f.dl * x1) if f.pr else f.kH * 2 ** P
def fkLBI(d, g, f, Y, b, xb, x0, x1, parts=False):
    """b = (xe, B, B2, tb, m) with xe, tb, m ints"""
    P = d.P; xe, B, B2, tb, m = b
    cq, sq = fkCq(d, g, B, xb, x0, x1)
    c = fkOf(P, cq); s = fkOf(P, sq); h = x1 - x0
    v = fkV(P, x0, s, fkWh(P, s, h))
    E = fkPole(P, f.eL, f.eH, x0, x1)
    XA, XB = fkXs(P, x0, x1, d.L); YA, YB = fkYs(P, x0, x1, Y)
    W = fkAdd(fkWs(P, x0, x1, g.K0), fkZp(d, g, f, B2, xb, x0, x1))
    A = fkAdd(fkAdd(E, XA), YA); Bc = fkAdd(fkAdd(fkAdd(E, E), XB), YB)
    fL = tb * 2 ** P + fkDn(P, (x0 * x0 - xb * xb) * m); sF = (x0 + x0) * m
    lb = fkLBc(P, h, f.c0, fL, sF, W, A, c, Bc, v, fkWh(P, c, h), fkWh(P, v, h)) - fkDl(P, f, x1)
    if parts: return lb, fkSlope(P, sF, W, A, c, Bc, v, fkWh(P, c, h), fkWh(P, v, h))
    return lb
def fkChkI(d, g, f, Y, b, xb, x0, x1):
    P = d.P; q = lambda mm: F(mm, 2 ** P)
    if not (xb >= 0 and x0 >= xb and x1 >= x0 and b[0] >= x1): return False, None
    r = (d.a + d.a) * q(x0) - (d.a + d.a) * q(xb)
    if not (0 <= r and abs(r) <= g.MR and abs((d.a + d.a) * q(x1)) <= d.Mp): return False, None
    if f.pr:
        r2 = (f.pa + f.pa) * q(x0) - (f.pa + f.pa) * q(xb)
        if not (0 <= r2 and abs(r2) <= g.MR and abs((f.pa + f.pa) * q(x1)) <= d.Mp and abs((f.pa + f.pa + q(f.dl)) * q(x1)) <= d.Mp):
            return False, None
    lb = fkLBI(d, g, f, Y, b, xb, x0, x1)
    return lb >= f.ep, lb
def fkBlkData(d, g, f, xb, xe):
    """(xe, B, B2, tb, m) for a block [xb, xe] (ints), as checked by Cx.fkBlkOK."""
    P = d.P; q = lambda mm: F(mm, 2 ** P)
    assert pzBOK(d, q(xb))
    B = pzBlk(d, q(xb)); B2 = None
    if f.pr:
        d2 = d2of(d, f.pa); assert pzBOK(d2, q(xb)); B2 = pzBlk(d2, q(xb))
    tbq, ok = wtLB(d, q(xb) * q(xb), g.K0, d.K - g.K0); assert ok
    tb = math.floor(rdn(P, tbq) * 2 ** P)
    mq_ = psFm(P, q(xb), q(xe), g.K0, d.K - g.K0)
    m = math.floor(mq_ * 2 ** P)
    assert m >= 0
    return (xe, B, B2 if B2 is not None else B, tb, m)
