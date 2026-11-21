"""Exact mirror (Fractions) of the slope checker CxPhiSlope (W965)."""
import sys
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror3 import *

def psWq(P, x0, x1, p, py):
    w0L = WL(P, sqH(x0, x0, p), py); w0H = WH(P, sqL(x0, x0, p), py)
    qL = rdn(P, w0L * WL(P, sqH(x0, x1, p), py)); qH = rup(P, w0H * WH(P, sqL(x0, x1, p), py))
    gL = x0 + (x0 - (p + p)); gH = x1 + (x0 - (p + p))
    return (w0L, w0H, rdn(P, -mulHi(qL, qH, gL, gH)), rup(P, -mulLo(qL, qH, gL, gH)))
def psWok(P, x0, x1, p, py):
    return WOK(P, sqL(x0, x0, p), sqH(x0, x0, p), py) and WOK(P, sqL(x0, x1, p), sqH(x0, x1, p), py)
def psAdd(P, x, y): return (rdn(P, x[0] + y[0]), rup(P, x[1] + y[1]), rdn(P, x[2] + y[2]), rup(P, x[3] + y[3]))
def psCmul(c, x): return (pyLin(c, x[0], x[1]), pyLinU(c, x[0], x[1]), pyLin(c, x[2], x[3]), pyLinU(c, x[2], x[3]))
def psCmulI(P, eL, eH, x):
    return (rdn(P, mulLo(eL, eH, x[0], x[1])), rup(P, mulHi(eL, eH, x[0], x[1])), rdn(P, mulLo(eL, eH, x[2], x[3])), rup(P, mulHi(eL, eH, x[2], x[3])))
def psNeg(x): return (-x[1], -x[0], -x[3], -x[2])
def psConst(c, x): return (c + x[0], c + x[1], x[2], x[3])
def psWh(x, h): return (x[0] + pyLin(x[2], 0, h), x[1] + pyLinU(x[3], 0, h))
def psMul(P, x, y, yw):
    return (rdn(P, mulLo(x[0], x[1], y[0], y[1])), rup(P, mulHi(x[0], x[1], y[0], y[1])),
            rdn(P, mulLo(yw[0], yw[1], x[2], x[3]) + mulLo(x[0], x[1], y[2], y[3])),
            rup(P, mulHi(yw[0], yw[1], x[2], x[3]) + mulHi(x[0], x[1], y[2], y[3])))
Z = (F(0), F(0), F(0), F(0))
def psXs(P, x0, x1, L):
    r = (Z, Z)
    for (py, E, Cc, c) in reversed(L):
        w = psWq(P, x0, x1, F(0), py)
        r = (psAdd(P, psCmul(c * -py, w), r[0]), psAdd(P, psCmul(-c, w), r[1]))
    return r
def psXsOK(P, x0, x1, L):
    return all(invSucc(0) <= F((E + 1) ** 2) * py * py and psWok(P, x0, x1, F(0), py) for (py, E, Cc, c) in L)
def psYs(P, x0, x1, Y):
    r = (Z, Z)
    for (om, py, E, C, c) in reversed(Y):
        w1 = psWq(P, x0, x1, om, py); w2 = psWq(P, x0, x1, -om, py)
        S = psAdd(P, w1, w2); Pm = psMul(P, w1, w2, psWh(w2, x1 - x0))
        r = (psAdd(P, psCmul(c * -py, S), r[0]), psAdd(P, psCmul(c, psAdd(P, psCmul(4 * om * om, Pm), psNeg(S))), r[1]))
    return r
def psYsOK(P, x0, x1, Y):
    return all(psWok(P, x0, x1, om, py) and psWok(P, x0, x1, -om, py) for (om, py, E, C, c) in Y)
def psWs(P, x0, x1, K):
    r = psConst(F(1), psCmul(-(F(0) + 1), psWq(P, x0, x1, F(0), psy(0))))
    for k in range(1, K + 1):
        r = psAdd(P, r, psConst(invSucc(k), psCmul(-(F(4 * k) + 1), psWq(P, x0, x1, F(0), psy(k)))))
    return r
def psWsOK(P, x0, x1, K): return all(psWok(P, x0, x1, F(0), psy(k)) for k in range(K + 1))
def psCq(a, x0, x1, CL, CH, SL, SH):
    rho = (a + a) * (x1 - x0)
    return (CL, CH, (a + a) * (-SH - rho / 2), (a + a) * (-SL + rho / 2))
def psSq(a, x0, x1, CL, CH, SL, SH):
    rho = (a + a) * (x1 - x0)
    return (SL, SH, (a + a) * (CL - rho / 2), (a + a) * (CH + rho / 2))
def psVq(x0, s, sw): return (x0 * s[0], x0 * s[1], sw[0] + x0 * s[2], sw[1] + x0 * s[3])
def psSlope(sF, w, a, c, b, v, cw, vw):
    return sF + w[2] + mulLo(cw[0], cw[1], a[2], a[3]) + mulLo(a[0], a[1], c[2], c[3]) + mulLo(vw[0], vw[1], b[2], b[3]) + mulLo(b[0], b[1], v[2], v[3])
def psLBc(h, c0L, fL, sF, w, a, c, b, v, cw, vw):
    return c0L + fL + w[0] + mulLo(a[0], a[1], c[0], c[1]) + mulLo(b[0], b[1], v[0], v[1]) + pyLin(psSlope(sF, w, a, c, b, v, cw, vw), 0, h)
def trig0(d, g, B, xb, x0):
    cbL, cbH, sbL, sbH = B
    r = (d.a + d.a) * x0 - (d.a + d.a) * xb
    cr = cpStep(d.P, r, g.NR); sr = spStep(d.P, r, g.NR)
    crL, crH, srL, srH = cr[1][0] - g.eR, cr[1][1] + g.eR, sr[1][0] - g.eR, sr[1][1] + g.eR
    C0L = mulLo(cbL, cbH, crL, crH) - mulHi(sbL, sbH, srL, srH)
    C0H = mulHi(cbL, cbH, crL, crH) - mulLo(sbL, sbH, srL, srH)
    S0L = mulLo(sbL, sbH, crL, crH) + mulLo(cbL, cbH, srL, srH)
    S0H = mulHi(sbL, sbH, crL, crH) + mulHi(cbL, cbH, srL, srH)
    return rdn(d.P, C0L), rup(d.P, C0H), rdn(d.P, S0L), rup(d.P, S0H)
def psLBI(d, g, Y, B, xb, tb, m, x0, x1, parts=False):
    C0L, C0H, S0L, S0H = trig0(d, g, B, xb, x0)
    h = x1 - x0
    c = psCq(d.a, x0, x1, C0L, C0H, S0L, S0H); s = psSq(d.a, x0, x1, C0L, C0H, S0L, S0H)
    sw = psWh(s, h); E = psCmulI(d.P, d.eL, d.eH, psWq(d.P, x0, x1, F(0), invSucc(1)))
    X = psXs(d.P, x0, x1, d.L); Ys = psYs(d.P, x0, x1, Y)
    v = psVq(x0, s, sw)
    W = psWs(d.P, x0, x1, g.K0)
    A = psAdd(d.P, psAdd(d.P, E, X[0]), Ys[0]); Bq = psAdd(d.P, psAdd(d.P, psCmul(F(2), E), X[1]), Ys[1])
    fL = tb + (x0 * x0 - xb * xb) * m; sF = (x0 + x0) * m
    lb = psLBc(h, d.c0L, fL, sF, W, A, c, Bq, v, psWh(c, h), psWh(v, h))
    if parts: return lb, psSlope(sF, W, A, c, Bq, v, psWh(c, h), psWh(v, h))
    return lb
def psChkI(d, g, Y, B, xb, xe, tb, m, x0, x1):
    r = (d.a + d.a) * x0 - (d.a + d.a) * xb
    if not (0 <= xb and xb <= x0 and x0 <= x1 and x1 <= xe and 0 <= r and abs(r) <= g.MR and abs((d.a + d.a) * x1) <= d.Mp and abs((d.a + d.a) * x0) <= d.Mp):
        return False, None
    if not all(invSucc(0) <= F((E + 1) ** 2) * py * py for (py, E, Cc, c) in d.L):
        return False, None
    lb = psLBI(d, g, Y, B, xb, tb, m, x0, x1)
    return d.eps <= lb, lb
def psFm(P, xb, xe, K0, n):
    t = F(0)
    for j in range(n):
        k = K0 + j + 1
        t = rdn(P, t + rdn(P, (F(4 * k) + 1) * (WL(P, xb * xb, psy(k)) * WL(P, xe * xe, psy(k)))))
    return t
def psFmOK(P, xb, xe, K0, n):
    for j in range(n):
        k = K0 + j + 1; c2 = psy(k) ** 2
        a = WL(P, xb * xb, psy(k)); b = WL(P, xe * xe, psy(k))
        if not (a * (xb * xb + c2) <= 1 and a >= 0 and b * (xe * xe + c2) <= 1 and b >= 0): return False
    return True
def psBlkData(d, g, x, xe):
    """block data (xe, B, tb, m) as in Cx.psBlkOK: tb rounded down, m = psFm at the literal x_e."""
    tb, ok = wtLB(d, x * x, g.K0, d.K - g.K0)
    return xe, pzBlk(d, x), rdn(d.P, tb), psFm(d.P, x, xe, g.K0, d.K - g.K0)
def psChunksChk(d, g, Y, k, x, blk, cs):
    xe, B, tb, m = blk
    if not (0 <= x and pzBOK(d, x) and m >= 0): return False, None
    st = x; mn = None; dl = invSucc(k) + invSucc(k)
    for c in cs:
        pts = [st] + c
        for i in range(len(pts) - 1):
            o, lb = psChkI(d, g, Y, B, x, xe, tb, m, pts[i], pts[i + 1] + dl)
            if not o: return False, (pts[i], lb)
            mn = lb if mn is None else min(mn, lb)
        st = c[-1]
    return True, mn
