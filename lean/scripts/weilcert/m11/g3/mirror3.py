"""Exact mirror (Fractions) of the generation-3 checker CxPhiG3 (W964): oscillatory pairs, period-reduced block starts."""
import sys, math
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/fast')
from mirror2 import *   # F, rdn, rup, qinvS, invSucc, tm, cpStep, spStep, psy, WH, WL, encLo, encHi, pyLin, mulLo, mulHi, wsLB0, wtLB, D, G, tail, chk0 ...

qpiL2 = F(1570796326794896619, 10**18); qpiU2 = F(1570796326794896620, 10**18)
tpL = 4 * qpiL2; tpU = 4 * qpiU2
PRC = 80; KT = 48; MT = 7

def pyLinU(c, lo, hi): return -pyLin(-c, lo, hi)
def sgCos(y1, y2):
    cp = cpStep(PRC, y1, KT); e = tm(F(MT), KT)
    return (cp[1][0] - e - (y2 - y1), cp[1][1] + e + (y2 - y1))
def sgSin(y1, y2):
    sp = spStep(PRC, y1, KT); e = tm(F(MT), KT)
    return (sp[1][0] - e - (y2 - y1), sp[1][1] + e + (y2 - y1))
def pzKb(th):
    v = th / tpU
    return max(0, math.floor(v))
def pzY(th):
    k = pzKb(th)
    return rdn(64, th - k * tpU), rup(64, th - k * tpL)
def pzBOK(d, xb):
    y1, y2 = pzY((d.a + d.a) * xb)
    return 0 <= y1 and y1 <= y2 and y2 <= MT
def pzBlk(d, xb):
    y1, y2 = pzY((d.a + d.a) * xb)
    c = sgCos(y1, y2); s = sgSin(y1, y2)
    return (rdn(d.P, c[0]), rup(d.P, c[1]), rdn(d.P, s[0]), rup(d.P, s[1]))

def sqL(x0, x1, p):
    if p <= x0: return (x0 - p) ** 2
    if x1 <= p: return (x1 - p) ** 2
    return F(0)
def sqH(x0, x1, p):
    m = max(abs(x0 - p), abs(x1 - p)); return m * m
def WOK(P, sL, sH, py):
    wh = WH(P, sL, py); wl = WL(P, sH, py)
    return 1 <= wh * (sL + py * py) and wl * (sH + py * py) <= 1 and wl >= 0 and wh >= 0
def ABq(P, c, b, q4, l1, h1, l2, h2):
    Slo = l1 + l2; Shi = h1 + h2; Plo = rdn(P, l1 * l2); Phi = rup(P, h1 * h2)
    vlo = q4 * Plo - Shi; vhi = q4 * Phi - Slo
    return (pyLin(c * b, Slo, Shi), pyLinU(c * b, Slo, Shi), pyLin(c, vlo, vhi), pyLinU(c, vlo, vhi))
# a pair is (om, py, E, C, c)
def Ye(P, x0, x1, e):
    om, py, E, C, c = e
    return ABq(P, c, -py, 4 * om * om, WL(P, sqH(x0, x1, om), py), WH(P, sqL(x0, x1, om), py),
               WL(P, sqH(x0, x1, -om), py), WH(P, sqL(x0, x1, -om), py))
def YsE(P, x0, x1, Y):
    r = (F(0), F(0), F(0), F(0))
    for e in reversed(Y):
        t = Ye(P, x0, x1, e)
        r = (rdn(P, t[0] + r[0]), rup(P, t[1] + r[1]), rdn(P, t[2] + r[2]), rup(P, t[3] + r[3]))
    return r
def YsOK(P, x0, x1, Y):
    for (om, py, E, C, c) in Y:
        if not (WOK(P, sqL(x0, x1, om), sqH(x0, x1, om), py) and WOK(P, sqL(x0, x1, -om), sqH(x0, x1, -om), py)): return False
    return True
def poleOK(d, s2L, s2H):
    h = invSucc(1); wl = WL(d.P, s2H, h); wh = WH(d.P, s2L, h)
    return 1 <= wh * (s2L + h * h) and wl * (s2H + h * h) <= 1 and wl >= 0 and wh >= 0
def xsOK(d, s2L, s2H):
    for (py, E, Cc, c) in d.L:
        wl = WL(d.P, s2H, py); wh = WH(d.P, s2L, py)
        if not ((invSucc(0) <= F((E + 1) ** 2) * py * py) and 1 <= wh * (s2L + py * py) and wl * (s2H + py * py) <= 1 and wl >= 0 and wh >= 0):
            return False
    return True
def oldAB(d, s2L, s2H):
    h = invSucc(1); wl = WL(d.P, s2H, h); wh = WH(d.P, s2L, h)
    xal = F(0); xah = F(0); xbl = F(0); xbh = F(0)
    for (py, E, Cc, c) in d.L:
        wlj = WL(d.P, s2H, py); whj = WH(d.P, s2L, py)
        xal += pyLin(c * -py, wlj, whj); xah += -pyLin(-(c * -py), wlj, whj)
        xbl += pyLin(-c, wlj, whj); xbh += -pyLin(c, wlj, whj)
    pl = mulLo(d.eL, d.eH, wl, wh); ph = mulHi(d.eL, d.eH, wl, wh)
    return rdn(d.P, pl + xal), rup(d.P, ph + xah), rdn(d.P, 2 * pl + xbl), rup(d.P, 2 * ph + xbh)
def pzOK(d, Y, K0, s2L, s2H, x0, x1):
    w, o2 = wsLB0(d, s2L, K0)
    return poleOK(d, s2L, s2H) and o2 and xsOK(d, s2L, s2H) and YsOK(d.P, x0, x1, Y)
def pzLB(d, Y, K0, s2L, s2H, x0, x1, tb, CL, CH, UL, UH):
    YE = YsE(d.P, x0, x1, Y)
    Alo, Ahi, Blo, Bhi = oldAB(d, s2L, s2H)
    w, _ = wsLB0(d, s2L, K0)
    return (d.c0L + (w + tb)) + (mulLo(rdn(d.P, Alo + YE[0]), rup(d.P, Ahi + YE[1]), CL, CH) +
                                mulLo(rdn(d.P, Blo + YE[2]), rup(d.P, Bhi + YE[3]), UL, UH))
def chkI3(d, g, Y, B, xb, tb, x0, x1):
    cbL, cbH, sbL, sbH = B
    r = (d.a + d.a) * x0 - (d.a + d.a) * xb
    if not (0 <= xb and xb <= x0 and x0 <= x1 and 0 <= r and abs(r) <= g.MR and abs((d.a + d.a) * x1) <= d.Mp and abs((d.a + d.a) * x0) <= d.Mp):
        return False, None
    cr = cpStep(d.P, r, g.NR); sr = spStep(d.P, r, g.NR)
    crL, crH, srL, srH = cr[1][0] - g.eR, cr[1][1] + g.eR, sr[1][0] - g.eR, sr[1][1] + g.eR
    C0L = mulLo(cbL, cbH, crL, crH) - mulHi(sbL, sbH, srL, srH)
    C0H = mulHi(cbL, cbH, crL, crH) - mulLo(sbL, sbH, srL, srH)
    S0L = mulLo(sbL, sbH, crL, crH) + mulLo(cbL, cbH, srL, srH)
    S0H = mulHi(sbL, sbH, crL, crH) + mulHi(cbL, cbH, srL, srH)
    rad = (d.a + d.a) * (x1 - x0)
    CL, CH, SL, SH = C0L - rad, C0H + rad, S0L - rad, S0H + rad
    UL = encLo(x0, x1, SL); UH = encHi(x0, x1, SH)
    if not pzOK(d, Y, g.K0, x0 * x0, x1 * x1, x0, x1): return False, None
    lb = pzLB(d, Y, g.K0, x0 * x0, x1 * x1, x0, x1, tb, CL, CH, UL, UH)
    return d.eps <= lb, lb
def chkB3(d, g, Y, k, x, xs):
    if not (0 <= x and pzBOK(d, x)): return False, None
    tb, ok = wtLB(d, x * x, g.K0, d.K - g.K0)
    if not ok: return False, None
    B = pzBlk(d, x); dl = invSucc(k) + invSucc(k); pts = [x] + xs; m = None
    for i in range(len(pts) - 1):
        o, lb = chkI3(d, g, Y, B, x, tb, pts[i], pts[i + 1] + dl)
        if not o: return False, (i, lb)
        m = lb if m is None else min(m, lb)
    return True, m
def chk03(d, Y, k):
    dl = invSucc(k) + invSucc(k)
    if not abs((d.a + d.a) * dl) <= d.Mp: return False, None
    if not pzOK(d, Y, d.K, F(0), dl * dl, -dl, dl): return False, None
    lb = pzLB(d, Y, d.K, F(0), dl * dl, -dl, dl, F(0), 1 - (d.a + d.a) * dl, F(1), -dl, dl)
    return d.eps <= lb, lb
def Rk(P, T, px, py): return rup(P, (-py + (T - px)) * qinvS((T - px) ** 2 + py * py))
def RkOK(P, T, px, py):
    R = Rk(P, T, px, py)
    return 0 <= T - px and (-py + (T - px)) <= R * ((T - px) ** 2 + py * py) and 1 <= R * 2 * (T - px) and R >= 0
def YT(P, T, Y):
    r = F(0)
    for (om, py, E, C, c) in reversed(Y):
        r = rdn(P, -(abs(c) * (Rk(P, T, om, py) + Rk(P, T, -om, py))) + r)
    return r
def tail3(d, Y, T):
    for (om, py, E, C, c) in Y:
        if not (RkOK(d.P, T, om, py) and RkOK(d.P, T, -om, py)): return False, None
    yt = YT(d.P, T, Y)
    e0 = d.eps; d.eps = e0 - yt
    o, lb = tail(d, T)
    d.eps = e0
    return o, (lb + yt if lb is not None else None)
