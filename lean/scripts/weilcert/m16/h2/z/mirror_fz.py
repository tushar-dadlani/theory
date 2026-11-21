"""Exact mirror of the odd/mean-zero channel of Cx.CxOddFk (W1144) on top of mirror_f (generation 4, W980)."""
import sys, math, copy
sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g4'); sys.path.insert(0, '/home/dev/pureport/port308/weil/m11/g3')
from mirror_f import *
OCB = 12          # Cx.ocB = 2*(1*Cbd 1 + 2), Cbd 1 = 4
class OZ: pass    # c u0 u1 mw s0 Tt
def fzA(a, c): return -(a + a) * c
def fzB(a, c): return c * (a + a) ** 3 * invSucc(5)
def fzR(a, c, x1): return abs(c * (a + a)) * OCB * ((a + a) * x1) ** 4
def fzNear(a, c, x0, x1):
    v = fzA(a, c) + fzB(a, c) * x0 * x0 - fzR(a, c, x1); B = fzB(a, c)
    if B >= 0: return (v, v, B * (x0 + x0), B * (x0 + x1))
    return (v, v, B * (x0 + x1), B * (x0 + x0))
def fzZs(d, O, x0, x1):
    P = d.P; q = lambda m: F(m, 2 ** P)
    if O.u0 - x1 >= 0: return fkOf(P, fzNear(d.a, q(O.c), q(x0), q(x1)))
    return Z
def fzBx(d, O, x0, x1):
    if O.u0 - x1 >= 0: return Z
    return fkCm(d.P, -O.c, fkW(d.P, x0, x1, 0, 0))
def fkLBIZ(d, g, f, O, Y, b, xb, x0, x1):
    P = d.P; xe, B, B2, tb, m = b
    cq, sq = fkCq(d, g, B, xb, x0, x1)
    c = fkOf(P, cq); s = fkOf(P, sq); h = x1 - x0
    v = fkV(P, x0, s, fkWh(P, s, h))
    E = fkPole(P, f.eL, f.eH, x0, x1)
    XA, XB = fkXs(P, x0, x1, d.L); YA, YB = fkYs(P, x0, x1, Y)
    W = fkAdd(fkAdd(fkWs(P, x0, x1, g.K0), fkZp(d, g, f, B2, xb, x0, x1)), fzZs(d, O, x0, x1))
    A = fkAdd(fkAdd(E, XA), YA); Bc = fkAdd(fkAdd(fkAdd(fkAdd(E, E), XB), YB), fzBx(d, O, x0, x1))
    fL = tb * 2 ** P + fkDn(P, (x0 * x0 - xb * xb) * m); sF = (x0 + x0) * m
    return fkLBc(P, h, f.c0, fL, sF, W, A, c, Bc, v, fkWh(P, c, h), fkWh(P, v, h)) - fkDl(P, f, x1)
def fkChkIZ(d, g, f, O, Y, b, xb, x0, x1):
    P = d.P; q = lambda mm: F(mm, 2 ** P)
    if not (xb >= 0 and x0 >= xb and x1 >= x0 and b[0] >= x1): return False, None
    r = (d.a + d.a) * q(x0) - (d.a + d.a) * q(xb)
    if not (0 <= r and abs(r) <= g.MR and abs((d.a + d.a) * q(x1)) <= d.Mp): return False, None
    if f.pr:
        r2 = (f.pa + f.pa) * q(x0) - (f.pa + f.pa) * q(xb)
        if not (0 <= r2 and abs(r2) <= g.MR and abs((f.pa + f.pa) * q(x1)) <= d.Mp and abs((f.pa + f.pa + q(f.dl)) * q(x1)) <= d.Mp):
            return False, None
    if not (O.u0 - x1 >= 0 or x0 - O.u1 >= 0): return False, None
    lb = fkLBIZ(d, g, f, O, Y, b, xb, x0, x1)
    return lb >= f.ep, lb
def fzOK(d, O):
    q = lambda mm: F(mm, 2 ** d.P)
    return O.u1 - 1 >= 0 and (d.a + d.a) * q(O.u0) <= 1 and 1 <= O.mw * q(O.u1)
def pxDel(k): return invSucc(k) + invSucc(k)
def fzMin(a, c, dd): return 0 if fzB(a, c) >= 0 else fzB(a, c) * dd * dd
def fzS0(d, O, k):
    c = F(O.c, 2 ** d.P); dd = pxDel(k)
    return fzA(d.a, c) + fzMin(d.a, c, dd) - fzR(d.a, c, dd)
def fzS0OK(d, O, k):
    return (d.a + d.a) * pxDel(k) <= 1 and O.s0 <= fzS0(d, O, k)
