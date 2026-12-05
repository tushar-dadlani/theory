r"""C3: high-precision check of every intermediate identity of the recommended ID4 proof (route gamma) and
of the identities it rests on (docs/c3_scoping.md sec. 1-2).  Pure Python, decimal, 60 digits.

Notation (mpc.py): th_k(x) = theta_k(x | q = e^{-pi}), thq_k = theta_k(. | q^2), Z1 = th1'/th1,
P = (th3/th1)^2, X(z) = P(pi z), Hs = split series (C2's closed form), Hth = pi Z1(pi z) + 2 pi i Im z,
z2 = 1/(2+2i), v0 = (1+i)/2, h = Hs(z2), varpi = 2h/(1+i), d = X'(z2) = pi P'(pi z2), x0 = X(z2).

 A  theta side (series identities, Z^2-shear template)
    A1 P3  th3(x) th3(y) = thq3(x+y) thq3(x-y) + thq2(x+y) thq2(x-y)
    A2 P1  th1(x) th1(y) = thq3(x+y) thq2(x-y) - thq2(x+y) thq3(x-y)
    A3 T1  th3(0)^2 th1(a+b) th1(a-b) = th1(a)^2 th3(b)^2 - th3(a)^2 th1(b)^2           (ring algebra from A1, A2)
    A4 dT1 [Z1(a+b) + Z1(a-b) - 2 Z1(a)] (P(a) - P(b)) = P'(a)                          (d/da of A3)
    A5 W   Z1'(x) = th3''(0)/th3(0) - (th1'(0)/th3(0))^2 P(x)                          (d^2/db^2 of A3 at b = 0)
    A6     quasi-periodicity / half-period shifts (single-series reindexing)
    A7 HP  X(z) X(z+v0) = -1
 B  H side (split series; lattice reindexing)
    B1 independence of the split parameter c;  B2 periodicity, oddness, CM, conjugation
    B3 (1+i)-distribution, exact at fixed c with c -> c/2;  B4 2-D Gaussian Poisson at a real shift
    B5 zeta_H = Hs + pi conj(z) is holomorphic (difference quotients along 1 and i agree)
 C  the link Hs = Hth;  kappa: th3''(0)/th3(0) = -1/pi;  wp := -zeta_H' = varpi_th^2 X, varpi_th = pi th1'(0)/th3(0)
 D  ID2 X(iz) = -X(z);  ID3 X((1+i)z) 2i X(z) = X(z)^2 - 1;  DUP X(2z) 4X(X^2-1) = (X^2+1)^2
 E  ID4 chain: S(w) := H(z2+w) + H(z2-w);  (S(w) - 2h)(x0 - X(w)) = d;  S(v0) = -2h;  S(1/2) = 2ih;
    eps := X(1/2), eps^2 = 1 (ID3 at z = 1/2), eps = 1;  x0 = i eps;  d = -4 i eps h;
    ORB(w) = S(w) + S(iw) = 4h (X^2-1)/(X^2+1);  ID4: ORB/varpi = 2(1+i)(X^2-1)/(X^2+1)
 F  ID4 at p-torsion points w in (1/p)Z[i] (the points C5 uses)

usage: python3 c3_id4.py [NPTS] [P ...]       (defaults: 6 random points; p = 5 13 17, 8 points each)
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpc import *

NPTS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
PS = [int(a) for a in sys.argv[2:]] or [5, 13, 17]
QQ = Q * Q
def thq(k, x, d=0): return th(k, x, d, nome=QQ)

worst = [99.0]
def rep(name, errs):
    m = min(errs); worst[0] = min(worst[0], m)
    print('  %-74s min digits %5.1f' % (name, m))

def rel(a, b):
    a = C.of(a); b = C.of(b); return digits(abs(a - b), max(abs(a), abs(b)))

random.seed(11)
pts = [rnd() for _ in range(NPTS)]
ptsx = [PI * z for z in pts]
th30, th1d0, th3dd0 = th(3, 0), th(1, 0, 1), th(3, 0, 2)

print('A  theta side')
rep('A1 P3 product formula', [rel(th(3, x) * th(3, y), thq(3, x + y) * thq(3, x - y) + thq(2, x + y) * thq(2, x - y))
                              for x, y in zip(ptsx, ptsx[1:] + ptsx[:1])])
rep('A2 P1 product formula', [rel(th(1, x) * th(1, y), thq(3, x + y) * thq(2, x - y) - thq(2, x + y) * thq(3, x - y))
                              for x, y in zip(ptsx, ptsx[1:] + ptsx[:1])])
def T1(a, b): return th30 ** 2 * th(1, a + b) * th(1, a - b), th(1, a) ** 2 * th(3, b) ** 2 - th(3, a) ** 2 * th(1, b) ** 2
rep('A3 T1  th3(0)^2 th1(a+b)th1(a-b) = th1(a)^2 th3(b)^2 - th3(a)^2 th1(b)^2',
    [rel(*T1(a, b)) for a, b in zip(ptsx, ptsx[2:] + ptsx[:2])])
def Pd(x):  # P'(x) = 2 th3 (th3' th1 - th3 th1')/th1^3
    t1, t3 = th(1, x), th(3, x); return 2 * t3 * (th(3, x, 1) * t1 - t3 * th(1, x, 1)) / t1 ** 3
def dT1(a, b): return (Z1(a + b) + Z1(a - b) - 2 * Z1(a)) * (Pfun(a) - Pfun(b)), Pd(a)
rep('A4 d/da T1: [Z1(a+b)+Z1(a-b)-2Z1(a)](P(a)-P(b)) = P\'(a)  (random a, b)',
    [rel(*dT1(a, b)) for a, b in zip(ptsx, ptsx[3:] + ptsx[:3])])
rep('A4 same at a = pi z2 (the case used for ID4)', [rel(*dT1(PI * z2, b)) for b in ptsx])
def Z1d(x): t = th(1, x); return (th(1, x, 2) * t - th(1, x, 1) ** 2) / t ** 2
rep('A5 Wronskian Z1\' = th3\'\'(0)/th3(0) - (th1\'(0)/th3(0))^2 P',
    [rel(Z1d(x), th3dd0 / th30 - (th1d0 / th30) ** 2 * Pfun(x)) for x in ptsx])
qm4 = (PI / 4).exp()  # q^{-1/4}
tau_half = C(PI / 2, PI / 2)  # (pi + pi tau)/2
sh = []
for x in ptsx:
    sh += [rel(th(1, x + PI / 2), th(2, x)), rel(th(3, x + PI / 2), th(4, x)),
           rel(th(1, x + tau_half), qm4 * cexp(-I * x) * th(3, x)),
           rel(th(3, x + tau_half), I * qm4 * cexp(-I * x) * th(1, x)),
           rel(th(1, x + C(0, PI)), -(PI.exp()) * cexp(-2 * I * x) * th(1, x)),
           rel(th(1, x + PI), -th(1, x))]
rep('A6 shifts th1(x+pi/2)=th2, th3(x+pi/2)=th4, th1/th3(x+(pi+pi tau)/2), th1(x+pi tau), th1(x+pi)', sh)
rep('A7 half-period law X(z) X(z+v0) = -1', [rel(X(z) * X(z + v0), -1) for z in pts])

print('B  H side (split series)')
Hv = [Hs(z) for z in pts]
rep('B1 Hs(z; c=1) = Hs(z; c=2) = Hs(z; c=1/2)', [min(rel(Hs(z, 2), h0), rel(Hs(z, D('0.5')), h0)) for z, h0 in zip(pts[:3], Hv)])
b2 = []
for z, h0 in zip(pts, Hv):
    b2 += [rel(Hs(z + 1), h0), rel(Hs(z + I), h0), rel(Hs(-z), -h0), rel(Hs(I * z), -I * h0), rel(Hs(z.conj()), h0.conj())]
rep('B2 periodicity (1, i), oddness, CM H(iz) = -iH(z), H(conj z) = conj H(z)', b2)
one_i = C(1, 1)
rep('B3 (1+i)-distribution H(z) + H(z+v0) = (1+i) H((1+i)z)', [rel(h0 + Hs(z + v0), one_i * Hs(one_i * z)) for z, h0 in zip(pts, Hv)])
rep('B3 at fixed c: Hs_c(z) + Hs_c(z+v0) = (1+i) Hs_{c/2}((1+i)z)  [c = 3, termwise exact]',
    [rel(Hs(z, 3) + Hs(z + v0, 3), one_i * Hs(one_i * z, D('1.5'))) for z in pts[:3]])
def gpois(z, R=9):
    a = sum((C((-PI * (z + C(m, n)).abs2()).exp()) for m in range(-R, R + 1) for n in range(-R, R + 1)), C(0))
    b = sum((C((-PI * (k * k + l * l)).exp()) * e(k * z.re + l * z.im) for k in range(-R, R + 1) for l in range(-R, R + 1)), C(0))
    return a, b
rep('B4 sum_g e^{-pi|z+g|^2} = sum_l e^{-pi|l|^2} e(<l,z>)  (real shift)', [rel(*gpois(z)) for z in pts])
eps_h = D(10) ** -25
def zeta(z): return Hs(z) + PI * z.conj()
cr = []
for z in pts[:3]:
    a = (zeta(z + eps_h) - zeta(z)) / eps_h; b = (zeta(z + I * eps_h) - zeta(z)) / (I * eps_h)
    cr.append(rel(a, b))
rep('B5 zeta_H holomorphic: difference quotients along 1 and i, h = 1e-25 (expect ~25)', cr)

print('C  link')
rep('C1 Hs(z) = pi Z1(pi z) + 2 pi i Im z', [rel(h0, Hth(z)) for z, h0 in zip(pts, Hv)])
rep('C2 kappa: th3\'\'(0)/th3(0) = -1/pi', [rel(th3dd0 / th30, -1 / PI)])
vpt = PI * th1d0 / th30
def wp(z): return -(PI ** 2) * Z1d(PI * z) - PI      # -zeta_H' through the link
rep('C3 wp := -zeta_H\' = varpi_th^2 X(z), varpi_th = pi th1\'(0)/th3(0)', [rel(wp(z), vpt ** 2 * X(z)) for z in pts])

print('D  ID2, ID3, DUP')
rep('D1 ID2  X(iz) = -X(z)', [rel(X(I * z), -X(z)) for z in pts])
rep('D2 ID3  X((1+i)z) 2i X(z) = X(z)^2 - 1', [rel(X(one_i * z) * 2 * I * X(z), X(z) ** 2 - 1) for z in pts])
rep('D3      X(z) + X(z+v0) = 2i X((1+i)z)', [rel(X(z) + X(z + v0), 2 * I * X(one_i * z)) for z in pts])
rep('D4 DUP  X(2z) 4X(X^2-1) = (X^2+1)^2', [rel(X(2 * z) * 4 * X(z) * (X(z) ** 2 - 1), (X(z) ** 2 + 1) ** 2) for z in pts])

print('E  ID4 chain (route gamma)')
h = Hs(z2); vp = 2 * h / one_i
x0 = X(z2); d = PI * Pd(PI * z2); eps = X(HALF)
def S(w): return Hs(z2 + w) + Hs(z2 - w)
rep('E1 S(w) - 2h = pi[Z1(a+b)+Z1(a-b)-2Z1(a)], a = pi z2, b = pi w  (link)',
    [rel(S(w) - 2 * h, PI * (Z1(PI * (z2 + w)) + Z1(PI * (z2 - w)) - 2 * Z1(PI * z2))) for w in pts[:3]])
rep('E2 (S(w) - 2h)(x0 - X(w)) = d', [rel((S(w) - 2 * h) * (x0 - X(w)), d) for w in pts])
rep('E3 S(v0) = -2h  (lattice symmetry)', [rel(S(v0), -2 * h)])
rep('E4 S(1/2) = 2ih  (lattice symmetry: z2 + 1/2 = -i z2 mod L, CM)', [rel(S(HALF), 2 * I * h)])
rep('E5 X(v0) = 0  (|X(v0)| digits)', [digits(abs(X(v0 + C(D(10) ** -40, 0))))])
rep('E6 eps = X(1/2) = th4(0)^2/th2(0)^2 = 1;  eps^2 = 1 is ID3 at z = 1/2', [rel(eps, 1), rel(th(4, 0) ** 2 / th(2, 0) ** 2, 1)])
rep('E7 x0 = X(z2) = i eps  (from E2 at w = v0, 1/2)', [rel(x0, I * eps)])
rep('E8 d = X\'(z2) = -4 i eps h  (from E2 at w = v0)', [rel(d, -4 * I * eps * h)])
rep('E9 ORB(w) = S(w) + S(iw) = 4h + 2 d x0/(x0^2 - X^2)', [rel(S(w) + S(I * w), 4 * h + 2 * d * x0 / (x0 ** 2 - X(w) ** 2)) for w in pts])
def orb(w): return sum((Hs(z2 + zt * w) for zt in (C(1), I, C(-1), -I)), C(0))
def rhs(w): x = X(w); return 2 * one_i * (x * x - 1) / (x * x + 1)
rep('E10 ID4  sum_{zeta in mu4} H(z2 + zeta w)/varpi = 2(1+i)(X^2-1)/(X^2+1)', [rel(orb(w) / vp, rhs(w)) for w in pts])
rep('E11 varpi real (|Im varpi| digits) and h in (1+i)R', [digits(abs(vp.im)), digits(abs(h.re - h.im))])
rep('E12 (not needed) varpi = varpi_th = pi th1\'(0)/th3(0);  d = 2(1-i) varpi', [rel(vp, vpt), rel(d, 2 * C(1, -1) * vp)])
print('     h = %s, varpi = %s' % (h, vp))

print('F  ID4 at p-torsion points w = (a+bi)/p')
for p in PS:
    random.seed(p)
    ws = []
    while len(ws) < 8:
        a, b = random.randrange(p), random.randrange(p)
        if (a, b) != (0, 0): ws.append(C(D(a) / p, D(b) / p))
    rep('F  p = %d (8 points)' % p, [rel(orb(w) / vp, rhs(w)) for w in ws])

print('worst over all checks: %.1f digits (working precision %d)' % (worst[0], PREC))
