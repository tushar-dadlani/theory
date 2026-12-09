"""Check T1aAgg at p (default 19) with the exact Lean data: lam = lamX(-27p^2) (dumped from Lean),
c = thetaG(chiX(-27p^2)) = 2 a_n, K = 3, Q = 3p, scale scC p (ell = log Q + 1/2 log(3/32)).
  3 pi Lam_theta(1) =?= sqrt3 * sum_{a,b<3p} Re lam(a,b) * Re E(z_ab),  z_ab = (abar + bbar w)/Q (Lean repZ).
Input: a log made by `lake env lean` on a file with (E = -27 p^2, k = (E - 1)/4, Q = 3p)
    import TDLean.Millennium.BSDAdelChi1
    import TDLean.Millennium.BSDSeries
    open TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS.AD
    #eval IO.println <| String.intercalate "\n" <| (List.range Q).flatMap fun a => (List.range Q).map fun b =>
      let v := lamX E ⟨(a : ℤ), (b : ℤ)⟩; s!"LAM {a} {b} {v.re} {v.im}"
    #eval IO.println <| String.intercalate "\n" <| (List.range 61).map fun n =>
      s!"AN {n} {CF.aN (SX.WXc k) n} {SX.thetaG (SX.chiX E) n}"
usage: python3 -I rvz_cube_inst.py LOG p        (p = 19: both sides O(1e-13); p = 73: 4329.2098564061925 both)
(lean/TDLean/Millennium/BSDRVZT1.lean, t1a_cube / t1a_E19)."""
import sys, os, cmath
from math import pi, sqrt, exp, fsum
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cubesum"))
from cslib import an_list
S3 = sqrt(3)
log = sys.argv[1]
lam, an_l, th_l = {}, {}, {}
for line in open(log):
    t = line.split()
    if t and t[0] == "LAM":
        lam[(int(t[1]), int(t[2]))] = (int(t[3]), int(t[4]))
    elif t and t[0] == "AN":
        an_l[int(t[1])] = int(t[2]); th_l[int(t[1])] = int(t[3])
p = int(sys.argv[2]); Q = 3 * p
N = 27 * p * p
ell = 0.5 * __import__("math").log(N / 32)
assert abs(ell - (__import__("math").log(Q) + 0.5 * __import__("math").log(3 / 32))) < 1e-14
M = 3000
an = an_list(p, M)
assert all(an[n] == an_l[n] for n in range(1, 61)), "cslib a_n != Lean aN"
assert all(th_l[n] == 2 * an_l[n] for n in range(1, 61)) and th_l[0] == 0
c = 2 * pi / sqrt(N)
lamA = 2 * fsum(an[n] / (c * n) * exp(-c * n) for n in range(1, M + 1) if an[n])
lamT = 2 * lamA
# check circ: sum_{Nz=m} Re lam(z) Tr z = 3 thetaG(m)
def lamz(x, y):
    return lam[(x % Q, y % Q)]
ok = True
for m in range(0, 61):
    r = int(2 * sqrt(m)) + 2
    s = sum(lamz(x, y)[0] * (2 * x - y) for x in range(-r, r + 1) for y in range(-r, r + 1) if x * x - x * y + y * y == m)
    ok = ok and s == 3 * th_l[m]
print("circ m (Re lam * Tr) = 3 thetaG m, m <= 60:", ok)
def rep(a):
    return a if 2 * a <= Q else a - Q
qW = cmath.exp(2j * pi * complex(-0.5, S3 / 2))
def Ecal(z, M=60):
    s = pi * cmath.cos(pi * z) / cmath.sin(pi * z)
    for m in range(1, M):
        sd = sum(cmath.sin(2 * pi * d * z) for d in range(1, m + 1) if m % d == 0)
        s += 4 * pi * qW ** m * sd
    return s
terms = []
for a in range(Q):
    for b in range(Q):
        w = lam[(a, b)][0]
        if w:
            ab, bb = rep(a), rep(b)
            z = complex(ab - 0.5 * bb, S3 / 2 * bb) / Q
            E = 2j * pi * bb / Q + Ecal(z)
            terms.append(w * E.real)
rhs = S3 * fsum(terms)
lhs = 3 * pi * lamT
print("Lam_a(1) = %.15f  Lam_theta(1) = %.15f" % (lamA, lamT))
print("3 pi Lam_theta(1) = %.15f" % lhs)
print("sqrt3 sum Re lam Re E = %.15f" % rhs)
print("sum |terms| * sqrt3 = %.6f" % (S3 * fsum(abs(t) for t in terms)))
print("diff = %.2e   (#nonzero lam classes %d)" % (abs(lhs - rhs), len(terms)))
print("lam 0 =", lam[(0, 0)], "  real classes b=0 with lam != 0:", sum(1 for a in range(Q) if lam[(a, 0)] != (0, 0)))
