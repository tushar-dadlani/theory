"""Route T, steps 2-3 of docs/rvz_scoping.md §2 ((H) => (R) => (T)): pin down the exact identity

    S_p := sum_{a,b<3p} Re lam(a+b w) * Re E1*((a+b w)/(3p))  =  Re( c * T_p(u, chi, p) )

for p = 1 (mod 9) prime, lam = AD.lamX (Ec p) (Ec p = 4k+1 = -27 p^2), ported from the Lean definitions
(BSDAdelChi1.lamX, BSDSXChar.chiX/qX/cubX, BSDSChar.pf/chiL', BSDSLocal.chiL/chiS/c3/wS, BSDSChi.chi6/chiK6,
BSDSTable.kP/kTab, BSDSRing.uW/cjW/nW/rhoW), and checked against a Lean #eval dump at p = 19 when present.

    E1*(z) = zeta_O(z) - (2 pi/sqrt3) conj z          (O = Z + Z w, w = e^{2 pi i/3})
    chi(a, b) = chiL p <a, b>   (the anticyclotomic cubic symbol at the split prime p, values 0, 1, w, w^2)
    T_p(u, chi, p) = sum_{a,b<p, (a,b) != 0} chi(a,b) / (u^2 wp_O((a+b w)/p) - 12)
    c = -(3/2) u^2 wp_O'(1/3)                                   (= 54 Omega_1 for u = 2/Omega_1 > 0)

with u^6 g3(O) = 1728 and the branch u^2 wp_O(1/3) = 12 (u^2 = 4/Omega_1^2 real positive; the other two
branches give u^2 wp(1/3) = 12 w, 12 w^2).  The proof (the Lean file Audit/RVZRed*.lean) is:
  (i)   Re x Re y = (Re(conj x * y) + Re(x y))/2;  lam(v z) = conj(v) lam(z), E1*(v z) = conj(v) E1*(z) for units v,
        so sum lam E1* = 0 (sum_v v^-2 = 0) and sum conj(lam) E1* = 6 sum_{x primary} conj(lam x) E1*(x/3p);
  (ii)  primary classes mod 3p are x = p + 3y, y mod p, x/(3p) = 1/3 + y/p, conj lam(p + 3y) = chi(y);
  (iii) zeta-addition E1*(1/3 + c) = E1*(1/3) + E1*(c) + (wp'(1/3) - wp'(c))/(2(wp(1/3) - wp(c)));
        sum chi = 0, chi even and E1*, wp' odd, wp even kill all but the wp'(1/3) term.
So  S_p = 3 Re sum_y chi(y) E1*(1/3 + y/p) = Re( -(3/2) wp'(1/3) sum_y chi(y)/(wp(y/p) - wp(1/3)) ).
Usage: python3 -I rvz_red.py [LEANDUMP]
LEANDUMP (optional, checks the port of lamX at p = 19 class by class): output of `lake env lean` on
    import TDLean.Millennium.BSDAdelChi1
    open TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS.AD
    #eval IO.println <| String.intercalate "\n" <| (List.range 57).flatMap fun a => (List.range 57).map fun b =>
      let v := lamX (-(27 * 19 * 19)) ⟨(a : ℤ), (b : ℤ)⟩; s!"LAM {a} {b} {v.re} {v.im}"
Lean: lean/TDLean/Audit/RVZRed1-5.lean (`RVZRed.red_cube`).
"""
import sys
import os
import cmath
from math import pi, sqrt, gamma, fsum

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rvzlib import OMEGA, OMEGA1, zeta_O, wp_O, wpd_O, _reduce, E1star_ab, ETA1

S3 = sqrt(3)

# ------------------------------------------------------------------ ZW arithmetic (BSDSRing)
UW = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1), (0, 0)]


def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def cj(z):
    return (z[0] - z[1], -z[1])


def nW(z):
    return z[0] ** 2 - z[0] * z[1] + z[1] ** 2


def zpow(z, n):
    r = (1, 0)
    for _ in range(n):
        r = mul(r, z)
    return r


def om(j):
    return UW[(2 * j) % 6]


# ------------------------------------------------------------------ kP (BSDSTable)
def primR(k, r, s):
    v = mul(UW[k], (r, s))
    return v[0] % 3 == 1 and v[1] % 3 == 0


def kTab(r, s):
    for k in range(6):
        if primR(k, r, s):
            return k
    return 6


def kP(z):
    return kTab(z[0] % 3, z[1] % 3)


# ------------------------------------------------------------------ characters
def lf(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def pf(g, n):
    """prod_{l^e || n} g(l)^e via least factors (fuel irrelevant for n >= 1)."""
    r = None
    out = []
    while n >= 2:
        l = lf(n)
        out.append(g(l))
        n //= l
    return out


def sqc(p, u):
    return sum(1 for Y in range(p) if (Y * Y - u) % p == 0)


def leg(p, u):
    return sqc(p, u) - 1


def wS(l):
    j = 0
    for jj in range(l):
        if (jj * jj + jj + 1) % l == 0:
            j = jj
    return j


def rhoW(w, z):
    return z[0] + z[1] * w


def chiK6(p, w, t):
    if t % p == 0:
        return 6
    tp = pow(t % p, p // 6, p)
    for k in range(5):
        if (tp - rhoW(w, UW[k])) % p == 0:
            return k
    return 5


def chi6(p, w, t):
    return UW[chiK6(p, w, t)]


def c3(l, w, t):
    return zpow(chi6(l, w, t), 2)


def chiS(l, w, z):
    return mul(c3(l, w, rhoW(w, z)), cj(c3(l, w, rhoW(-1 - w, z))))


def chi3S(z):
    return om(2 * (((-z[1]) % 9) // 3))


_WS = {}


def chiL(l, z):
    assert l % 3 == 1
    if l not in _WS:
        _WS[l] = wS(l)
    return chiS(l, _WS[l], z)


def chiLp(l, z):
    return chi3S(z) if l == 3 else chiL(l, z)


def chiX(E, z):
    q = 1
    for v in pf(lambda l: leg(l, nW(z)), abs(E)):
        q *= v
    c = (1, 0)
    for v in pf(lambda l: chiLp(l, z), abs(E)):
        c = mul(c, v)
    cc = cj(c)
    return (q * cc[0], q * cc[1])


def lamX(E, z):
    u = UW[kP(z)]
    return mul(cj(chiX(E, mul(u, z))), u)


def toC(z):
    return z[0] + z[1] * OMEGA


# ------------------------------------------------------------------ analytic side
def E1(z):
    """E1*(z) for complex z, through the reduced representative (E1* is O-periodic)."""
    b = z.imag / (S3 / 2)
    a = z.real + b / 2
    return E1star_ab(a, b)


def wp(z):
    b = z.imag / (S3 / 2)
    a = z.real + b / 2
    a, b = _reduce(a, b)
    return wp_O(a + b * OMEGA)


def wpd(z):
    b = z.imag / (S3 / 2)
    a = z.real + b / 2
    a, b = _reduce(a, b)
    return wpd_O(a + b * OMEGA)


def g3_hex():
    """g3(O) = 4 wp(1/2)^3 (g2 = 0, e1 = wp(1/2) real, e1^3 = g3/4)."""
    e1 = wp_O(0.5)
    return 4 * e1 ** 3


def run(p, dump=None):
    E = -27 * p * p
    Q = 3 * p
    lam = {(a, b): lamX(E, (a, b)) for a in range(Q) for b in range(Q)}
    out = []
    if dump:
        bad = sum(1 for k, v in dump.items() if lam[k] != v)
        out.append(f"  python lamX vs Lean #eval dump: {len(dump)} classes, mismatches {bad}")
    # periodicity mod 3p (spot check) and unit law
    per = all(lamX(E, (a + Q * 2, b - Q)) == lam[(a, b)] for a in range(0, Q, 5) for b in range(0, Q, 7))
    unit = all(lamX(E, mul((0, 1), (a, b))) == mul(cj((0, 1)), lam[(a, b)]) for a in range(Q) for b in range(Q))
    out.append(f"  lam periodic mod 3p (spot): {per};  lam(w z) = conj(w) lam(z): {unit}")
    # chi
    chi = {(a, b): chiL(p, (a, b)) for a in range(p) for b in range(p)}
    prim = all(cj(lam[((p + 3 * a) % Q, (3 * b) % Q)]) == chi[(a, b)] for a in range(p) for b in range(p))
    out.append(f"  conj lam(p + 3y) = chiL p y for all y mod p: {prim}")
    triv = all(chiL(p, (t, 0)) == (1, 0) for t in range(1, p))
    even = all(chi[(a, b)] == chi[((-a) % p, (-b) % p)] for a in range(p) for b in range(p))
    csum = (sum(chi[k][0] for k in chi), sum(chi[k][1] for k in chi))
    conjr = all(chiL(p, cj((a, b))) == cj(chi[(a, b)]) for a in range(p) for b in range(p))
    out.append(f"  chi trivial on Z: {triv}; even: {even}; sum chi = {csum}; chi(conj y) = conj chi(y): {conjr}")
    # S_p
    terms = []
    for (a, b), v in lam.items():
        if v[0]:
            terms.append(v[0] * E1((a + b * OMEGA) / Q).real)
    S = fsum(terms)
    # middle form: 3 Re sum_y chi(y) E1*(1/3 + y/p)
    mid = 3 * sum(toC(chi[(a, b)]) * E1(1 / 3 + (a + b * OMEGA) / p) for (a, b) in chi if chi[(a, b)] != (0, 0))
    # T_p with u = 2/Omega_1
    u = 2 / OMEGA1
    g3 = g3_hex()
    X3 = u * u * wp(1 / 3 + 0j)
    Tp = sum(toC(chi[(a, b)]) / (u * u * wp((a + b * OMEGA) / p) - 12) for (a, b) in chi if chi[(a, b)] != (0, 0))
    c = -1.5 * u * u * wpd(1 / 3 + 0j)
    out.append(f"  u = 2/Omega1 = {u:.12f}: u^6 g3(O) = {(u ** 6 * g3).real:.10f}, u^2 wp(1/3) = {X3.real:.12f}"
               f" (+{X3.imag:.1e}i), u^3 wp'(1/3)/2 = {(u ** 3 * wpd(1 / 3 + 0j) / 2).real:.10f}")
    out.append(f"  c = -(3/2) u^2 wp'(1/3) = {c.real:.12f}  (54 Omega1 = {54 * OMEGA1:.12f})")
    out.append(f"  S_p = sum Re lam Re E1* = {S:.12f}")
    out.append(f"  3 Re sum chi(y) E1*(1/3+y/p) = {mid.real:.12f}   (Im {mid.imag:.2e})")
    out.append(f"  T_p = {Tp.real:.12f} + {Tp.imag:.1e} i;  c T_p = {(c * Tp).real:.12f}")
    out.append(f"  |S - Re(c T_p)| = {abs(S - (c * Tp).real):.2e};  |S - mid| = {abs(S - mid.real):.2e};"
               f"  5184 T_p^3 = {5184 * Tp.real ** 3:.6f}")
    # also with conj chi (to show which character it is)
    Tb = sum(toC(cj(chi[(a, b)])) / (u * u * wp((a + b * OMEGA) / p) - 12) for (a, b) in chi if chi[(a, b)] != (0, 0))
    out.append(f"  (control) with conj chi: c T = {(c * Tb).real:.12f}")
    return out, abs(S - (c * Tp).real)


def main():
    dump = None
    if len(sys.argv) > 1 and os.path.exists(sys.argv[1]):
        dump = {}
        for line in open(sys.argv[1]):
            t = line.split()
            if t and t[0] == "LAM":
                dump[(int(t[1]), int(t[2]))] = (int(t[3]), int(t[4]))
    print("Route T (H)=>(R)=>(T): S_p = Re(c T_p), c = -(3/2) u^2 wp'(1/3), u^2 wp(1/3) = 12")
    print(f"Omega1 = {OMEGA1:.15f}, eta(1) = 2pi/sqrt3 = {ETA1:.12f}")
    worst = 0
    for p in [19, 37, 73, 109]:
        print(f"p = {p}")
        out, err = run(p, dump if p == 19 else None)
        print("\n".join(out))
        worst = max(worst, err)
    print(f"worst |S_p - Re(c T_p)| = {worst:.2e}  (< 1e-10: {worst < 1e-10})")


if __name__ == "__main__":
    main()
