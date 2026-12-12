"""Task 2 of docs/cube_family_probe.md (numerical side): the finite torsion formula and the mod-3 collapse for
    (a) E_{p^2} : x^3 + y^3 = p^2,  p = 2, 5 (mod 9)     (modulus m = p)
    (b) E_{2p}  : x^3 + y^3 = 2p,   p = 5 (mod 9)        (modulus m = 2p, O/2p = F_4 x F_{p^2})
Conventions as in hecke.py / docs/cube_l1_mod3_probe.md:
    wp(c) := wp_A(c Omega/m) = wp_O(c/m)/(3 Omega_1^2)   (A : y^2 = 4x^3 - 1, wp = 1 at the 3-torsion point 1/3),
    X := 4 wp  (so X = 4 at 1/3, Y^2 = X^3 - 16),  T := S/12 = Lean's RVZGal.Tp u chi m  (u^2 wp_O(1/3) = 12),
    chi_p(c) = c^{(p^2-1)/3} in O/p (exponent j: omega^j),  chi_2(c) = c mod 2 in F_4^* = <omega> (exponent j).
Candidate formula (Hecke's trick + zeta addition, as for D = p):
    S_D = sum_{c in (O/m)^*} chi_D(c)/(wp(c) - 1),   Lalg(E_D) = -D^{1/3} S_D/(2m) = -6 D^{1/3} T/m.
For (b) all four characters chi_2^{e2} chi_p^{ep} are tried; the one reproducing PARI's Lalg is reported.
Also checked:  the (H) form  sum chi(c) E1*(c/m + 1/3) = -(1/2) wp_O'(1/3) sum chi(c)/(wp_O(c/m) - wp_O(1/3))   (ratio),
               Im T = 0,  and the Lean-style collapse identities
    kD = 1 (chi_D(omega) = omega^2):  36 T = sum_y w(y) (48X/(X^3-64) + 4) - 4 N0
    kD = 2 (chi_D(omega) = omega)  : 144 T = sum_y w(y) (48X^2/(X^3-64) + 4) - 4 N0
    kD = 0 (chi_D(omega) = 1, case (b)): 9 T = sum_c chi_D(c) (X^3 - 16)/(X^3 - 64)   (mu_3 average, sum chi_D = 0)
(b) also: S_2p = sum_{c_p} chi_p(c_p) G2(wp(c_p/p)) = sum_{b in ker chi_p} H2p(wp(b/p))  (2-torsion addition + 9-fold average)
with w = chi_D + chi_D^2 + chi_D^3 (= 3 on ker chi_D, 0 elsewhere on units), N0 = sum w = #(O/m)^* .
Reference Lalg from family_lvalues.json (PARI ellL1, MEASURED).
Run: python3 -I family_hecke.py [PMAX_SQ=800] [PMAX_2P=400]
"""
import cmath
import json
import os
import sys
from math import fsum

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "rvz"))
sys.path.insert(0, HERE)
from rvzlib import OMEGA, OMEGA1, ETA1, Q, primes_upto, _reduce  # noqa: E402
from hecke import chi_table  # noqa: E402

W = [1 + 0j, OMEGA, OMEGA.conjugate()]
PI = cmath.pi
WP3 = 3 * OMEGA1 ** 2                       # wp_O(1/3)
TERMS = 14


def wp_O(z):
    s = -ETA1 + (PI / cmath.sin(PI * z)) ** 2
    qn = 1.0
    for n in range(1, TERMS + 1):
        qn *= Q
        s -= 8 * PI * PI * n * qn / (1 - qn) * cmath.cos(2 * PI * n * z)
    return s


def wpd_O(z):
    s = -2 * PI ** 3 * cmath.cos(PI * z) / cmath.sin(PI * z) ** 3
    qn = 1.0
    for n in range(1, TERMS + 1):
        qn *= Q
        s += 16 * PI ** 3 * n * n * qn / (1 - qn) * cmath.sin(2 * PI * n * z)
    return s


def zeta_O(z):
    s = ETA1 * z + PI / cmath.tan(PI * z)
    qn = 1.0
    for n in range(1, TERMS + 1):
        qn *= Q
        s += 4 * PI * qn / (1 - qn) * cmath.sin(2 * PI * n * z)
    return s


def E1star(a, b):
    a, b = _reduce(a, b)
    z = a + b * OMEGA
    return zeta_O(z) - ETA1 * z.conjugate()


def pt(a, b):
    a, b = _reduce(a, b)
    return a + b * OMEGA


WPD3 = wpd_O(pt(1 / 3, 0)).real


def chi2(a, b):
    r = (a % 2, b % 2)
    return {(1, 0): 0, (0, 1): 1, (1, 1): 2}.get(r)      # 1 + omega = -omega^2 = omega^2 in F_4


E0 = 0.25 ** (1 / 3)          # wp_A(Omega/2): the real 2-torsion point of A, 4 E0^3 = 1
KAP = 4 ** (1 / 3)            # 1/E0


def G2(x):
    """sum over the nonzero 2-torsion h_j (wp = w^j E0, chi_2 = w^j) of chi_2/(wp(z + h_j) - 1), x = wp(z);
    wp(z + h_j) = e_j (x + 2 e_j)/(x - e_j)."""
    return sum(W[j] * (x - W[j] * E0) / ((W[j] * E0 - 1) * x + 2 * W[(2 * j) % 3] * E0 ** 2 + W[j] * E0) for j in range(3))


def H2p(x):
    """the 9-fold (mu_3 x 2-torsion) average for chi_p(omega) = omega^2 (p = 5 mod 9), closed form found in PARI
    (family_exact2p.py):  9 kappa x (7x^6 + x^3 + 1)/(-x^9 + 57x^6 - 3x^3 + 1),  kappa = 4^{1/3}."""
    return 9 * KAP * x * (7 * x ** 6 + x ** 3 + 1) / (-x ** 9 + 57 * x ** 6 - 3 * x ** 3 + 1)


def decomp_check(p, cp, S):
    """S_{2p} = sum_{c in F_{p^2}^*} chi_p(c) G2(wp(c/p)) = sum_{b in ker chi_p} H2p(wp(b/p)) (relative errors)."""
    A, B = [], []
    for (a, b), j in cp.items():
        x = wp_O(pt(a / p, b / p)) / WP3
        A.append(W[j] * G2(x))
        if j == 0:
            B.append(H2p(x))
    SA = complex(fsum(t.real for t in A), fsum(t.imag for t in A))
    SB = complex(fsum(t.real for t in B), fsum(t.imag for t in B))
    return max(abs(SA - S), abs(SB - S)) / abs(S)


def analyse(m, D, chiD, ref, with_H=False):
    """chiD: dict (a, b) in [0,m)^2 -> exponent j (only units). Returns dict of checks."""
    S, Sim, col, Hs, Ps = [], [], {1: [], 2: []}, [], []
    eD = chiD[(0, 1)]                                   # chi_D(omega) = omega^eD
    for (a, b), j in chiD.items():
        z = pt(a / m, b / m)
        x = wp_O(z) / WP3                               # wp_A
        t = W[j] / (x - 1)
        S.append(t)
        X = 4 * x
        if eD == 0:
            col.setdefault(0, []).append(W[j] * (X ** 3 - 16) / (X ** 3 - 64))
        if j == 0:
            col[1].append(3 * (48 * X / (X ** 3 - 64) + 4))
            col[2].append(3 * (48 * X * X / (X ** 3 - 64) + 4))
        if with_H:
            Hs.append(W[j] * E1star(a / m + 1 / 3, b / m))
            Ps.append(W[j] / (wp_O(z) - WP3))
    Sv = complex(fsum(t.real for t in S), fsum(t.imag for t in S))
    T = Sv / 12
    N0 = len(chiD)
    L = -(D ** (1 / 3)) * Sv / (2 * m)
    out = dict(m=m, D=D, eD=eD, N0=N0, T=[T.real, T.imag], Lalg=L.real, Lalg_im=L.imag)
    if ref is not None:
        out["ref"] = ref
        out["err"] = abs(L.real - ref)
    for k, fac in ((1, 36), (2, 144)):
        rhs = complex(fsum(t.real for t in col[k]), fsum(t.imag for t in col[k])) - 4 * N0
        out[f"collapse{k}_err"] = abs(fac * T - rhs) / max(1, abs(fac * T))
    if eD == 0:
        v0 = complex(fsum(t.real for t in col[0]), fsum(t.imag for t in col[0]))
        out["collapse0_err"] = abs(9 * T - v0) / max(1, abs(9 * T))
    if with_H:
        Hv = complex(fsum(t.real for t in Hs), fsum(t.imag for t in Hs))
        Pv = complex(fsum(t.real for t in Ps), fsum(t.imag for t in Ps))
        out["H_ratio"] = [(Hv / Pv).real, (Hv / Pv).imag]
        out["H_ratio_vs_half_wpd"] = abs(Hv / Pv - (-0.5 * WPD3)) if abs(Pv) > 1e-9 else None
    return out


def main():
    PSQ = int(sys.argv[1]) if len(sys.argv) > 1 else 800
    P2P = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    lv = json.load(open(os.path.join(HERE, "family_lvalues.json")))
    ref_sq = {r["p"]: r["Lalg"] for r in lv["sq"]}
    ref_2p = {r["p"]: r["Lalg"] for r in lv["2p"]}
    res = {"sq": [], "2p": []}
    print("== (a) D = p^2, m = p, chi_D = chi_p^2")
    for p in primes_upto(PSQ):
        if p < 5 or p % 9 not in (2, 5):
            continue
        cp = chi_table(p)
        chiD = {c: (2 * j) % 3 for c, j in cp.items()}
        r = analyse(p, p * p, chiD, ref_sq.get(p), with_H=(p < 60))
        r.update(p=p, r9=p % 9)
        res["sq"].append(r)
        k = 1 if r["eD"] == 2 else 2
        print(f"p={p:4d} (mod 9 = {p % 9}) chi_D(w)=w^{r['eD']}  Lalg={r['Lalg']:+.10f} ref {r['ref']} err {r['err']:.1e} "
              f"ImT {abs(r['T'][1]):.0e}  collapse(k={k}) err {r[f'collapse{k}_err']:.1e}"
              + (f"  H/P ratio {r['H_ratio'][0]:+.12f}{r['H_ratio'][1]:+.0e}i (vs -wp'(1/3)/2: {r['H_ratio_vs_half_wpd']:.0e})" if "H_ratio" in r else ""))
    print("== (b) D = 2p, m = 2p, chi_D = chi_2^e2 chi_p^ep  (p = 5 mod 9); Lalg = +D^{1/3} S/(2m) (sign: lift 3c + 2p)")
    for p in primes_upto(P2P):
        if p < 5 or p % 9 != 5:
            continue
        m = 2 * p
        cp = chi_table(p)
        cands = []
        for e2, ep in ((1, 1), (2, 2), (1, 2), (2, 1)):
            chiD = {}
            for a in range(m):
                for b in range(m):
                    j2 = chi2(a, b)
                    jp = cp.get((a % p, b % p))
                    if j2 is None or jp is None:
                        continue
                    chiD[(a, b)] = (e2 * j2 + ep * jp) % 3
            r = analyse(m, 2 * p, chiD, None, with_H=(p < 60 and (e2, ep) == (1, 1)))
            r["Lalg"] = -r["Lalg"]                      # + sign for m = 2p = 1 (mod 3)
            r.update(p=p, e2=e2, ep=ep, ref=ref_2p.get(p))
            r["err"] = abs(r["Lalg"] - r["ref"])
            if (e2, ep) == (1, 1):
                r.update(decomp_err=decomp_check(p, cp, S=12 * complex(*r["T"])))
            cands.append(r)
        res["2p"].extend(cands)
        r = cands[0]
        print(f"p={p:4d} ref {r['ref']}: chi_2 chi_p: Lalg={r['Lalg']:+.11f} err {r['err']:.1e} ImT {abs(r['T'][1]):.0e} "
              f"chi_D(w)=w^{r['eD']} [9T = sum chi (X^3-16)/(X^3-64): err {r['collapse0_err']:.0e}]  N0={r['N0']}  T={r['T'][0]:+.6f}  decomp err {r['decomp_err']:.1e}"
              + (f"  H/P {r['H_ratio'][0]:+.12f} (vs -wp'(1/3)/2: {r['H_ratio_vs_half_wpd']:.0e})" if "H_ratio" in r else "")
              + "   others: " + " ".join(f"({c['e2']},{c['ep']}):{c['Lalg']:+.4f}" for c in cands[1:]))
    json.dump(res, open(os.path.join(HERE, "family_hecke.json"), "w"), indent=0)
    sq = res["sq"]
    print("(a) max err vs PARI:", max(r["err"] for r in sq), " max |Im T|:", max(abs(r["T"][1]) for r in sq),
          " max collapse err:", max(r["collapse1_err"] if r["eD"] == 2 else r["collapse2_err"] for r in sq))
    good = [r for r in res["2p"] if r["err"] < 1e-6]
    print("(b) max decomposition err:", max(r["decomp_err"] for r in res["2p"] if "decomp_err" in r))
    print("(b) matching characters:", sorted({(r["e2"], r["ep"]) for r in good}), " primes matched:", len({r["p"] for r in good}),
          "of", len({r["p"] for r in res["2p"]}))
    if good:
        print("    max err:", max(r["err"] for r in good), " max |Im T|:", max(abs(r["T"][1]) for r in good),
              " chi_D(omega) exponents:", sorted({r["eD"] for r in good}),
              " max err of 9T = sum chi_D (X^3-16)/(X^3-64):", max(r["collapse0_err"] for r in good))


if __name__ == "__main__":
    main()
