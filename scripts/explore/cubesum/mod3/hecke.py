"""Step 2-3 of docs/cube_l1_mod3_probe.md (numerical side): the finite torsion-point formula for L(E_p, 1),
p = 2 (mod 3) prime (p inert in K = Q(omega)), and the orbit collapse behind the mod-3 argument.

Formula (Kezuka-Li, Doc. Math. 25 (2020), Prop. 2.2, crediting S. Zhang 1995; re-derived here as the inert analogue
of rvz form (T), docs/rvz_scoping.md §2):
    A : y^2 = 4x^3 - 1, period lattice Omega*O, Omega = sqrt3*Omega_1 = 3.0599...,  wp_A(c Omega/p) = wp_O(c/p)/(3 Omega_1^2)
    S_D := sum_{c in (O/p)^*} chi_D(c) / (wp_A(c Omega/p) - 1),     chi_p(c) = c^{(p^2-1)/3} in {1, w, w^2} (O/p = F_{p^2}),
                                                                   chi_{p^2} = chi_p^2
    Lalg(E_D) = L(E_D, 1) / Omega_D = -D^{1/3} S_D / (2p),          Omega_D = Omega_1 / D^{1/3}.
Orbit collapse: for p = 2, 5 (mod 9), chi_p(omega) = omega^e with e != 0, so (O/p)^* = B0 x <omega>, B0 = ker chi_D, and
    S_D = sum_{b in B0} h(wp(b)),   h(x) = 3x^2/(x^3-1) if chi_D(omega) = omega,  3x/(x^3-1) if chi_D(omega) = omega^2
(wp(omega z) = omega wp(z) since g2 = 0).  Each term is a 3-adic unit congruent to the same residue (exact3.py),
#B0 = (p^2-1)/3 is prime to 3, hence 3 does not divide Lalg.

Checks per prime: |Lalg(H) - Lalg(Dirichlet series, lvalues.json)|, |S - S_collapsed|, Im parts.
Run: python3 -I hecke.py [PMAX=500] [extra primes ...]
"""
import json
import math
import os
import sys
from math import fsum

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "rvz"))
from rvzlib import wp_O, _pt, OMEGA1, OMEGA, primes_upto  # noqa: E402

W = [1 + 0j, OMEGA, OMEGA.conjugate()]


def fmul(x, y, p):
    a, b = x
    c, d = y
    return ((a * c - b * d) % p, (a * d + b * c - b * d) % p)


def fpow(x, n, p):
    r = (1, 0)
    while n:
        if n & 1:
            r = fmul(r, x, p)
        x = fmul(x, x, p)
        n >>= 1
    return r


def prime_factors(n):
    f, q = set(), 2
    while q * q <= n:
        while n % q == 0:
            f.add(q)
            n //= q
        q += 1
    if n > 1:
        f.add(n)
    return f


def chi_table(p):
    """dict (a, b) -> j with (a + b w)^{(p^2-1)/3} = w^j in O/p (p = 2 mod 3, O/p = F_{p^2})."""
    assert p % 3 == 2
    N = p * p - 1
    qs = prime_factors(N)
    g = None
    for a in range(p):
        for b in range(1, p):
            if all(fpow((a, b), N // q, p) != (1, 0) for q in qs):
                g = (a, b)
                break
        if g:
            break
    cg = fpow(g, N // 3, p)
    jg = {(1, 0): 0, (0, 1): 1, (p - 1, p - 1): 2}[cg]
    tab, x = {}, (1, 0)
    for k in range(N):
        tab[x] = (jg * k) % 3
        x = fmul(x, g, p)
    assert len(tab) == N
    return tab


def run(p, ref):
    chi = chi_table(p)
    e = chi[(0, 1)]                        # chi_p(omega) = omega^e
    wp = {}
    for (a, b) in chi:
        wp[(a, b)] = wp_O(_pt(a / p, b / p)) / (3 * OMEGA1 ** 2)
    out = {"p": p, "r9": p % 9, "e": e}
    for D, s in ((p, 1), (p * p, 2)):
        re, im = [], []
        for c, j in chi.items():
            t = W[(s * j) % 3] / (wp[c] - 1)
            re.append(t.real)
            im.append(t.imag)
        S = complex(fsum(re), fsum(im))
        L = -(D ** (1 / 3)) * S / (2 * p)
        # orbit collapse over B0 = ker chi_D
        eD = (s * e) % 3
        cre, cim = [], []
        for c, j in chi.items():
            if (s * j) % 3:
                continue
            x = wp[c]
            h = 3 * x * x / (x ** 3 - 1) if eD == 1 else 3 * x / (x ** 3 - 1)
            cre.append(h.real)
            cim.append(h.imag)
        Sc = complex(fsum(cre), fsum(cim))
        key = "p" if s == 1 else "p2"
        out[f"Lalg_{key}"] = L.real
        out[f"Lalg_{key}_im"] = L.imag
        out[f"collapse_err_{key}"] = abs(S - Sc) / max(1.0, abs(S))
        out[f"eD_{key}"] = eD
        out[f"B0_{key}"] = sum(1 for j in chi.values() if (s * j) % 3 == 0)
    out["ref"] = ref.get(p)
    out["err_vs_series"] = abs(out["Lalg_p"] - ref[p]) if p in ref else None
    return out


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    extra = [int(a) for a in sys.argv[2:]]
    ref = {r["p"]: r["Lalg"] for r in json.load(open(os.path.join(HERE, "lvalues.json")))}
    ps = [p for p in primes_upto(PMAX) if p >= 5 and p % 9 in (2, 5)] + extra
    rows = []
    for p in ps:
        r = run(p, ref)
        rows.append(r)
        print(f"p={p:5d} (mod 9: {p % 9}) e={r['e']}  Lalg(E_p)={r['Lalg_p']:+.12f} (series {r['ref']}, "
              f"err {r['err_vs_series']:.1e}, im {abs(r['Lalg_p_im']):.0e})  Lalg(E_p^2)={r['Lalg_p2']:+.12f}  "
              f"collapse err {max(r['collapse_err_p'], r['collapse_err_p2']):.0e}  #B0={r['B0_p']} (mod 3: {r['B0_p'] % 3})")
    json.dump(rows, open(os.path.join(HERE, "hecke.json"), "w"), indent=0)
    print("max |Lalg(H) - series| :", max(r["err_vs_series"] for r in rows))
    print("max collapse rel err    :", max(max(r["collapse_err_p"], r["collapse_err_p2"]) for r in rows))
    print("max |Im|                :", max(max(abs(r["Lalg_p_im"]), abs(r["Lalg_p2_im"])) for r in rows))
    print("max dist of Lalg(E_p^2) to Z:", max(abs(r["Lalg_p2"] - round(r["Lalg_p2"])) for r in rows))
    print("Lalg(E_p^2) values by p mod 9:", {r9: sorted(set(round(r["Lalg_p2"]) for r in rows if r["r9"] == r9)) for r9 in (2, 5)})
    print("Lalg(E_p^2) mod 3 by p mod 9:", {r9: sorted(set(round(r["Lalg_p2"]) % 3 for r in rows if r["r9"] == r9)) for r9 in (2, 5)})


if __name__ == "__main__":
    main()
