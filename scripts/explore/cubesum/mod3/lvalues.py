"""Step 1 of docs/cube_l1_mod3_probe.md: the algebraic central value  Lalg(p) = L(E_p, 1) / Omega_p  for every prime
p = 2, 5 (mod 9), p < PMAX, E_p : x^3 + y^3 = p, Omega_p = real period of the global minimal model (cslib.real_period).

L(E_p, 1) = Lambda(1)/X from fastan.lam_values (Dirichlet coefficients from the sextic Hecke character, ~1e-13 rel.).
Lalg is then rounded to the nearest integer and the rounding error is reported (MEASURED; integrality itself is
what step 2's exact formula explains).  Output: lvalues.json (p, p mod 9/27/81, Lalg, err, v3, mod 3, mod 9,
plus Omega_p * p^{1/3} / Omega_1 to show the period normalisation).

Run: python3 -I lvalues.py [PMAX=5000]
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "frontier"))
sys.path.insert(0, os.path.join(HERE, ".."))
import fastan  # noqa: E402
from cslib import real_period  # noqa: E402

OMEGA1 = math.gamma(1 / 3) ** 3 / (2 * math.pi * math.sqrt(3))


def v3(n):
    if n == 0:
        return None
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    M = int(42 * fastan.scaleX(PMAX)) + 10
    T = fastan.Tables(M)
    rows = []
    for p in T.primes:
        if p < 5 or p >= PMAX or p % 9 not in (2, 5):   # p = 2: E_2 has rank 1 (1 + 1 = 2), excluded
            continue
        a = T.an(p, min(M, int(42 * fastan.scaleX(p)) + 2))
        lam = fastan.lam_values(p, a)[0]
        L1 = lam / fastan.scaleX(p)
        Om = real_period(p)
        r = L1 / Om
        n = round(r)
        rows.append(dict(p=p, r9=p % 9, r27=p % 27, r81=p % 81, L1=L1, Omega=Om, Lalg=n, err=abs(r - n),
                         omega_norm=Om * p ** (1 / 3) / OMEGA1, v3=v3(n), mod3=n % 3, mod9=n % 9))
    json.dump(rows, open(os.path.join(HERE, "lvalues.json"), "w"), indent=0)
    from collections import Counter
    print("primes:", len(rows), " max rounding err:", max(r["err"] for r in rows))
    for r9 in (2, 5):
        sub = [r for r in rows if r["r9"] == r9]
        print(f"p = {r9} mod 9: n = {len(sub)}")
        print("  values      ", sorted(Counter(r["Lalg"] for r in sub).items()))
        print("  mod 3       ", sorted(Counter(r["mod3"] for r in sub).items()))
        print("  mod 9       ", sorted(Counter(r["mod9"] for r in sub).items()))
        print("  Omega_p p^(1/3)/Omega_1 ", sorted(Counter(round(r["omega_norm"], 6) for r in sub).items()))
        print("  is square or 2*square:", all(math.isqrt(r["Lalg"] // (2 if r9 == 2 else 1)) ** 2 * (2 if r9 == 2 else 1) == r["Lalg"] for r in sub))
        for m in (27, 81):
            tab = {}
            for r in sub:
                tab.setdefault(r[f"r{m}"], Counter())[r["mod9"]] += 1
            print(f"  (p mod {m}) -> Counter(Lalg mod 9):", {k: dict(v) for k, v in sorted(tab.items())})


if __name__ == "__main__":
    main()
