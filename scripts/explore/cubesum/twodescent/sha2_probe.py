"""2-Selmer probe for x^3 + y^3 = p, p = 1 (mod 9), analytic rank 0.

Question: is the 2-Selmer group 0, so that a 2-descent alone proves rank 0 (the sqrt(-3)
descent only gives rank <= 2 here, because Sha[3] can be non-trivial)?
E_p has no rational 2-torsion (x^3 = 432 p^2 has no rational root), so
Sel_2 = E(Q)/2 + Sha[2]; for rank 0, Sel_2 = 0  iff  Sha[2] = 0  iff  |Sha| is odd.

|Sha|_an = Lalg * |tors|^2 / prod c_v, Lalg = L(1)/Omega; tors = 1 for p > 2.
Tamagawa numbers: at p the reduction is type IV (v_p(Delta) = 4), so c_p in {1,3} is odd.
At 3, c_3 is 1, 2, 3 or 4; we only need its 2-part, which the script reads off as the
minimal 2-adic valuation of Lalg over the class (Sha is a square, so v2(Sha) is even).
MEASURED, conditional on BSD numerically: Sha_an is not proved here.

Run: python3 -I sha2_probe.py [PMAX=3000]
"""
import json
import math
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "frontier"))
sys.path.insert(0, os.path.join(HERE, ".."))
import fastan  # noqa: E402
from cslib import real_period  # noqa: E402


def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    M = int(42 * fastan.scaleX(PMAX)) + 10
    T = fastan.Tables(M)
    rows = []
    for p in T.primes:
        if p >= PMAX or p % 9 != 1:
            continue
        a = T.an(p, min(M, int(42 * fastan.scaleX(p)) + 2))
        lam = fastan.lam_values(p, a)[0]
        L1 = lam / fastan.scaleX(p)
        r = L1 / real_period(p)
        n = round(r)
        rows.append(dict(p=p, r27=p % 27, Lalg=n, err=abs(r - n), v2=(v2(n) if n else None)))
    json.dump(rows, open(os.path.join(HERE, "sha2_probe.json"), "w"), indent=0)
    print("primes p = 1 mod 9 below", PMAX, ":", len(rows), " max rounding err:", max(r["err"] for r in rows))
    r0 = [r for r in rows if r["Lalg"] != 0]
    print("analytic rank 0:", len(r0), "  L(1) = 0 (rank 2 expected):", len(rows) - len(r0))
    for c in sorted({r["r27"] for r in r0}):
        sub = [r for r in r0 if r["r27"] == c]
        print(f"  p = {c:2d} mod 27: n = {len(sub):3d}  v2(Lalg) counts {sorted(Counter(r['v2'] for r in sub).items())}")
    print("Lalg values:", sorted(Counter(r["Lalg"] for r in r0).items())[:40])


if __name__ == "__main__":
    main()
