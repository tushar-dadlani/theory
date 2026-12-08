"""Q2 of docs/cubesum_scoping.md: the family x^3 + y^3 = p, p prime.

    python3 -I family.py [PMAX]      (default 2000; ~10 min for all classes mod 9)

For every prime 5 <= p < PMAX (p = 2, 3 handled separately as they are not in the classes of interest):
  * class of p mod 9; conductor check: the FE holds numerically at N = 9 p^2 (p = 2, 7 mod 9) or 27 p^2;
  * root number eps (numerical FE);
  * for eps = +1: L(E_p, 1) (series), Omega_p (real period of the minimal model), r_p = L(1)/Omega_p,
    the nearest integer, and r_p mod 3 (BSD: r_p = c_3 c_p |Sha| since E_p(Q)_tors = 0 for p > 2);
  * the 3-isogeny Selmer bound rank <= s_A + s_B - 1 (pure descent, no L-values; p = 1 mod 3 only below 200).
Writes family.json next to this script (all rows) and prints a summary per class.
"""
import sys
import os
import json
import time
from math import pi, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cslib import (an_list, fe_check, an_len_for, Lderiv, real_period, rank_bound, primes_upto,  # noqa: E402
                   isqrt_sq)


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    rows = []
    t0 = time.time()
    for p in primes_upto(PMAX):
        if p < 5:
            continue
        cls = p % 9
        cond = 9 * p * p if cls in (2, 7) else 27 * p * p      # rule found with conductor_root for p < 110
        M = max(an_len_for(cond), int(45 * sqrt(cond) / (2 * pi)) + 2)
        an = an_list(p, M)
        eps, defect = fe_check(an[: an_len_for(cond) + 1], cond)
        row = dict(p=p, cls=cls, cond=cond, eps=eps, fe_defect=defect)
        if eps == 1:
            L1, used = Lderiv(an, cond, 0)
            Om = real_period(p)
            r = L1 / Om
            n = round(r)
            row.update(L1=L1, Omega=Om, r=r, r_int=n, r_err=abs(r - n), r_mod3=n % 3,
                       r_square=isqrt_sq(n))
        if p % 3 == 2 or p < 200:          # split p: the Hensel tree at p costs ~p^3; only small p
            rb = rank_bound(p)
            row.update(selA=rb["selA"], selB=rb["selB"], bound=rb["bound"], undecided=len(rb["undecided"]))
        else:
            row.update(selA=None, selB=None, bound=None, undecided=None)
        rows.append(row)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "family.json")
    with open(out, "w") as f:
        json.dump(rows, f, indent=0)

    print("primes 5 <= p < %d: %d curves, %.0fs" % (PMAX, len(rows), time.time() - t0))
    print("max FE defect at the predicted conductor: %.1e" % max(r["fe_defect"] for r in rows))
    print("undecided local-solubility cases: %d" % sum(r["undecided"] or 0 for r in rows))
    for cls in (2, 5, 1, 4, 7, 8):
        R = [r for r in rows if r["cls"] == cls]
        eps = sorted(set(r["eps"] for r in R))
        bnd = {}
        for r in R:
            if r["bound"] is not None:
                bnd[r["bound"]] = bnd.get(r["bound"], 0) + 1
        line = "p = %d mod 9: %3d primes, eps in %s, descent bound histogram %s" % (cls, len(R), eps, bnd)
        if eps == [1]:
            zero = [r["p"] for r in R if r["r_int"] == 0]
            maxerr = max(r["r_err"] for r in R)
            m3 = {}
            for r in R:
                m3[r["r_mod3"]] = m3.get(r["r_mod3"], 0) + 1
            vals = sorted(set(r["r_int"] for r in R))
            nonsq = [r["p"] for r in R if r["r_int"] and not r["r_square"]]
            line += ("\n    L(1)/Omega integer to within %.1e; zero at %s; r mod 3 histogram %s;\n"
                     "    values of r: %s%s; r not a square at %s"
                     % (maxerr, zero or "none", m3, vals[:25], " ..." if len(vals) > 25 else "", nonsq[:20] or "none"))
        print(line)
    for r in rows[:12]:
        print("   ", {k: (round(v, 10) if isinstance(v, float) else v) for k, v in r.items()})


if __name__ == "__main__":
    main()
