"""Rank-1 loss floor Cc(N0 → ∞)/I′(1) of the der_gen design (float mirror margins.design1f), for ε = 1/(k+1) with
k = 10⁴ (committed generator) and k = 10⁶, at every rank-1 prime below PMAX; and the head length N0s1 of the
same plan with target frac = 0.05 and k = 10⁶ (generator-parameter fix, doc §6).

The certificate exists iff the floor is > 0 (then any target frac < floor works; der_gen uses frac = 0.3).
Finding (docs/bsd_cube_frontier_model.md §2.3): 1 − floor ≈ 0.74·X/I′(1) = 1.47/L′(1); the loss is the
first-order (Riemann) telescoping of the Tₘ tables on the grid λₘ = (m+1)/X, concentrated in the first terms.

Run: python3 -I r1floor.py [PMAX=5000] [NPROC=8]   (writes r1floor.json)
"""
import json
import math
import os
import sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fastan  # noqa: E402
import margins  # noqa: E402

T = None


def init(M):
    global T
    T = fastan.Tables(M)


def one(p):
    X = fastan.scaleX(p)
    a = T.an(p, int(26 * X) + 10)
    I1 = fastan.lam_values(p, a)[1] / 2
    N = int(25 * X)
    N0s1, _ = margins.plan1(p, a, I1, frac=0.05, k=10 ** 6)
    return dict(p=p, X=X, I1=I1, f4=margins.design1f(p, N, a, k=10 ** 4) / I1,
                f6=margins.design1f(p, N, a, k=10 ** 6) / I1, N0s1=N0s1,
                rows_s1=margins.table_units(N0s1)[1] if N0s1 else None)


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    NP = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    ps = [p for p in range(5, PMAX) if margins.isprime(p) and p % 9 in (4, 7, 8)]
    with Pool(NP, initializer=init, initargs=(int(26 * fastan.scaleX(PMAX)) + 20,)) as pool:
        out = pool.map(one, sorted(ps, key=lambda q: -q), chunksize=1)
    out.sort(key=lambda r: r["p"])
    json.dump(out, open(os.path.join(HERE, "r1floor.json"), "w"), indent=0)
    for key in ("f4", "f6"):
        bad = [r["p"] for r in out if r[key] <= 0.02]
        low = [r["p"] for r in out if r[key] <= 0.3]
        print(f"{key}: floor ≤ 0.02 at {len(bad)} primes {bad}")
        print(f"{key}: floor ≤ 0.3 at {len(low)} primes, first {low[:12]}")
