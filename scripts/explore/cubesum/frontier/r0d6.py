"""Rank-0 head lengths with the scale/rate rationals at denominator 10⁹ instead of 10⁶ (certM_gen / certM2_gen
`design(p, D6=10**9)`), every rank-0 prime p ≡ 1, 2, 5 (mod 9) below PMAX.  At D6 = 10⁶ the rounding of
r_H, r_L (|r − e^{−λ}| ≤ 2·10⁻⁶, λ ≈ 1/X) biases every head term by a factor e^{±2n/10⁶}; for X ≳ 2000 that
loss exceeds the margin and the generator finds no head (margins.json: 16 primes p ≡ 5, 4 primes p ≡ 2).
D6 = 10⁹ was built and checked in Lean (BSDCubeCertM1409, BSDCube2CertM2963, docs/bsd_cube_frontier_model.md §4).

Run: python3 -I r0d6.py [PMAX=5000] [NPROC=1]   (writes r0d6.json: p -> [N0, rows])
"""
import json
import os
import sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import margins  # noqa: E402


def one(p):
    import certM_gen
    import certM2_gen
    g = certM2_gen if p % 9 == 2 else certM_gen
    try:
        d = g.design(p, D6=10 ** 9, M=int(20 * margins.fastan.scaleX(p)) + 2000)
    except RuntimeError:
        return p, None, None
    return p, d["N0"], margins.table_units(d["N0"])[1]


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    NP = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    R = json.load(open(os.path.join(HERE, "margins.json")))
    ps = [r["p"] for r in R if r["rank"] == 0 and r["p"] < PMAX]
    M = int(20 * margins.fastan.scaleX(PMAX)) + 2100
    with Pool(NP, initializer=margins.init, initargs=(M,)) as pool:
        out = pool.map(one, ps)
    json.dump({p: [n, r] for p, n, r in out}, open(os.path.join(HERE, "r0d6.json"), "w"))
    print(f"{len(out)} primes; no head: {[p for p, n, _ in out if n is None]}")
