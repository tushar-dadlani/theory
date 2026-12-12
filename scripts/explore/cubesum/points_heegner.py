"""Rank-1 cube sums x³ + y³ = p, p ≡ 4, 7, 8 (mod 9): a point of class ξ from a Heegner point (PARI), for the
primes where the 3-cover box search of points_r1x.py is out of reach (generators of height ≳ 20).

NEEDS PARI: run with the cypari2 venv, `/var/tmp/pari-venv/bin/python -I points_heegner.py p1 p2 ...`.

PARI is an untrusted oracle. `ellheegner` gives a non-torsion point P on Y² = X³ − 432p² (the curve of
BridgeBSDCubeR1Alg / `PtC p`); everything that enters Lean is checked there (on the curve, `ClsX`, the
odd-numerator multiple of `R1Low.rank_ge_one_of`), and is re-checked here exactly in rationals:

* the class: S = ±P is chosen so that Y_S + 12p√−3 = ξ γ³ with the ξ of points_r1x.run (split: `consts(p)["xi"]`;
  inert p ≡ 8: ξ = ω). If neither sign works (P is a multiple of 3 in E(ℚ)/E(ℚ)_tors, impossible for a generator
  of a rank-1 curve with trivial 3-Selmer kernel), the prime is reported as NONE;
* γ = (κ/ξ)^{1/3} exactly (split_img.kcbrt), and the multiple kS with odd X-numerator (points_r1x.lowpt).

Output: one JSON line per prime, `[p, repr(record)]` with the record of points_r1x.run, `(cls, (X, Y), γ, (k, kS))`,
the format r1y_gen.py / r1z_gen.py consume (committed: points_heegner.jsonl). Also printed to stderr: PARI's analytic rank and the height of P.
"""
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from points_r1x import lowpt  # noqa: E402
from split_img import consts, kpow, km, kinv, kcbrt, OM  # noqa: E402


def heegner(P, p):
    E = P.ellinit([0, 0, 0, 0, -432 * p * p])
    ar = P.ellanalyticrank(E)
    pt = P.ellheegner(E)
    X, Y = F(str(pt[0])), F(str(pt[1]))
    assert Y * Y == X ** 3 - 432 * p * p
    return X, Y, int(ar[0]), float(P.ellheight(E, pt))


def classify(p, X, Y):
    if p % 3 == 1:
        c = consts(p)
        cands = [(("split", c["a"], c["b"], c["r"], c["a0"]), c["xi"])]
    else:
        cands = [(("inert", 1), OM)]
    for cls, xi in cands:
        for s in (1, -1):
            t = km((s * Y, F(12 * p)), kinv(xi))
            g = kcbrt(t)
            if g is not None:
                assert km(xi, kpow(g, 3)) == (s * Y, F(12 * p))
                return cls, (X, s * Y), g
    return None


def run(P, p):
    X, Y, ar, h = heegner(P, p)
    r = classify(p, X, Y)
    if r is None:
        return None, ar, h
    cls, S, g = r
    lp = lowpt(p, S)
    assert lp is not None and lp[1][0].numerator % 2 == 1
    return (cls, S, g, lp), ar, h


def main():
    import cypari2
    P = cypari2.Pari()
    P.allocatemem(4 * 10 ** 9)
    P.set_real_precision(60)
    for a in sys.argv[1:]:
        p = int(a)
        rec, ar, h = run(P, p)
        print(f"p={p} analytic rank {ar} height {h:.3f} {'ok' if rec else 'NONE'}", file=sys.stderr, flush=True)
        print(json.dumps([p, repr(rec) if rec else None]), flush=True)


if __name__ == "__main__":
    main()
