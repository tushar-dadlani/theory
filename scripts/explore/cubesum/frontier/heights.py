"""Non-analytic limit of the rank-1 / rank-2 programme: how big are the points the Lean proofs need?

BSD (with E_p(ℚ)_tors = 0 for p > 2) gives, from the measured margins (margins.json, fastan normalisation
Λ = X^s Γ(s) L(s), X = √N/2π):
    rank 1:  R·c·Ш = L′(1)/Ω  = Λ′(1)/(X Ω),          R = ĥ(generator)
    rank 2:  R·c·Ш = L″(1)/(2Ω) = Λ″(1)/(2 X Ω),      R = det of the 2×2 height pairing
(Ω = cslib.real_period, the period of the minimal model; ĥ normalised as cslib.canon_height, lim h(x(nP))/n²).
So Q := (the right-hand side) is an upper bound for the regulator (c·Ш ≥ 1); the generator height is Q/(c·Ш).

Calibration (MEASURED): for every committed point (descent_r1.out p < 100, points_r1x.out 100 < p < 500) we compute
ĥ(S) and the ratio Q/ĥ(S) = c·Ш·[E(ℚ):⟨S⟩]² (must be a positive integer up to the height error), and the size
of the 3-cover witness γ of points_r1x (log max(|U|, |V|, |W|)) against ĥ(S).

Run: python3 -I heights.py   (needs margins.json; writes heights.out)
"""
import json
import math
import os
import re
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CS = os.path.join(HERE, "..")
sys.path.insert(0, CS)
import cslib  # noqa: E402


def hhat(p, S, k=6):
    a = cslib.weier(p)
    if not cslib.on_curve(a, S):           # descent_r1.out lists (x, y) on x³ + y³ = p
        assert S[0] ** 3 + S[1] ** 3 == p, (p, S)
        S = cslib.to_weier(p, S[0], S[1])
    assert cslib.on_curve(a, S)
    return cslib.canon_height(a, S, k)[0]


def known_points():
    pts = {}
    for ln in open(os.path.join(CS, "descent_r1.out")):
        m = re.match(r"p=\s*(\d+).*S=\(([-\d/]+),([-\d/]+)\)", ln)
        if m:
            pts[int(m.group(1))] = (F(m.group(2)), F(m.group(3)), None)
    for ln in open(os.path.join(CS, "points_r1x.out")):
        m = re.match(r"p=(\d+) .*S=\(([-\d/]+),([-\d/]+)\) gamma=\(([-\d/]+),([-\d/]+)\)", ln)
        if m:
            pts[int(m.group(1))] = (F(m.group(2)), F(m.group(3)), (F(m.group(4)), F(m.group(5))))
    return pts


def main():
    rows = {r["p"]: r for r in json.load(open(os.path.join(HERE, "margins.json")))}
    out = []
    w = out.append
    w("Calibration on the committed rank-1 points (MEASURED)")
    w(f"{'p':>5} {'Lam1':>9} {'Omega':>9} {'Q=L1/Om':>9} {'hhat(S)':>9} {'Q/hhat':>7} {'log|gamma|':>10} {'ratio':>6}")
    pts = known_points()
    for p in sorted(pts):
        r = rows[p]
        Om = cslib.real_period(p)
        Q = r["margin"] / (r["X"] * Om)
        x, y, g = pts[p]
        h = hhat(p, (x, y))
        lg = ""
        rat = ""
        if g:
            Hg = max(abs(g[0].numerator), abs(g[1].numerator), g[0].denominator, g[1].denominator)
            lg = f"{math.log(Hg):10.3f}"
            rat = f"{math.log(Hg) / h:6.3f}" if h > 0 else ""
        w(f"{p:>5} {r['margin']:9.2f} {Om:9.5f} {Q:9.3f} {h:9.4f} {Q / h:7.2f} {lg:>10} {rat:>6}")
    w("")
    w("Predicted regulator bound Q (c·Ш = 1) for every rank-1/rank-2 prime (DERIVED from the measured margin)")
    w(f"{'p':>5} {'p%9':>3} {'rank':>4} {'margin':>11} {'Omega':>9} {'Q':>9} {'Q/log p':>8}")
    big = []
    for p in sorted(rows):
        r = rows[p]
        if r["rank"] not in (1, 2):
            continue
        Om = cslib.real_period(p)
        Q = r["margin"] / (r["X"] * Om) / (2 if r["rank"] == 2 else 1)
        r["Q"] = Q
        big.append((Q, p, r["rank"]))
        w(f"{p:>5} {p % 9:>3} {r['rank']:>4} {r['margin']:11.2f} {Om:9.5f} {Q:9.3f} {Q / math.log(p):8.3f}")
    w("")
    for rk in (1, 2):
        b = sorted([t for t in big if t[2] == rk], reverse=True)[:12]
        w(f"rank {rk}: largest Q (worst case for the point search): " + ", ".join(f"p={p} Q={Q:.1f}" for Q, p, _ in b))
    txt = "\n".join(out)
    open(os.path.join(HERE, "heights.out"), "w").write(txt + "\n")
    json.dump({p: rows[p].get("Q") for p in rows if rows[p].get("Q")}, open(os.path.join(HERE, "heights.json"), "w"))
    print(txt)


if __name__ == "__main__":
    main()
