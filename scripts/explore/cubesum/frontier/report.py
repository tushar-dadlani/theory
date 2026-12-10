"""Tables for docs/bsd_cube_frontier_model.md from margins.json (MEASURED margins, generator head lengths).

  * per family: the margin normalised as ν = Λ^{(r)}(1)/X^{?} is not needed; we report the margin itself, the
    head length N0, N0/X and the excess  δ = N0/X − (2 ln X + c_fam) of the closed form (§2 of the doc);
  * the smallest margins per family (they set N0 locally, not the frontier — see the doc);
  * the closed-form fit  N0 ≈ X·(2 ln X + c − ln margin)  per family (least squares on c).

Run: python3 -I report.py  (writes report.out)
"""
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
rows = json.load(open(os.path.join(HERE, "margins.json")))


def fam(r):
    if r["rank"] == 0:
        return {5: "R0/5", 2: "R0/2", 1: "R0/1"}[r["r9"]]
    if r["rank"] == 1:
        return "R1"
    return "R2"


def closed_form(r):
    """ln of the tail constant over the margin target (§2): N0/X ≈ this + c_fam."""
    X, m = r["X"], abs(r["margin"])
    if r["rank"] == 0:
        return math.log(8 * X * X / m)           # 4X²e^{-N/X}/(1-e^{-1/X}) vs 0.9·Λ/2
    if r["rank"] == 1:
        return math.log(24 * X ** 2 / m)        # 12X³/(N0)·e^{-N0/X} vs 0.7·Λ′/2, N0 ~ cX
    return math.log(13 * X * X / m)             # 12·0.54·X²·… vs 0.95·Λ″/2


out = []
w = out.append
by = {}
for r in rows:
    by.setdefault(fam(r), []).append(r)
for f in ("R0/5", "R0/2", "R0/1", "R1", "R2"):
    rs = [r for r in by.get(f, []) if r.get("N0")]
    if not rs:
        continue
    cs = [r["N0"] / r["X"] - closed_form(r) for r in rs]
    c = sum(cs) / len(cs)
    sd = (sum((x - c) ** 2 for x in cs) / len(cs)) ** 0.5
    w(f"== {f}: {len(rs)} primes; N0/X = ln(K X²/margin) + c, c = {c:.3f} ± {sd:.3f} (sd), max {max(cs):.3f}")
    ms = sorted(rs, key=lambda r: abs(r["margin"]) / r["X"] ** (1 / 3))
    w("   smallest margin/X^(1/3) (margin ~ X^(1/3) for rank 0 by BSD, Ω ~ p^(-2/3)):")
    for r in ms[:8]:
        w(f"     p={r['p']:>5} margin={r['margin']:11.4f} X={r['X']:8.1f} N0={r['N0']:>6} N0/X={r['N0'] / r['X']:6.2f}"
          + (f" floor={r['floor']:.3f}" if "floor" in r else ""))
    if f in ("R1", "R2"):
        fl = sorted(rs, key=lambda r: r.get("floor", 9))
        w("   smallest loss floor Cc(∞)/I (the generator can only certify if floor > target 0.3 / 0.05):")
        for r in fl[:6]:
            w(f"     p={r['p']:>5} floor={r.get('floor', float('nan')):.3f} margin={r['margin']:.2f} sab/margin={r['sab'] / abs(r['margin']):.1f}")
    w("   N0 by p (every 10th prime) and the largest:")
    for r in rs[::max(1, len(rs) // 10)] + [max(rs, key=lambda r: r["N0"])]:
        w(f"     p={r['p']:>5} N0={r['N0']:>6} rows={r.get('rows', 0):>8} nth={r.get('nth', 0):>5}"
          + (f" MU={r['MU']}" if "MU" in r else ""))
    miss = [r["p"] for r in by.get(f, []) if not r.get("N0")]
    if miss:
        w(f"   NO head found (generator rule fails): {miss[:30]}")
errs = [(r["p"], r["err"]) for r in rows if "err" in r]
if errs:
    w(f"errors: {errs[:10]}")
r1 = sorted([r for r in rows if r["rank"] == 0 and r["r9"] == 1], key=lambda r: r["p"])
r2 = sorted([r for r in rows if r["rank"] == 2], key=lambda r: r["p"])
w(f"p ≡ 1 (mod 9): {len(r2)} rank-2 (|Λ(1)| < θ/2) and {len(r1)} rank-0 primes below {rows[-1]['p'] + 1}")
w("  rank 2: " + " ".join(str(r["p"]) for r in r2))
w("  min |Λ(1)| over the rank-0 ones: " + str(min((abs(r["margin"]), r["p"]) for r in r1)))
w("  max |Λ(1)| over the rank-2 ones: " + str(max((abs(r["L0"]), r["p"]) for r in r2)))
txt = "\n".join(out)
open(os.path.join(HERE, "report.out"), "w").write(txt + "\n")
print(txt)
