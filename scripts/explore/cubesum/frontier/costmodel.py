"""Kernel cost model and predicted frontiers for the cube-sum certificates (docs/bsd_cube_frontier_model.md §4–6).

Inputs (MEASURED): the module times / peak RSS below (sources in comments), the calibration builds of this study
(calib.json, with per-declaration profiles), the head lengths of margins.json / r0d6.json / r1floor.json, and the
predicted regulator bounds heights.json.  Outputs (DERIVED): fitted cost curves and, per family and scenario, the
first prime at which each constraint fails:
    time   predicted module time > 600 s          memory  predicted peak RSS > 7 GB
    rule   the generator finds no head (loss floor / rounding floor below the target)
    points rank 1: predicted 3-cover witness log|γ| ≈ 0.5·ĥ, ĥ = Q/3, above ln 10⁶ (naive search infeasible)

Run: python3 -I costmodel.py   (writes costmodel.out)
"""
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = {r["p"]: r for r in json.load(open(os.path.join(HERE, "margins.json")))}
CAL = {c["kind"]: c for c in json.load(open(os.path.join(HERE, "calib.json")))}
D6 = {int(k): v for k, v in json.load(open(os.path.join(HERE, "r0d6.json"))).items()}
F1 = {r["p"]: r for r in json.load(open(os.path.join(HERE, "r1floor.json")))}
HQ = {int(k): v for k, v in json.load(open(os.path.join(HERE, "heights.json"))).items()}
TMAX, MMAX = 600.0, 7.0

# p ≡ 5 (mod 9), BSDCubeCertM<p>: `lake build` of one module under /usr/bin/time -v, one build at a time
# (session scratchpad b4/bM<p>.log): p: (module s printed by lake, wall s, max RSS kB)
R0_5 = {401: (65, 79.8, 3858280), 419: (91, 111.5, 3836808), 761: (262, 295.5, 4514368),
        797: (239, 256.4, 4651012), 887: (285, 300.8, 4792324), 941: (242, 259.0, 4706304),
        977: (280, 294.4, 4775972), 1013: (369, 387.1, 5079228), 1031: (332, 345.4, 5116468),
        1049: (342, 354.7, 4605048), 1103: (241, 251.0, 4588044), 1193: (390, 414.6, 4893324),
        1229: (296, 329.6, 4916420), 1283: (615, 627.6, 5703576), 1301: (506, 526.0, 5333856),
        1319: (530, 540.6, 5369336), 1373: (568, 585.8, 5861860)}
# p ≡ 1 (mod 9), BSDRVZU<p> (route T, M4): module s from the full-build logs build_rvz*.log: p: (M, s)
RVZU = {19: (200, 16), 37: (450, 22), 127: (1700, 60), 163: (2250, 73), 271: (3950, 132), 379: (5700, 191),
        397: (6000, 205), 433: (6650, 213)}
# rank 1, BSDCubeDer<p> (der_genM): module s from build_r1x.log (lake built several modules in parallel there,
# so these are upper bounds); README: ≤ 3 min, ≤ 4 GB each, N0 ≤ 2911.
R1 = {103: 28, 107: 30, 139: 44, 151: 26, 157: 38, 179: 42, 193: 46, 197: 115, 211: 138, 223: 129, 229: 164,
      233: 163, 241: 144, 251: 175, 269: 173, 277: 50, 283: 88, 313: 61, 331: 84, 337: 129, 349: 63, 359: 95,
      367: 56, 373: 130, 409: 125, 421: 79, 431: 138, 439: 91, 449: 198, 457: 98, 463: 210, 467: 205, 499: 180}
# rank 2, BSDCubeDer2nd433 (README / commit 327b1838): N0 = 3037, ≤ 7:05, ≤ 5.9 GB
R2_433 = (3037, 425.0, 5.9)


def lsq(X, y):
    k = len(X[0])
    A = [[sum(r[i] * r[j] for r in X) for j in range(k)] for i in range(k)]
    b = [sum(r[i] * v for r, v in zip(X, y)) for i in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            f = A[j][i] / A[i][i]
            for c in range(i, k):
                A[j][c] -= f * A[i][c]
            b[j] -= f * b[i]
    beta = [0.0] * k
    for i in range(k - 1, -1, -1):
        beta[i] = (b[i] - sum(A[i][c] * beta[c] for c in range(i + 1, k))) / A[i][i]
    return beta


def rms(X, y, beta):
    res = [yy - sum(b * x for b, x in zip(beta, xx)) for xx, yy in zip(X, y)]
    return (sum(e * e for e in res) / len(res)) ** 0.5


class Model:
    pass


def fit_all(w):
    M = Model()
    # ---- rank 0 (both scales: the κ = √−3 files use the same machinery)
    X, y, Xm, ym = [], [], [], []
    for p, (t, _, m) in R0_5.items():
        X.append((R[p]["N0"], R[p]["rows"]))
        y.append(t)
        Xm.append((R[p]["N0"], 1.0))
        ym.append(m / 1e6)
    for k in ("r0", "r0b"):
        c = CAL[k]
        X.append((c["N0"], c["rows"]))
        y.append(c["module_s"])
        Xm.append((c["N0"], 1.0))
        ym.append(c["rss_kb"] / 1e6)
    M.r0 = lsq(X, y)
    M.r0m = lsq(Xm, ym)
    w(f"rank 0 time   t ≈ {M.r0[0]:.4f}·N0 + {M.r0[1]:.5f}·rows   (rms {rms(X, y, M.r0):.0f} s, {len(y)} builds; "
      f"forms with an intercept, rows only or N0 only fit equally, rms 38–40 s)")
    w(f"rank 0 memory m ≈ {M.r0m[1]:.2f} GB + {M.r0m[0] * 1e3:.3f} MB·N0         (rms {rms(Xm, ym, M.r0m):.2f} GB)")
    # ---- rank 1: calibration build p = 1021 split by the profile, checked against the committed builds
    c = CAL["r1"]
    b_rows = c["parts"]["table"] / c["rows"]
    q = (c["parts"]["checkpoints"] + c["parts"]["UL_tables"]) / c["N0"] ** 2
    t0 = c["module_s"] - c["parts"]["table"] - c["parts"]["checkpoints"] - c["parts"]["UL_tables"]
    M.r1 = (b_rows, q, t0)
    pred = [(p, t, t0 + b_rows * R[p]["rows"] + q * R[p]["N0"] ** 2) for p, t in R1.items()]
    over = sum(1 for _, t, pr in pred if pr > t)
    w(f"rank 1 time   t ≈ {t0:.0f} s + {b_rows:.5f}·rows + {q:.2e}·N0²   (profile of p = 1021; predicts "
      f"{over}/{len(pred)} committed builds above their parallel-build upper bound)")
    m1 = c["rss_kb"] / 1e6
    M.r1m = ((m1 - 4.0) / (c["N0"] - 2911), m1 - (m1 - 4.0) / (c["N0"] - 2911) * c["N0"])
    w(f"rank 1 memory m ≈ {M.r1m[1]:.2f} GB + {M.r1m[0] * 1e3:.3f} MB·N0  (p = 1021 and the README's 4.0 GB at N0 = 2911)")
    # ---- rank 2 (Λ″): two points, linear in N0 (chunks are entry-bound)
    c = CAL["r2"]
    n1, t1, m1 = R2_433
    n2, t2, m2 = c["N0"], c["module_s"], c["rss_kb"] / 1e6
    M.r2 = (t2 / n2, 0.0)       # the 433 time is only a README upper bound over the eight files: one point
    M.r2m = ((m2 - m1) / (n2 - n1), m2 - (m2 - m1) / (n2 - n1) * n2)
    w(f"rank 2 Λ″ time   t ≈ {M.r2[0]:.3f}·N0 + {M.r2[1]:.0f} s;  memory m ≈ {M.r2m[1]:.2f} GB + "
      f"{M.r2m[0] * 1e3:.3f} MB·N0  (time: p = 523 through 0; memory: p = 433 README ≤ 5.9 GB and p = 523)")
    # ---- route T head
    X = [(M_, 1.0) for M_, _ in RVZU.values()]
    y = [t for _, t in RVZU.values()]
    if "u" in CAL:
        X.append((CAL["u"]["N0"], 1.0))
        y.append(CAL["u"]["module_s"])
    M.u = lsq(X, y)
    w(f"route-T M4    t ≈ {M.u[0]:.4f}·M + {M.u[1]:.0f} s   (rms {rms(X, y, M.u):.0f} s, {len(y)} builds)")
    if "u" in CAL:
        M.um = CAL["u"]["rss_kb"] / 1e6
        w(f"route-T M4 memory at M = {CAL['u']['N0']}: {M.um:.2f} GB")
    return M


def firsts(rows, checks):
    out = {}
    for p, info in rows:
        for name, bad in checks:
            if name not in out and bad(p, info):
                out[name] = p
    return out


def main():
    out = []
    w = out.append
    w("== Fits (MEASURED → DERIVED)")
    M = fit_all(w)
    t0f = lambda N0, rows: M.r0[0] * N0 + M.r0[1] * rows  # noqa: E731
    m0f = lambda N0: M.r0m[1] + M.r0m[0] * N0  # noqa: E731
    t1f = lambda N0, rows: M.r1[2] + M.r1[0] * rows + M.r1[1] * N0 ** 2  # noqa: E731
    m1f = lambda N0: M.r1m[1] + M.r1m[0] * N0  # noqa: E731
    t2f = lambda N0: M.r2[1] + M.r2[0] * N0  # noqa: E731
    m2f = lambda N0: M.r2m[1] + M.r2m[0] * N0  # noqa: E731
    tuf = lambda Mh: M.u[1] + M.u[0] * Mh  # noqa: E731

    def budget(tf, mf):
        return [("time>600s", lambda p, i: i is not None and tf(*i) > TMAX),
                ("RSS>7GB", lambda p, i: i is not None and mf(i[0]) > MMAX),
                ("no head", lambda p, i: i is None)]

    w("")
    w("== First prime over each constraint, below 5000 (frontier = the smallest of them)")
    for cls in (5, 2, 1):
        ps = sorted(p for p in R if R[p]["rank"] == 0 and R[p]["r9"] == cls)
        s0 = [(p, (R[p]["N0"], R[p]["rows"]) if R[p].get("N0") else None) for p in ps]
        s1 = [(p, tuple(D6[p]) if D6[p][0] else None) for p in ps]
        w(f"  rank 0, p ≡ {cls} (mod 9), committed generator (D6 = 10⁶): {firsts(s0, budget(t0f, m0f))}")
        w(f"  rank 0, p ≡ {cls} (mod 9), D6 = 10⁹:                      {firsts(s1, budget(t0f, m0f))}")
    ps = sorted(p for p in R if R[p]["rank"] == 1)
    s0 = [(p, (R[p]["N0"], R[p]["rows"]) if R[p].get("N0") else None) for p in ps]
    s1 = [(p, (F1[p]["N0s1"], F1[p]["rows_s1"]) if F1[p].get("N0s1") else None) for p in ps]
    pts = [("points: log|γ|>ln1e6", lambda p, i: 0.5 * HQ[p] / 3 > math.log(1e6)),
           ("points: log|γ|>ln3000", lambda p, i: 0.5 * HQ[p] / 3 > math.log(3000))]
    lit = [("List literal > 2912 (stack, unless chunked)", lambda p, i: i is not None and i[0] + 1 > 2912)]
    w(f"  rank 1, committed der_genM (frac 0.3, k = 10⁴):    {firsts(s0, budget(t1f, m1f) + pts + lit)}")
    w(f"  rank 1, frac 0.05, k = 10⁶, chunked lists:       {firsts(s1, budget(t1f, m1f))}")
    ps = sorted(p for p in R if R[p]["rank"] == 2)
    s2 = [(p, (R[p]["N0"],) if R[p].get("N0") else None) for p in ps]
    w(f"  rank 2 Λ″ (der2_gen, frac 0.05):                 "
      f"{firsts(s2, [('time>600s', lambda p, i: i is not None and t2f(i[0]) > TMAX), ('RSS>7GB', lambda p, i: i is not None and m2f(i[0]) > MMAX), ('no head (floor<0.05)', lambda p, i: i is None)])}")
    su = [(p, R[p]["MU"]) for p in ps]
    w(f"  rank 2 route-T M4 (rvz_u_gen):                   {firsts(su, [('time>600s', lambda p, i: tuf(i) > TMAX)])}")
    w("")
    w("== Calibration builds (MEASURED)")
    for c in json.load(open(os.path.join(HERE, "calib.json"))):
        w(f"  {c['kind']:4s} p={c['p']:>5} N0={c['N0']:>6} rows={c['rows']:>7}: module {c['module_s']} s, wall "
          f"{c['wall_s']} s, peak RSS {c['rss_kb'] / 1e6:.2f} GB — {c['dominant']}")
    w("")
    w("== Predicted cost per prime (DERIVED), every ~8th prime of each family")
    for cls in (5, 2):
        ps = sorted(p for p in R if R[p]["rank"] == 0 and R[p]["r9"] == cls)
        for p in ps[::8]:
            n, r = D6[p]
            w(f"  rank0 p≡{cls} p={p:>5} N0(D6=1e9)={n:>6} t={t0f(n, r):7.0f} s RSS={m0f(n):5.2f} GB")
    for p in sorted(p for p in R if R[p]["rank"] == 1)[::12]:
        i = F1[p]
        if i.get("N0s1"):
            w(f"  rank1 p={p:>5} N0(s1)={i['N0s1']:>6} t={t1f(i['N0s1'], i['rows_s1']):7.0f} s RSS={m1f(i['N0s1']):5.2f} GB"
              f"  Q={HQ[p]:.0f}")
    for p in sorted(p for p in R if R[p]["rank"] == 2):
        n = R[p].get("N0")
        w(f"  rank2 p={p:>5} N0={n} t(Λ″)={t2f(n) if n else float('nan'):7.0f} s RSS={m2f(n) if n else float('nan'):5.2f} GB"
          f"  M4 head {R[p]['MU']} t={tuf(R[p]['MU']):6.0f} s")
    txt = "\n".join(out)
    open(os.path.join(HERE, "costmodel.out"), "w").write(txt + "\n")
    print(txt)


if __name__ == "__main__":
    main()
