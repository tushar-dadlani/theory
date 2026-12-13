"""Re-fit of the per-block kernel costs of the rank-1 certificates (`certF_gen.py r1`), docs/bsd_cube_frontier_model.md §9.9.

The measured times are the per-part seconds lake printed for the committed `BSDCubeDerF<p>{b,c,…}` (§9.7 table, §9.8,
and the builds of §9.9). For every committed heavy part the blocks are read back from the Lean file and turned into
features:

  * U/L chunks (`chkU_ok`/`chkL_ok`, `chkU2_ok`/`chkL2_ok`, …): per entry `m` the kernel does a few products of the
    running power `r^m` (≈ 27·m bits, numerators and denominators not normalised) with small rationals and two
    big × big products in the comparison, so a chunk costs ≈ Σ_m (c1 + c2·(m/1000)^γ); separate c2 per tel order;
  * `htb` (the coefficient table `TbOKF`): per entry;
  * `lw`/`lwF` (head checkpoints, 250 terms each): c4 + c5·i for checkpoint i (the measured times grow with i);
  * one constant per part (imports, elaboration).

    python3 -I cost_fit.py [--gamma=G]     prints the fit and the residuals per part
"""
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MILL = os.path.join(HERE, "..", "..", "..", "..", "lean", "TDLean", "Millennium")

# measured seconds of the heavy parts b, c, … (lake's per-module time); §9.7 table, §9.8
TIMES = {
    661: [61], 1039: [97, 36], 1061: [97, 34], 1123: [63], 1151: [137, 58], 1187: [129, 51], 1201: [125, 54],
    1213: [63, 20], 1223: [193, 42, 76], 1231: [65, 20], 1237: [165, 69], 1249: [71], 1259: [163, 68],
    1277: [145, 63], 1291: [145, 60], 1303: [73, 21], 1321: [78, 25], 1327: [158, 65], 1367: [306, 71, 153],
    1381: [319, 53, 105], 1399: [188, 37, 75], 1429: [86, 29], 1439: [164, 29, 58], 1447: [91, 33],
    1453: [181, 38, 71], 1471: [206, 42, 77], 1483: [82, 25], 1493: [244, 54, 101],
    1129: [268, 44, 79], 1489: [394, 195, 40, 63, 78, 116],
}

CHK = re.compile(r"chk([UL])(\d*)_ok .*? (\d+) (\d+) \((?:by|stage_ok)")
HTB = re.compile(r"TbOKF .*?[mi] < (\d+)|[mi] < (\d+) → TbOKF")
LWF = re.compile(r"theorem lwF?D\w*?_(\d+) ")


def features(text, gamma):
    """Feature vector of one heavy part: [1, nUL, ΣUL1(m/1000)^γ, ΣUL2(m/1000)^γ, nhtb, nlw, Σ i_lw]."""
    f = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    for blk in re.split(r"\n\s*\n", text):
        if "theorem" not in blk:
            continue
        m = CHK.search(blk)
        if m:
            order = m.group(2) or "1"
            c, s = int(m.group(3)), int(m.group(4))
            f[1] += c
            f[2 if order == "1" else 3] += sum(((s + i) / 1000) ** gamma for i in range(c))
            continue
        if "TbOKF" in blk:
            n = re.search(r"[mi] < (\d+)", blk)
            f[4] += int(n.group(1))
            continue
        w = LWF.search(blk)
        if w:
            f[5] += 1
            f[6] += int(w.group(1))
    return f


def parts_of(p):
    out, letters = [], "bcdefghijklmnop"
    for x in letters:
        fn = os.path.join(MILL, f"BSDCubeDerF{p}{x}.lean")
        if not os.path.exists(fn):
            break
        out.append(open(fn).read())
    return out


def lstsq(X, y):
    """Normal equations, Gaussian elimination (no numpy on this machine)."""
    n = len(X[0])
    A = [[sum(r[i] * r[j] for r in X) for j in range(n)] for i in range(n)]
    b = [sum(r[i] * t for r, t in zip(X, y)) for i in range(n)]
    for i in range(n):
        piv = max(range(i, n), key=lambda k: abs(A[k][i]))
        A[i], A[piv], b[i], b[piv] = A[piv], A[i], b[piv], b[i]
        for k in range(n):
            if k != i and A[i][i]:
                fct = A[k][i] / A[i][i]
                A[k] = [a - fct * c for a, c in zip(A[k], A[i])]
                b[k] -= fct * b[i]
    return [b[i] / A[i][i] if A[i][i] else 0.0 for i in range(n)]


def fit(gamma=1.5, keep=(0, 2, 3, 4, 5, 6), verbose=True):
    X, y, lab = [], [], []
    for p, ts in TIMES.items():
        ps = parts_of(p)
        assert len(ps) == len(ts), (p, len(ps), len(ts))
        for j, (t, txt) in enumerate(zip(ts, ps)):
            f = features(txt, gamma)
            X.append([f[i] for i in keep])
            y.append(t)
            lab.append(f"{p}{'bcdefg'[j]}")
    c = lstsq(X, y)
    res = [t - sum(a * b for a, b in zip(r, c)) for r, t in zip(X, y)]
    rms = math.sqrt(sum(r * r for r in res) / len(res))
    rel = max(abs(r) / t for r, t in zip(res, y))
    if verbose:
        print(f"gamma={gamma} keep={keep} coef={['%.4g' % v for v in c]} rms={rms:.1f}s maxrel={rel:.2f}")
    return c, rms, list(zip(lab, y, res))


if __name__ == "__main__":
    g = [float(a.split("=")[1]) for a in sys.argv if a.startswith("--gamma=")]
    for gamma in (g or [1.0, 1.5, 2.0]):
        c, rms, rows = fit(gamma)
    for lab, t, r in rows:
        print(f"  {lab:7s} {t:5.0f}  fit {t - r:6.1f}  res {r:+6.1f}")
